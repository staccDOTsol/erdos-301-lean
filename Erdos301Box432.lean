/-
  Erdos301Box432.lean
  Standalone zero-Mathlib Lean 4.37.1 formalization of Erdos Problem #301 (Box 4x3x2: 983/1170).

  Problem: Let f(N) be the maximum size of A subset {1, ..., N} containing no
  distinct elements a, b_1, ..., b_k in A (k >= 2) with 1/a = 1/b_1 + ... + 1/b_k.

  Main theorems (zero imports, zero Mathlib, zero sorry, zero native_decide):
    1. erdos301_lower_half:
         For all N, there exists a valid A subset {1..N} with 2 * A.length >= N.
    2. erdos301_no_rep_gt_half:
         No a > N/2 can be written as a sum of >= 2 distinct unit fractions in {1..N}.
    3. erdos301_only_two_term_gt_third:
         For a > N/3, any valid representation has length exactly 2 (1/a = 1/b + 1/c).
    4. erdos301_two_term_param:
         Every 1/a = 1/b + 1/c with 0 < a < b < c has the exact parameterization
         a = y*x*m, b = y*x*(x+m), c = y*m*(x+m) with gcd(x, m) = 1, x < m.
    5. erdos301_upper_lt_16_19:
         Effective finite-N upper bound: there exists C such that for all N and
         every valid A subset {1..N}, 19 * A.length <= 16 * N + C.
         Strictly beats 232/273 (~0.8498), 17/20 (0.85), and 25/28 (~0.8929).
    6. erdos301_upper_bound_983_1170:
         Asymptotic density bound 983/1170 (~0.840171 < 16/19 < 232/273 < 17/20 < 25/28):
         for every rational eps = epsNum/epsDen > 0, there exists C such that
         1170 * epsDen * A.length <= (983 * epsDen + 1170 * epsNum) * N + C.

  Author: @staccoverflow
  Zero imports, zero Mathlib, zero sorry, zero native_decide.
-/

namespace Erdos301Box432

/-! ## Section 0: Tiny core helpers (zero Mathlib) -/

theorem pairwise_map_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
    exact hnd.1 ((hinj b a heq) ▸ hb)

theorem nodup_flatMap_disj {α β : Type} {xs : List α} {f : α → List β}
    (hnd : xs.Nodup) (hfn : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hfn a (List.Mem.head as),
      ih hnd.2 (fun b hb => hfn b (List.Mem.tail a hb))
        (fun b hb c hc hbc => hdisj b (List.Mem.tail a hb) c (List.Mem.tail a hc) hbc),
      fun y hy1 z hz heq => ?_⟩
    subst heq
    rcases List.mem_flatMap.mp hz with ⟨b, hb, hyb⟩
    exact hdisj a (List.Mem.head as) b (List.Mem.tail a hb) (fun e => hnd.1 (e ▸ hb)) y hy1 hyb

theorem nodup_length_le_of_subset {xs ys : List Nat} (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.Mem.head as)
    have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hnd.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail a hx))
    have hlen := ih hnd.2 hsub'
    rw [List.length_erase_of_mem ha] at hlen
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem length_filter_part {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

/-- Minimal Euclid-prime predicate for p in {2, 3, 5}. -/
def EuclidPrime (p : Nat) : Prop :=
  1 < p ∧ (∀ d, d ∣ p → d = 1 ∨ d = p) ∧ (∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b)

theorem euclidPrime_dvd_pow {p a : Nat} (hp : EuclidPrime p) :
    ∀ k, p ∣ a ^ k → p ∣ a
  | 0, h => by
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    have := hp.1
    omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.2.2 (a ^ k) a h with h1 | h2
    · exact euclidPrime_dvd_pow hp k h1
    · exact h2

theorem euclidPrime_coprime_of_not_dvd {p a : Nat} (hp : EuclidPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  rcases hp.2.1 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exfalso; exact hnd (h2 ▸ Nat.gcd_dvd_right p a)

theorem euclidPrime_2 : EuclidPrime 2 := by
  refine ⟨by decide, fun d hd => ?_, fun a b h => ?_⟩
  · have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < d := Nat.pos_of_ne_zero (fun z => by subst z; cases hd with | intro q hq => omega)
    have hmod := Nat.mod_eq_zero_of_dvd hd
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl <;>
      first | (left; rfl) | (right; rfl) | (simp at hmod)
  · have hm : (a * b) % 2 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.mul_mod] at hm
    by_cases ha : a % 2 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
    · by_cases hb : b % 2 = 0
      · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)
      · have : a % 2 = 1 := by omega
        have : b % 2 = 1 := by omega
        simp_all

theorem euclidPrime_3 : EuclidPrime 3 := by
  refine ⟨by decide, fun d hd => ?_, fun a b h => ?_⟩
  · have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < d := Nat.pos_of_ne_zero (fun z => by subst z; cases hd with | intro q hq => omega)
    have hmod := Nat.mod_eq_zero_of_dvd hd
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl <;>
      first | (left; rfl) | (right; rfl) | (simp at hmod)
  · have hm : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.mul_mod] at hm
    by_cases ha : a % 3 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
    · by_cases hb : b % 3 = 0
      · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)
      · have : a % 3 = 1 ∨ a % 3 = 2 := by omega
        have : b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases ‹a % 3 = 1 ∨ a % 3 = 2› with h1 | h1 <;>
          rcases ‹b % 3 = 1 ∨ b % 3 = 2› with h2 | h2 <;> simp_all

theorem euclidPrime_5 : EuclidPrime 5 := by
  refine ⟨by decide, fun d hd => ?_, fun a b h => ?_⟩
  · have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < d := Nat.pos_of_ne_zero (fun z => by subst z; cases hd with | intro q hq => omega)
    have hmod := Nat.mod_eq_zero_of_dvd hd
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl <;>
      first | (left; rfl) | (right; rfl) | (simp at hmod)
  · have hm : (a * b) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.mul_mod] at hm
    by_cases ha : a % 5 = 0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
    · by_cases hb : b % 5 = 0
      · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)
      · have hcase : ∀ x ∈ [1, 2, 3, 4], ∀ y ∈ [1, 2, 3, 4], (x * y) % 5 ≠ 0 := by decide
        have hma : a % 5 ∈ [1, 2, 3, 4] := by simp; omega
        have hmb : b % 5 ∈ [1, 2, 3, 4] := by simp; omega
        exact absurd hm (hcase (a % 5) hma (b % 5) hmb)

/-! ## Section 1: Exact unit-fraction definitions and basic algebra -/

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

def sumComplProd : List Nat → Nat
  | [] => 0
  | x :: xs => prodList xs + x * sumComplProd xs

theorem prodList_pos : ∀ (xs : List Nat), (∀ x ∈ xs, 0 < x) → 0 < prodList xs
  | [], _ => by decide
  | x :: xs, h =>
    Nat.mul_pos (h x (List.Mem.head xs)) (prodList_pos xs (fun y hy => h y (List.Mem.tail x hy)))

theorem prodList_map_mul (k : Nat) : ∀ (xs : List Nat),
    prodList (xs.map (k * ·)) = k ^ xs.length * prodList xs
  | [] => by simp [prodList]
  | x :: xs => by
    simp only [List.map_cons, prodList, List.length_cons, Nat.pow_succ]
    rw [prodList_map_mul k xs]
    ac_rfl

theorem sumComplProd_map_mul (k : Nat) : ∀ (xs : List Nat),
    k * sumComplProd (xs.map (k * ·)) = k ^ xs.length * sumComplProd xs
  | [] => by simp [sumComplProd]
  | x :: xs => by
    simp only [List.map_cons, sumComplProd, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, prodList_map_mul k xs]
    have ih := sumComplProd_map_mul k xs
    have h2 : k * (k * x * sumComplProd (xs.map (k * ·))) =
        k ^ xs.length * k * (x * sumComplProd xs) := by
      calc k * (k * x * sumComplProd (xs.map (k * ·)))
          = k * x * (k * sumComplProd (xs.map (k * ·))) := by ac_rfl
        _ = k * x * (k ^ xs.length * sumComplProd xs) := by rw [ih]
        _ = k ^ xs.length * k * (x * sumComplProd xs) := by ac_rfl
    rw [h2, Nat.mul_add]
    have h1 : k * (k ^ xs.length * prodList xs) = k ^ xs.length * k * prodList xs := by ac_rfl
    rw [h1]

def UnitFracEq (a : Nat) (B : List Nat) : Prop :=
  0 < a ∧ (∀ b ∈ B, 0 < b) ∧ B.length ≥ 2 ∧ B.Nodup ∧ a ∉ B ∧
  prodList B = a * sumComplProd B

theorem nodup_map_mul {k : Nat} (hk : 0 < k) {xs : List Nat} (h : xs.Nodup) :
    (xs.map (k * ·)).Nodup :=
  pairwise_map_inj h (fun _ _ heq => Nat.eq_of_mul_eq_mul_left hk heq)

theorem unitFracEq_scale {k a : Nat} {B : List Nat} (hk : 0 < k) (h : UnitFracEq a B) :
    UnitFracEq (k * a) (B.map (k * ·)) := by
  refine ⟨Nat.mul_pos hk h.1, ?_, ?_, nodup_map_mul hk h.2.2.2.1, ?_, ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact Nat.mul_pos hk (h.2.1 b hb)
  · simp [h.2.2.1]
  · intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
    have : b = a := Nat.eq_of_mul_eq_mul_left hk heq
    exact h.2.2.2.2.1 (this ▸ hb)
  · rw [prodList_map_mul k B]
    have hsc := sumComplProd_map_mul k B
    calc k ^ B.length * prodList B
        = k ^ B.length * (a * sumComplProd B) := by rw [h.2.2.2.2.2]
      _ = a * (k ^ B.length * sumComplProd B) := by ac_rfl
      _ = a * (k * sumComplProd (B.map (k * ·))) := by rw [← hsc]
      _ = k * a * sumComplProd (B.map (k * ·)) := by ac_rfl

def UnitFracFree (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ B : List Nat, (∀ b ∈ B, b ∈ A) → ¬ UnitFracEq a B

def ValidSet (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) ∧ UnitFracFree A

/-! ## Section 2: Unconditional lower bound and `(N/3, N]` characterization -/

theorem length_mul_prod_le_N_sum {N : Nat} : ∀ (B : List Nat),
    (∀ b ∈ B, b ≤ N) → B.length * prodList B ≤ N * sumComplProd B
  | [], _ => by simp [prodList, sumComplProd]
  | b :: bs, h => by
    have hb : b ≤ N := h b (List.Mem.head bs)
    have hbs : ∀ x ∈ bs, x ≤ N := fun x hx => h x (List.Mem.tail b hx)
    have ih := length_mul_prod_le_N_sum bs hbs
    simp only [List.length_cons, prodList, sumComplProd]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have h1 : b * prodList bs ≤ N * prodList bs := Nat.mul_le_mul_right (prodList bs) hb
    have h2 : bs.length * (b * prodList bs) ≤ N * (b * sumComplProd bs) := by
      calc bs.length * (b * prodList bs)
          = b * (bs.length * prodList bs) := by ac_rfl
        _ ≤ b * (N * sumComplProd bs) := Nat.mul_le_mul_left b ih
        _ = N * (b * sumComplProd bs) := by ac_rfl
    omega

theorem unitFracEq_length_mul_le {N a : Nat} {B : List Nat}
    (hB : ∀ b ∈ B, b ≤ N) (heq : UnitFracEq a B) :
    B.length * a ≤ N := by
  have hpos : 0 < prodList B := prodList_pos B heq.2.1
  have hsum_pos : 0 < sumComplProd B := by
    rcases Nat.eq_zero_or_pos (sumComplProd B) with hz | hp
    · have : prodList B = 0 := by rw [heq.2.2.2.2.2, hz, Nat.mul_zero]
      omega
    · exact hp
  have hle := length_mul_prod_le_N_sum B hB
  rw [heq.2.2.2.2.2] at hle
  have hle' : (B.length * a) * sumComplProd B ≤ N * sumComplProd B := by
    simpa [Nat.mul_assoc] using hle
  exact Nat.le_of_mul_le_mul_right hle' hsum_pos

theorem erdos301_no_rep_gt_half {N a : Nat} {B : List Nat}
    (ha : N < 2 * a) (hB : ∀ b ∈ B, b ≤ N) : ¬ UnitFracEq a B := by
  intro heq
  have hle := unitFracEq_length_mul_le hB heq
  have h2 : 2 * a ≤ B.length * a := Nat.mul_le_mul_right a heq.2.2.1
  omega

theorem erdos301_only_two_term_gt_third {N a : Nat} {B : List Nat}
    (ha : N < 3 * a) (hB : ∀ b ∈ B, b ≤ N) (heq : UnitFracEq a B) :
    B.length = 2 := by
  have hle := unitFracEq_length_mul_le hB heq
  have hge := heq.2.2.1
  have hlt : B.length < 3 := by
    rcases Nat.lt_or_ge B.length 3 with h1 | h1
    · exact h1
    · have : 3 * a ≤ B.length * a := Nat.mul_le_mul_right a h1
      omega
  omega

theorem erdos301_lower_half (N : Nat) :
    ∃ A : List Nat, ValidSet N A ∧ 2 * A.length ≥ N := by
  let A := (List.range (N - N / 2)).map (fun i => N / 2 + 1 + i)
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact pairwise_map_inj List.nodup_range (fun i j h => by omega)
  · intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hlt := List.mem_range.mp hi
    omega
  · intro a ha B hBA heq
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have ha_gt : N < 2 * (N / 2 + 1 + i) := by omega
    have hB_le : ∀ b ∈ B, b ≤ N := by
      intro b hb
      rcases List.mem_map.mp (hBA b hb) with ⟨j, hj, rfl⟩
      have hlt := List.mem_range.mp hj
      omega
    exact erdos301_no_rep_gt_half ha_gt hB_le heq
  · simp [A]
    omega

theorem coprime_mul_add {x m : Nat} (hg : Nat.gcd x m = 1) :
    Nat.gcd (x * m) (x + m) = 1 := by
  have h1 : Nat.gcd x (x + m) = 1 := by
    rw [Nat.add_comm x m, Nat.gcd_add_self_right, hg]
  have h2 : Nat.gcd m (x + m) = 1 := by
    rw [Nat.gcd_add_self_right, Nat.gcd_comm, hg]
  exact Nat.Coprime.mul_left h1 h2

theorem erdos301_two_term_param {a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (heq : b * c = a * (b + c)) :
    ∃ y x m : Nat, 0 < y ∧ 0 < x ∧ x < m ∧ Nat.gcd x m = 1 ∧
      a = y * x * m ∧ b = y * x * (x + m) ∧ c = y * m * (x + m) := by
  have hb_pos : 0 < b := by omega
  have hg_pos : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left c hb_pos
  have hd1 := Nat.gcd_dvd_left b c
  have hd2 := Nat.gcd_dvd_right b c
  generalize hg_eq : Nat.gcd b c = g at hg_pos hd1 hd2
  rcases hd1 with ⟨x, hx⟩
  rcases hd2 with ⟨m, hm⟩
  have hxm_cop : Nat.gcd x m = 1 := by
    have hmul : g * Nat.gcd x m = g := by
      calc g * Nat.gcd x m
          = Nat.gcd (g * x) (g * m) := (Nat.gcd_mul_left g x m).symm
        _ = Nat.gcd b c := by rw [← hx, ← hm]
        _ = g := hg_eq
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (Nat.mul_one g).symm)
  have hx_pos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with hz | hp
    · rw [hz, Nat.mul_zero] at hx; omega
    · exact hp
  have hx_lt_m : x < m := by
    have hlt : g * x < g * m := by rw [← hx, ← hm]; exact hbc
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hred : g * (x * m) = a * (x + m) := by
    have hmul : g * (g * (x * m)) = g * (a * (x + m)) := by
      calc g * (g * (x * m))
          = (g * x) * (g * m) := by ac_rfl
        _ = b * c := by rw [← hx, ← hm]
        _ = a * (b + c) := heq
        _ = a * (g * x + g * m) := by rw [hx, hm]
        _ = a * (g * (x + m)) := by rw [← Nat.mul_add]
        _ = g * (a * (x + m)) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hdvd : (x + m) ∣ g * (x * m) := ⟨a, by rw [hred, Nat.mul_comm]⟩
  have hcop : Nat.Coprime (x + m) (x * m) := by
    rw [Nat.Coprime, Nat.gcd_comm]
    exact coprime_mul_add hxm_cop
  have hdg : (x + m) ∣ g := hcop.dvd_of_dvd_mul_right hdvd
  rcases hdg with ⟨y, hy⟩
  have hy_pos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with hz | hp
    · rw [hz, Nat.mul_zero] at hy; omega
    · exact hp
  have ha_eq : a = y * x * m := by
    have h1 : (x + m) * (y * x * m) = (x + m) * a := by
      calc (x + m) * (y * x * m) = ((x + m) * y) * (x * m) := by ac_rfl
        _ = g * (x * m) := by rw [← hy]
        _ = a * (x + m) := hred
        _ = (x + m) * a := Nat.mul_comm ..
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < x + m) h1).symm
  refine ⟨y, x, m, hy_pos, hx_pos, hx_lt_m, hxm_cop, ha_eq, ?_, ?_⟩
  · rw [hx, hy]; ac_rfl
  · rw [hm, hy]; ac_rfl

/-! ## Section 3: Proof-carrying DPLL hitting-set checker -/

def memB (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memB x ys

theorem memB_eq_true {x : Nat} : ∀ {xs : List Nat}, memB x xs = true ↔ x ∈ xs
  | [] => by simp [memB]
  | y :: ys => by
    simp only [memB]
    by_cases h : (x == y) = true
    · have hxy : x = y := beq_iff_eq.mp h
      subst hxy
      simp
    · have hne : x ≠ y := fun he => h (beq_iff_eq.mpr he)
      simp only [h, Bool.false_eq_true, ↓reduceIte, memB_eq_true, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => absurd e hne) id⟩

theorem memB_eq_false {x : Nat} {xs : List Nat} : memB x xs = false ↔ x ∉ xs := by
  constructor
  · intro h hm
    have := memB_eq_true.mpr hm
    rw [h] at this; cases this
  · intro h
    cases hb : memB x xs
    · rfl
    · exact absurd (memB_eq_true.mp hb) h

def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !memB x xs && nodupB xs

theorem nodupB_sound : ∀ {xs : List Nat}, nodupB xs = true → xs.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    exact ⟨memB_eq_false.mp h.1, nodupB_sound h.2⟩

def allInB (xs : List Nat) (ys : List Nat) : Bool :=
  xs.all (fun x => memB x ys)

theorem allInB_sound {xs ys : List Nat} (h : allInB xs ys = true) :
    ∀ x ∈ xs, x ∈ ys := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  exact memB_eq_true.mp this

def checkId (box : List Nat) : List Nat → Bool
  | a :: bs =>
    (0 < a) && bs.all (fun b => 0 < b) && (2 ≤ bs.length) &&
    nodupB (a :: bs) && allInB (a :: bs) box &&
    (prodList bs == a * sumComplProd bs)
  | [] => false

theorem checkId_sound {box id : List Nat} (h : checkId box id = true) :
    ∃ a bs, id = a :: bs ∧ UnitFracEq a bs ∧ (∀ x ∈ a :: bs, x ∈ box) := by
  cases id with
  | nil => simp [checkId] at h
  | cons a bs =>
    simp only [checkId, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨ha, hbs⟩, hlen⟩, hnd⟩, hin⟩, heq⟩
    have hnd' := nodupB_sound hnd
    rw [List.nodup_cons] at hnd'
    refine ⟨a, bs, rfl, ?_, allInB_sound hin⟩
    exact ⟨ha, fun b hb => of_decide_eq_true (List.all_eq_true.mp hbs b hb), hlen, hnd'.2, hnd'.1, heq⟩

def allDisjoint (used : List Nat) : List (List Nat) → Bool
  | [] => true
  | xs :: xss =>
    xs.all (fun x => !memB x used) && allDisjoint (xs ++ used) xss

theorem count_disjoint_hits : ∀ (used : List Nat) (xss : List (List Nat)) (rem : List Nat),
    rem.Nodup →
    allDisjoint used xss = true →
    (∀ xs ∈ xss, ∃ x ∈ xs, x ∈ rem) →
    (rem.filter (fun x => !memB x used)).length ≥ xss.length
  | _, [], _, _, _, _ => Nat.zero_le _
  | used, xs :: xss, rem, hnd, hdisj, hhit => by
    simp only [allDisjoint, Bool.and_eq_true] at hdisj
    rcases hhit xs (List.Mem.head xss) with ⟨w, hw_xs, hw_rem⟩
    have hw_not_used : w ∉ used := by
      have := List.all_eq_true.mp hdisj.1 w hw_xs
      simp only [Bool.not_eq_true'] at this
      exact memB_eq_false.mp this
    have hrem' := count_disjoint_hits (xs ++ used) xss rem hnd hdisj.2
      (fun ys hy => hhit ys (List.Mem.tail xs hy))
    have hsub : ∀ z ∈ rem.filter (fun x => !memB x (xs ++ used)),
        z ∈ (rem.filter (fun x => !memB x used)).erase w := by
      intro z hz
      rw [List.mem_filter] at hz
      have hnot : z ∉ xs ++ used := by
        have := hz.2; simp only [Bool.not_eq_true'] at this
        exact memB_eq_false.mp this
      have hne : z ≠ w := fun he => hnot (he ▸ List.mem_append_left used hw_xs)
      have hz_used : z ∉ used := fun hu => hnot (List.mem_append_right xs hu)
      have hz_f : z ∈ rem.filter (fun x => !memB x used) :=
        List.mem_filter.mpr ⟨hz.1, by simp [memB_eq_false.mpr hz_used]⟩
      exact (List.mem_erase_of_ne hne).mpr hz_f
    have hlen_sub := nodup_length_le_of_subset (hnd.filter _) hsub
    have hw_f : w ∈ rem.filter (fun x => !memB x used) :=
      List.mem_filter.mpr ⟨hw_rem, by simp [memB_eq_false.mpr hw_not_used]⟩
    have hlen_erase : ((rem.filter (fun x => !memB x used)).erase w).length + 1 =
        (rem.filter (fun x => !memB x used)).length := by
      rw [List.length_erase_of_mem hw_f]
      have hpos : 0 < (rem.filter (fun x => !memB x used)).length :=
        List.length_pos_of_mem hw_f
      omega
    simp only [List.length_cons]
    omega

inductive DpllCert where
  | done : DpllCert
  | contra : List Nat → DpllCert
  | unit : Nat → List Nat → DpllCert → DpllCert
  | disj : List (List Nat) → DpllCert
  | br : Nat → DpllCert → DpllCert → DpllCert

def checkCert (box forced omitted : List Nat) (need : Nat) : DpllCert → Bool
  | .done => need == 0
  | .contra id =>
    checkId box id && id.all (fun x => memB x forced)
  | .unit u id rest =>
    0 < need && !memB u omitted &&
    checkId box id &&
    id.all (fun x => (x == u) || memB x forced) &&
    checkCert box forced (u :: omitted) (need - 1) rest
  | .disj ids =>
    (need ≤ ids.length) &&
    ids.all (fun id => checkId box id) &&
    allDisjoint (forced ++ omitted) (ids.map (fun id => id.filter (fun x => !memB x forced)))
  | .br x cIn cOut =>
    0 < need && !memB x forced && !memB x omitted &&
    checkCert box (x :: forced) omitted need cIn &&
    checkCert box forced (x :: omitted) (need - 1) cOut

theorem checkCert_sound (box : List Nat) :
    ∀ (c : DpllCert) (forced omitted : List Nat) (need : Nat) (rem : List Nat),
      checkCert box forced omitted need c = true →
      rem.Nodup →
      omitted.Nodup →
      (∀ x ∈ omitted, x ∈ rem) →
      (∀ x ∈ forced, x ∉ rem) →
      (∀ id, checkId box id = true → ∃ x ∈ id, x ∈ rem) →
      rem.length ≥ omitted.length + need
  | .done, _, omitted, need, rem, hc, _, hndO, hO, _, _ => by
    simp only [checkCert, beq_iff_eq] at hc
    subst hc
    have := nodup_length_le_of_subset hndO hO
    omega
  | .contra id, forced, _, _, rem, hc, _, _, _, hF, hhit => by
    simp only [checkCert, Bool.and_eq_true] at hc
    rcases hhit id hc.1 with ⟨x, hx_id, hx_rem⟩
    have hx_f : x ∈ forced := memB_eq_true.mp (List.all_eq_true.mp hc.2 x hx_id)
    exact absurd hx_rem (hF x hx_f)
  | .unit u id rest, forced, omitted, need, rem, hc, hndR, hndO, hO, hF, hhit => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨hneed, hu_no⟩, hid⟩, hall⟩, hrest⟩
    have hu_rem : u ∈ rem := by
      rcases hhit id hid with ⟨x, hx_id, hx_rem⟩
      have hx_or := List.all_eq_true.mp hall x hx_id
      simp only [Bool.or_eq_true, beq_iff_eq] at hx_or
      rcases hx_or with hxu | hf
      · subst hxu; exact hx_rem
      · exact absurd hx_rem (hF x (memB_eq_true.mp hf))
    have hndO' : (u :: omitted).Nodup := List.nodup_cons.mpr ⟨memB_eq_false.mp hu_no, hndO⟩
    have hO' : ∀ x ∈ u :: omitted, x ∈ rem := fun x hx =>
      (List.mem_cons.mp hx).elim (fun e => e ▸ hu_rem) (hO x)
    have ih := checkCert_sound box rest forced (u :: omitted) (need - 1) rem hrest hndR hndO' hO' hF hhit
    simp only [List.length_cons] at ih
    omega
  | .disj ids, forced, omitted, need, rem, hc, hndR, hndO, hO, hF, hhit => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hneed, hids⟩, hdisj⟩
    have hhits' : ∀ xs ∈ ids.map (fun id => id.filter (fun x => !memB x forced)),
        ∃ x ∈ xs, x ∈ rem := by
      intro xs hxs
      rcases List.mem_map.mp hxs with ⟨id, hid_mem, rfl⟩
      rcases hhit id (List.all_eq_true.mp hids id hid_mem) with ⟨w, hw_id, hw_rem⟩
      have hw_nf : w ∉ forced := fun hf => hF w hf hw_rem
      refine ⟨w, List.mem_filter.mpr ⟨hw_id, by simp [memB_eq_false.mpr hw_nf]⟩, hw_rem⟩
    have hfilt_ge := count_disjoint_hits (forced ++ omitted)
      (ids.map (fun id => id.filter (fun x => !memB x forced))) rem hndR hdisj hhits'
    rw [List.length_map] at hfilt_ge
    have hsub_omit : ∀ x ∈ omitted, x ∈ rem.filter (fun y => memB y (forced ++ omitted)) := by
      intro x hx
      exact List.mem_filter.mpr ⟨hO x hx, memB_eq_true.mpr (List.mem_append_right forced hx)⟩
    have hlen_omit := nodup_length_le_of_subset hndO hsub_omit
    have htot := length_filter_part rem (fun y => memB y (forced ++ omitted))
    omega
  | .br x cIn cOut, forced, omitted, need, rem, hc, hndR, hndO, hO, hF, hhit => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨hneed, _⟩, hx_no⟩, hcIn⟩, hcOut⟩
    by_cases hx : x ∈ rem
    · have hndO' : (x :: omitted).Nodup := List.nodup_cons.mpr ⟨memB_eq_false.mp hx_no, hndO⟩
      have hO' : ∀ y ∈ x :: omitted, y ∈ rem := fun y hy =>
        (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hO y)
      have ih := checkCert_sound box cOut forced (x :: omitted) (need - 1) rem hcOut hndR hndO' hO' hF hhit
      simp only [List.length_cons] at ih
      omega
    · have hF' : ∀ y ∈ x :: forced, y ∉ rem := fun y hy =>
        (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hF y)
      exact checkCert_sound box cIn (x :: forced) omitted need rem hcIn hndR hndO hO hF' hhit

theorem omitted_ge_of_cert {box : List Nat} {need : Nat} {cert : DpllCert}
    (hc : checkCert box [] [] need cert = true)
    (hbox_nodup : box.Nodup)
    {a : Nat} (ha : 0 < a) {A : List Nat} (hA : UnitFracFree A) :
    (box.filter (fun x => !memB (a * x) A)).length ≥ need := by
  let rem := box.filter (fun x => !memB (a * x) A)
  have hhit : ∀ id, checkId box id = true → ∃ x ∈ id, x ∈ rem := by
    intro id hid
    rcases checkId_sound hid with ⟨hd, bs, rfl, hufe, hsub⟩
    by_cases hall : ∀ x ∈ hd :: bs, a * x ∈ A
    · have hsc := unitFracEq_scale ha hufe
      have hhd_in : a * hd ∈ A := hall hd (List.Mem.head bs)
      have hbs_in : ∀ y ∈ bs.map (a * ·), y ∈ A := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact hall b (List.Mem.tail hd hb)
      exact absurd hsc (hA (a * hd) hhd_in (bs.map (a * ·)) hbs_in)
    · have hex : ∃ x ∈ hd :: bs, a * x ∉ A := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro x hx
        apply Classical.byContradiction
        intro hna
        exact hno ⟨x, hx, hna⟩
      rcases hex with ⟨x, hx_id, hx_na⟩
      refine ⟨x, hx_id, List.mem_filter.mpr ⟨hsub x hx_id, by simp [memB_eq_false.mpr hx_na]⟩⟩
  have hres := checkCert_sound box cert [] [] need rem hc
    (hbox_nodup.filter _) List.Pairwise.nil (fun _ h => by cases h) (fun _ h => by cases h) hhit
  simpa using hres

/-! ## Section 4: The 13 verified certificates for `Box 4x3x2` (`983/1170 = 0.840171`) -/

def box432 : List Nat := [
  1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360
]
def subBox (e : Nat) : List Nat := box432.filter (· ≤ e)
def cutoffs : List Nat := [6, 12, 15, 20, 30, 36, 40, 45, 60, 90, 120, 180, 360]

-- Auto-generated DPLL certificates for Box 4x3x2 (983/1170)

def cert_6 : DpllCert := .disj [[2,3,6]]

def cert_12 : DpllCert := .br 3 (.disj [[2,3,6],[3,4,12]]) (.disj [[4,6,12]])

def cert_15 : DpllCert := .br 6 (.disj [[2,3,6],[4,6,12],[6,10,15]]) (.br 3 (.disj [[3,4,12],[2,3,10,15]]) (.disj [[4,10,12,15]]))

def cert_20 : DpllCert := .br 6 (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,15]]) (.br 4 (.br 12 (.unit 3 [3,4,12] (.disj [[4,5,20],[4,9,12,18]])) (.disj [[4,5,20],[2,3,9,18]])) (.disj [[2,3,9,18],[5,12,15,20]]))

def cert_30 : DpllCert := .br 6 (.disj [[2,3,6],[4,6,12],[5,6,30],[6,8,24],[6,9,18]]) (.br 12 (.br 20 (.unit 30 [12,20,30] (.disj [[3,4,12],[8,12,24],[5,12,15,20]])) (.disj [[3,4,12],[8,12,24],[10,15,30]])) (.disj [[4,5,20],[10,15,30],[2,3,8,24]]))

def cert_36 : DpllCert := .br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[8,12,24],[9,12,36],[4,10,12,15]]))) (.br 6 (.disj [[2,3,6],[5,6,30],[6,8,24],[6,9,18],[6,10,15]]) (.disj [[8,12,24],[9,12,36],[12,20,30],[2,3,10,15]]))) (.br 6 (.disj [[2,3,6],[5,6,30],[6,8,24],[6,9,18],[6,10,15]]) (.br 30 (.br 20 (.disj [[4,5,20],[10,15,30],[8,20,24,30],[9,20,30,36]]) (.disj [[10,15,30],[5,8,24,30],[2,3,9,18]])) (.br 3 (.disj [[4,5,20],[2,3,8,24],[3,9,10,15,18]]) (.disj [[4,5,20],[8,18,24,36]]))))

def cert_40 : DpllCert := .br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.br 20 (.unit 5 [4,5,20] (.unit 30 [12,20,30] (.disj [[8,12,24],[9,12,36],[4,10,12,15]]))) (.br 10 (.unit 15 [4,10,12,15] (.br 24 (.unit 8 [8,12,24] (.unit 40 [4,10,12,24,40] (.disj [[9,12,36]]))) (.disj [[8,10,40],[9,12,36]]))) (.br 18 (.unit 36 [12,18,36] (.unit 9 [4,9,12,18] (.disj [[8,12,24]]))) (.disj [[8,12,24],[9,12,36]])))))) (.br 24 (.unit 8 [8,12,24] (.br 20 (.unit 30 [12,20,30] (.br 5 (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.unit 40 [5,12,20,24,40] (.disj [[9,12,36]])))) (.disj [[9,12,36],[15,24,40],[2,3,6]]))) (.br 6 (.disj [[2,3,6],[5,6,30],[6,9,18],[6,10,15]]) (.disj [[9,12,36],[15,24,40],[3,5,10,30]])))) (.br 20 (.unit 30 [12,20,30] (.br 5 (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.disj [[9,12,36],[5,8,20,40]]))) (.disj [[9,12,36],[2,3,6],[8,10,40]]))) (.br 6 (.disj [[2,3,6],[5,6,30],[6,9,18],[6,10,15]]) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[8,10,40]]))) (.disj [[8,10,40],[2,3,9,18]])))))) (.br 6 (.br 10 (.unit 15 [6,10,15] (.br 30 (.unit 5 [5,6,30] (.disj [[2,3,6],[6,8,24],[6,9,18],[4,6,20,30]])) (.disj [[2,3,6],[6,8,24],[6,9,18],[4,5,20]]))) (.br 18 (.unit 9 [6,9,18] (.disj [[2,3,6],[5,6,30],[6,8,24],[4,6,18,36]])) (.br 30 (.unit 5 [5,6,30] (.disj [[2,3,6],[6,8,24],[4,6,20,30]])) (.disj [[2,3,6],[6,8,24],[4,5,20]])))) (.br 10 (.br 30 (.unit 15 [10,15,30] (.br 5 (.unit 3 [3,5,10,30] (.disj [[4,5,20],[8,10,40],[5,9,18,30]])) (.br 40 (.unit 8 [8,10,40] (.unit 24 [10,24,30,40] (.disj [[3,4,20,30]]))) (.disj [[3,4,20,30],[8,18,24,36]])))) (.br 40 (.unit 8 [8,10,40] (.disj [[15,24,40],[4,5,20],[2,3,9,18]])) (.disj [[4,5,20],[2,3,10,15],[8,18,24,36]]))) (.br 20 (.br 5 (.unit 4 [4,5,20] (.br 8 (.unit 40 [5,8,20,40] (.disj [[5,8,24,30],[3,5,18,20,36]])) (.disj [[15,24,40],[5,9,18,30]]))) (.br 30 (.disj [[3,4,20,30],[8,20,24,30],[9,20,30,36]]) (.disj [[15,24,40],[2,3,9,18]]))) (.br 24 (.disj [[15,24,40],[2,3,8,24],[5,9,18,30]]) (.disj [[2,3,9,18],[8,15,30,40]])))))

def cert_45 : DpllCert := .br 12 (.br 30 (.unit 20 [12,20,30] (.br 6 (.unit 4 [4,6,12] (.unit 5 [5,6,30] (.disj [[2,3,6],[6,8,24],[6,9,18],[6,10,15],[12,30,36,45]]))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 45 [12,30,36,45] (.disj [[3,4,12],[8,12,24],[10,15,30]])))) (.br 10 (.unit 15 [10,15,30] (.br 24 (.unit 8 [8,12,24] (.unit 40 [10,24,30,40] (.disj [[3,4,12],[18,30,45]]))) (.disj [[3,4,12],[8,10,40],[18,30,45]]))) (.br 24 (.unit 8 [8,12,24] (.disj [[3,4,12],[15,24,40],[18,30,45]])) (.disj [[3,4,12],[18,30,45],[8,15,30,40]])))))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[4,5,20],[8,12,24],[4,10,12,15]]))) (.disj [[4,5,20],[8,12,24],[4,9,12,18],[4,10,12,15]])))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 24 (.unit 8 [8,12,24] (.disj [[15,24,40],[20,36,45],[2,3,6]])) (.disj [[20,36,45],[2,3,6],[8,10,40]])))) (.br 24 (.unit 8 [8,12,24] (.br 15 (.unit 40 [15,24,40] (.disj [[6,10,15],[5,12,15,20],[2,3,9,18]])) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,24,40]]) (.br 5 (.disj [[3,5,12,20],[5,9,24,40,45]]) (.disj [[2,3,9,18]]))))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,15],[5,8,20,40]]) (.br 5 (.disj [[3,5,12,20],[8,10,40],[5,9,15,45]]) (.disj [[8,10,40],[2,3,9,18]]))))))) (.br 30 (.br 6 (.unit 5 [5,6,30] (.br 10 (.unit 15 [6,10,15] (.br 24 (.unit 8 [6,8,24] (.unit 40 [6,10,24,40] (.disj [[2,3,6],[6,9,18],[4,6,20,30]]))) (.disj [[2,3,6],[6,9,18],[8,10,40],[4,6,20,30]]))) (.br 20 (.unit 4 [4,6,20,30] (.disj [[2,3,6],[6,8,24],[6,9,18],[20,36,45]])) (.disj [[2,3,6],[6,8,24],[6,9,18],[4,6,30,36,45]])))) (.br 10 (.unit 15 [10,15,30] (.br 5 (.unit 3 [3,5,10,30] (.br 8 (.unit 40 [8,10,40] (.unit 24 [5,8,24,30] (.disj [[4,5,20],[18,30,45]]))) (.disj [[4,5,20],[18,30,45],[10,24,30,40]]))) (.br 20 (.disj [[8,10,40],[18,30,45],[3,4,20,30],[9,20,30,36]]) (.br 40 (.unit 8 [8,10,40] (.unit 24 [10,24,30,40] (.disj [[18,30,45]]))) (.disj [[18,30,45],[2,3,8,24]]))))) (.br 20 (.br 5 (.unit 4 [4,5,20] (.br 8 (.unit 40 [5,8,20,40] (.unit 24 [5,8,24,30] (.disj [[18,30,45],[9,20,30,36]]))) (.disj [[18,30,45],[9,20,30,36],[15,24,40]]))) (.disj [[18,30,45],[3,4,20,30],[8,20,24,30],[9,20,30,36]])) (.br 18 (.unit 45 [18,30,45] (.disj [[5,9,18,30],[15,24,40],[3,4,18,36]])) (.br 8 (.disj [[5,8,24,30],[8,15,30,40],[2,3,9,30,45]]) (.disj [[15,24,40],[3,5,9,45]])))))) (.br 6 (.br 24 (.unit 8 [6,8,24] (.br 15 (.unit 10 [6,10,15] (.unit 40 [15,24,40] (.disj [[2,3,6],[6,9,18],[4,5,20]]))) (.disj [[2,3,6],[6,9,18],[6,10,24,40],[4,5,20]]))) (.br 18 (.unit 9 [6,9,18] (.disj [[2,3,6],[6,10,15],[4,6,18,36],[5,8,20,40]])) (.br 10 (.unit 15 [6,10,15] (.disj [[2,3,6],[8,10,40],[4,5,20]])) (.br 5 (.disj [[2,3,6],[4,5,20],[5,9,15,45]]) (.disj [[2,3,6],[20,36,45]]))))) (.br 5 (.br 20 (.unit 4 [4,5,20] (.br 40 (.unit 8 [5,8,20,40] (.disj [[15,24,40],[20,36,45],[2,3,9,18]])) (.br 36 (.unit 45 [20,36,45] (.br 18 (.unit 3 [3,5,18,20,36] (.unit 15 [5,15,18,20,36] (.done))) (.disj [[2,3,8,24]]))) (.br 9 (.br 3 (.unit 45 [3,5,9,45] (.disj [[2,3,9,18]])) (.disj [[5,9,15,45]])) (.disj [[2,3,8,24]]))))) (.br 45 (.br 9 (.unit 3 [3,5,9,45] (.unit 15 [5,9,15,45] (.disj [[4,5,36,45],[5,9,24,40,45]]))) (.br 36 (.unit 4 [4,5,36,45] (.disj [[5,8,36,40,45],[2,3,10,15]])) (.br 40 (.disj [[8,10,40],[15,24,40]]) (.disj [[2,3,8,24]])))) (.br 10 (.br 40 (.unit 8 [8,10,40] (.disj [[15,24,40],[2,3,9,18]])) (.disj [[2,3,10,15],[8,18,24,36]])) (.disj [[15,24,40],[2,3,9,18]])))) (.br 10 (.br 40 (.unit 8 [8,10,40] (.disj [[15,24,40],[20,36,45],[2,3,9,18]])) (.br 3 (.disj [[2,3,10,15],[20,36,45],[3,8,9,18,24]]) (.br 36 (.disj [[20,36,45],[8,18,24,36]]) (.disj [[4,9,15,20,45]])))) (.disj [[15,24,40],[20,36,45],[2,3,9,18]])))))

def cert_60 : DpllCert := .br 12 (.br 60 (.unit 10 [10,12,60] (.unit 15 [12,15,60] (.br 30 (.unit 20 [12,20,30] (.br 5 (.unit 6 [5,6,30] (.unit 4 [4,5,30,60] (.unit 3 [3,5,12,30,60] (.disj [[8,12,24],[9,12,36],[18,30,45]])))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 45 [12,30,36,45] (.disj [[3,4,12],[8,12,24]])))) (.br 6 (.unit 4 [4,6,12] (.disj [[2,3,6],[6,8,24],[6,9,18]])) (.disj [[3,4,12],[8,12,24],[18,30,45]]))))) (.br 8 (.unit 24 [8,12,24] (.unit 40 [8,12,40,60] (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[9,12,36]]))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[20,36,45]]))) (.disj [[2,3,6],[5,9,20,45,60]]))))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[9,12,36],[24,40,60]]))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[20,36,45],[24,40,60]]))) (.disj [[24,40,60],[2,3,6],[5,9,20,45,60]]))))))) (.br 30 (.unit 20 [12,20,30] (.br 6 (.unit 4 [4,6,12] (.unit 5 [5,6,30] (.disj [[2,3,6],[6,8,24],[6,9,18],[6,10,15],[12,30,36,45]]))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 45 [12,30,36,45] (.disj [[3,4,12],[8,12,24],[10,15,30]])))) (.br 10 (.unit 15 [10,15,30] (.br 24 (.unit 8 [8,12,24] (.unit 40 [10,24,30,40] (.disj [[3,4,12],[18,30,45]]))) (.disj [[3,4,12],[8,10,40],[18,30,45]]))) (.br 24 (.unit 8 [8,12,24] (.disj [[3,4,12],[15,24,40],[18,30,45]])) (.disj [[3,4,12],[18,30,45],[8,15,30,40]])))))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[4,5,20],[8,12,24],[4,10,12,15]]))) (.disj [[4,5,20],[8,12,24],[4,9,12,18],[4,10,12,15]])))) (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 24 (.unit 8 [8,12,24] (.disj [[15,24,40],[20,36,45],[2,3,6]])) (.disj [[20,36,45],[2,3,6],[8,10,40]])))) (.br 24 (.unit 8 [8,12,24] (.br 15 (.unit 40 [15,24,40] (.disj [[6,10,15],[5,12,15,20],[2,3,9,18]])) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,24,40]]) (.br 5 (.disj [[3,5,12,20],[5,9,24,40,45]]) (.disj [[2,3,9,18]]))))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,15],[5,8,20,40]]) (.br 5 (.disj [[3,5,12,20],[8,10,40],[5,9,15,45]]) (.disj [[8,10,40],[2,3,9,18]])))))))) (.br 30 (.br 20 (.unit 60 [20,30,60] (.br 6 (.unit 5 [5,6,30] (.unit 4 [4,6,20,30] (.disj [[2,3,6],[6,8,24],[6,9,18],[6,10,15],[20,36,45]]))) (.br 5 (.unit 4 [4,5,20] (.br 8 (.unit 40 [5,8,20,40] (.unit 24 [5,8,24,30] (.disj [[10,15,30],[18,30,45],[9,20,30,36]]))) (.br 9 (.unit 18 [5,9,18,30] (.unit 36 [9,20,30,36] (.disj [[10,15,30],[3,5,9,45]]))) (.br 10 (.unit 15 [10,15,30] (.unit 3 [3,5,10,30] (.disj [[18,30,45]]))) (.disj [[18,30,45],[15,24,40]]))))) (.disj [[10,15,30],[18,30,45],[3,4,20,30],[8,20,24,30],[9,20,30,36]])))) (.br 6 (.unit 5 [5,6,30] (.br 15 (.unit 10 [6,10,15] (.br 60 (.unit 4 [4,6,15,60] (.disj [[2,3,6],[6,8,24],[6,9,18],[15,36,45,60]])) (.disj [[2,3,6],[6,8,24],[6,9,18],[4,6,30,36,45]]))) (.br 18 (.unit 9 [6,9,18] (.unit 45 [18,30,45] (.disj [[2,3,6],[6,8,24],[4,6,18,36]]))) (.br 24 (.unit 8 [6,8,24] (.disj [[2,3,6],[24,40,60],[6,9,30,45]])) (.disj [[2,3,6],[6,9,30,45],[8,10,40]]))))) (.br 10 (.unit 15 [10,15,30] (.br 40 (.unit 8 [8,10,40] (.unit 24 [10,24,30,40] (.br 5 (.unit 3 [3,5,10,30] (.disj [[18,30,45],[4,5,30,60]])) (.br 45 (.unit 18 [18,30,45] (.disj [[10,30,36,45,60]])) (.disj [[10,18,36,60]]))))) (.br 5 (.unit 3 [3,5,10,30] (.disj [[18,30,45],[4,5,30,60],[5,8,24,30]])) (.br 18 (.unit 45 [18,30,45] (.disj [[10,18,36,60],[2,3,9,18]])) (.disj [[10,30,36,45,60],[2,3,8,24]]))))) (.br 5 (.br 45 (.unit 18 [18,30,45] (.br 8 (.unit 24 [5,8,24,30] (.disj [[3,5,9,45],[4,5,30,60],[8,15,30,40]])) (.disj [[3,5,9,45],[4,5,30,60],[15,24,40]]))) (.br 8 (.unit 24 [5,8,24,30] (.disj [[4,5,30,60],[5,9,18,30],[8,15,30,40]])) (.disj [[4,5,30,60],[5,9,18,30],[15,24,40]]))) (.br 18 (.unit 45 [18,30,45] (.br 24 (.disj [[15,24,40],[8,18,24,36],[2,3,9,18]]) (.disj [[2,3,9,18],[8,15,30,40]]))) (.br 40 (.br 15 (.unit 24 [15,24,40] (.unit 8 [8,15,30,40] (.disj [[3,4,15,60]]))) (.disj [[24,40,60],[2,3,9,30,45]])) (.disj [[2,3,8,24],[9,15,36,60]]))))))) (.br 15 (.br 60 (.unit 20 [15,20,60] (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.disj [[2,3,6],[6,8,24],[6,9,18],[15,36,45,60]]))) (.br 24 (.unit 40 [15,24,40] (.unit 8 [8,15,24,60] (.br 36 (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.disj [[3,4,15,60]]))) (.disj [[3,4,15,60],[5,9,15,45]])))) (.br 36 (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.disj [[3,4,15,60],[10,18,36,60]]))) (.disj [[3,4,15,60],[8,10,40],[5,9,15,45]]))))) (.br 6 (.unit 10 [6,10,15] (.br 24 (.unit 8 [6,8,24] (.unit 40 [15,24,40] (.disj [[2,3,6],[6,9,18],[4,5,20]]))) (.br 9 (.unit 18 [6,9,18] (.br 45 (.unit 5 [5,9,15,45] (.disj [[2,3,6],[20,36,45]])) (.disj [[2,3,6],[4,5,20]]))) (.br 36 (.disj [[2,3,6],[20,36,45],[4,6,18,36]]) (.disj [[2,3,6],[4,5,20]]))))) (.br 40 (.unit 24 [15,24,40] (.br 5 (.br 20 (.unit 4 [4,5,20] (.unit 8 [5,8,20,40] (.disj [[20,36,45],[2,3,10,15]]))) (.disj [[8,10,40],[5,9,15,45],[3,4,18,36]])) (.disj [[8,10,40],[20,36,45],[2,3,9,18]]))) (.br 3 (.br 9 (.br 18 (.unit 2 [2,3,9,18] (.unit 10 [3,9,10,15,18] (.disj [[3,4,18,36],[3,5,9,45]]))) (.br 45 (.unit 5 [3,5,9,45] (.disj [[20,36,45],[2,3,10,15]])) (.disj [[2,3,10,15],[4,5,20]]))) (.disj [[2,3,10,15],[4,5,20],[8,18,24,36]])) (.br 5 (.disj [[4,5,20],[5,9,15,45],[8,18,24,36]]) (.br 36 (.disj [[20,36,45],[8,18,24,36]]) (.disj [[4,9,15,20,45]]))))))) (.br 6 (.br 8 (.unit 24 [6,8,24] (.br 40 (.unit 10 [8,10,40] (.unit 60 [6,8,40,60] (.disj [[2,3,6],[6,9,18],[5,8,20,40]]))) (.disj [[2,3,6],[6,9,18],[4,5,20],[6,10,36,45,60]]))) (.br 18 (.unit 9 [6,9,18] (.br 36 (.unit 4 [4,6,18,36] (.disj [[2,3,6],[20,36,45],[10,18,36,60]])) (.disj [[2,3,6],[4,5,20],[24,40,60]]))) (.br 20 (.disj [[2,3,6],[4,5,20],[20,36,45],[6,10,20,60]]) (.disj [[2,3,6],[24,40,60],[4,5,36,45]])))) (.br 40 (.br 8 (.unit 10 [8,10,40] (.br 5 (.unit 20 [5,8,20,40] (.disj [[24,40,60],[5,8,36,40,45],[2,3,9,18]])) (.disj [[24,40,60],[20,36,45],[2,3,9,18]]))) (.br 60 (.unit 24 [24,40,60] (.br 20 (.disj [[4,5,20],[20,36,45],[2,3,10,20,60]]) (.disj [[10,18,36,60],[3,5,9,45]]))) (.br 20 (.disj [[4,5,20],[20,36,45],[2,3,9,18]]) (.disj [[2,3,9,18],[4,5,36,45]])))) (.br 20 (.br 36 (.unit 45 [20,36,45] (.disj [[4,5,20],[8,18,24,36],[2,3,10,20,60]])) (.br 5 (.unit 4 [4,5,20] (.br 9 (.br 45 (.unit 3 [3,5,9,45] (.unit 60 [5,9,20,45,60] (.done))) (.disj [[2,3,9,18]])) (.disj [[2,3,8,24]]))) (.disj [[2,3,8,24],[4,9,10,45,60]]))) (.br 3 (.disj [[2,3,8,24],[3,4,18,36],[3,5,9,45]]) (.br 36 (.disj [[4,5,36,45],[8,18,24,36]]) (.disj [[4,9,10,45,60]]))))))))

def cert_90 : DpllCert := .br 60 (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.br 24 (.unit 40 [15,24,40] (.unit 8 [8,15,24,60] (.br 90 (.unit 18 [15,18,90] (.unit 36 [36,60,90] (.unit 72 [15,24,72,90] (.disj [[6,10,15],[30,45,90],[3,4,15,60]])))) (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.disj [[2,3,6],[5,6,30],[6,9,18]]))) (.disj [[10,15,30],[18,24,72],[3,4,15,60],[9,15,36,60]]))))) (.br 36 (.unit 90 [36,60,90] (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.unit 18 [6,15,18,36,60] (.disj [[2,3,6]])))) (.disj [[10,15,30],[3,4,15,60],[15,36,40,72]]))))) (.br 90 (.unit 18 [15,18,90] (.br 10 (.unit 6 [6,10,15] (.unit 9 [9,10,90] (.unit 30 [10,15,30] (.unit 45 [10,15,45,90] (.disj [[8,10,40]]))))) (.br 30 (.unit 45 [30,45,90] (.unit 9 [9,15,30,90] (.disj [[5,6,30],[40,72,90]]))) (.disj [[40,72,90],[3,4,15,60],[5,6,45,90]])))) (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.disj [[2,3,6],[5,6,30],[6,9,18]]))) (.br 30 (.unit 10 [10,15,30] (.disj [[18,30,45],[3,4,15,60],[8,15,30,40]])) (.br 9 (.disj [[8,9,72],[3,4,15,60],[5,9,15,45]]) (.disj [[3,4,15,60],[8,10,40]]))))))))) (.br 90 (.unit 36 [36,60,90] (.br 12 (.unit 10 [10,12,60] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.disj [[3,4,12],[8,12,24],[12,20,30],[40,72,90],[5,6,45,90]])))) (.br 6 (.br 72 (.unit 40 [40,72,90] (.unit 24 [24,60,72,90] (.unit 8 [6,8,60,72,90] (.disj [[2,3,6],[5,6,30],[6,9,18],[6,10,20,60]])))) (.br 30 (.unit 5 [5,6,30] (.unit 20 [20,30,60] (.unit 45 [30,45,90] (.disj [[2,3,6],[6,8,24],[6,9,18]])))) (.disj [[2,3,6],[6,8,24],[6,9,18],[5,6,45,90],[6,10,20,60]]))) (.br 30 (.unit 20 [20,30,60] (.unit 45 [30,45,90] (.br 24 (.unit 40 [24,40,60] (.unit 72 [24,60,72,90] (.disj [[9,10,90],[4,5,30,60]]))) (.disj [[9,10,90],[40,72,90],[4,5,30,60]])))) (.br 72 (.unit 40 [40,72,90] (.unit 24 [24,60,72,90] (.disj [[8,9,72],[20,45,60,90],[3,4,18,60,90]]))) (.disj [[9,10,90],[24,40,60],[20,45,60,90],[3,4,18,60,90]])))))) (.br 30 (.unit 20 [20,30,60] (.br 12 (.unit 10 [10,12,60] (.br 8 (.unit 24 [8,12,24] (.unit 40 [8,12,40,60] (.disj [[3,4,12],[5,6,30],[8,9,72],[12,18,36]]))) (.disj [[3,4,12],[5,6,30],[9,12,36],[18,30,45],[24,40,60]]))) (.br 5 (.unit 6 [5,6,30] (.unit 4 [4,5,30,60] (.disj [[18,30,45],[24,40,60],[3,5,10,30],[8,9,72]]))) (.br 24 (.unit 40 [24,40,60] (.br 18 (.unit 72 [18,24,72] (.unit 45 [18,30,45] (.disj [[6,8,24],[10,18,36,60]]))) (.disj [[6,8,24],[24,36,72],[2,3,9,30,45]]))) (.br 18 (.unit 45 [18,30,45] (.disj [[6,9,18],[10,18,36,60],[18,40,60,72]])) (.disj [[2,3,6],[8,9,72],[10,30,36,45,60]])))))) (.br 12 (.unit 10 [10,12,60] (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[3,4,12],[8,12,24],[20,36,45],[12,36,40,60,72]]))) (.br 8 (.unit 24 [8,12,24] (.unit 40 [8,12,40,60] (.disj [[3,4,12],[8,9,72],[2,5,6,12,20]]))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[24,40,60]]))) (.disj [[24,40,60],[2,3,6],[5,9,20,45,60]]))))) (.br 40 (.unit 24 [24,40,60] (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.disj [[8,9,72],[5,8,20,40],[2,3,8,40,60]]))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,20,60],[4,5,36,45]]) (.br 18 (.unit 72 [18,40,60,72] (.disj [[10,18,36,60],[4,5,20]])) (.br 20 (.disj [[4,5,20],[20,36,45]]) (.disj [[3,5,9,45]])))))) (.br 6 (.disj [[2,3,6],[6,8,24],[6,9,18],[6,10,20,60],[4,5,36,45]]) (.br 36 (.br 18 (.unit 10 [10,18,36,60] (.disj [[18,24,72],[20,36,45],[3,4,18,36]])) (.br 45 (.unit 20 [20,36,45] (.disj [[24,36,72],[4,5,36,45]])) (.disj [[24,36,72],[4,5,20]]))) (.br 9 (.disj [[8,9,72],[4,5,20],[2,3,9,18]]) (.disj [[4,5,20],[18,24,72]]))))))))) (.br 30 (.br 9 (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.unit 6 [6,9,30,45] (.br 36 (.unit 12 [9,12,36] (.unit 20 [20,36,45] (.br 5 (.unit 3 [3,5,9,45] (.unit 4 [4,5,36,45] (.unit 15 [5,9,15,45] (.disj [[8,9,72]])))) (.disj [[8,9,72],[10,15,30],[2,3,9,30,45]])))) (.br 24 (.unit 72 [9,24,30,45,72] (.br 5 (.unit 3 [3,5,9,45] (.unit 8 [5,8,24,30] (.unit 15 [5,9,15,45] (.unit 40 [5,9,24,40,45] (.done))))) (.disj [[8,12,24],[10,15,30],[2,3,9,30,45]]))) (.disj [[8,9,72],[10,15,30],[12,20,30],[3,5,9,45]])))))) (.br 18 (.unit 6 [6,9,18] (.unit 5 [5,9,18,30] (.disj [[8,9,72],[9,10,90],[9,12,36],[2,3,9,18],[4,9,18,20,30],[15,24,40]]))) (.br 24 (.br 72 (.unit 8 [8,9,72] (.unit 36 [24,36,72] (.unit 6 [6,9,24,72] (.unit 5 [5,9,24,30,72] (.disj [[9,10,90],[12,20,30],[15,24,40]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.unit 20 [8,20,24,30] (.disj [[8,10,40],[2,3,8,24]]))))) (.disj [[5,6,30],[9,10,90],[9,12,36],[15,24,40],[3,4,20,30]]))) (.br 20 (.unit 12 [12,20,30] (.unit 36 [9,20,30,36] (.disj [[4,5,20],[8,9,72],[9,10,90],[2,3,6]]))) (.br 10 (.unit 90 [9,10,90] (.unit 15 [10,15,30] (.disj [[5,6,30],[8,9,72],[9,12,36]]))) (.disj [[5,6,30],[8,9,72],[9,12,36],[9,15,30,90]])))))) (.br 10 (.unit 15 [10,15,30] (.br 24 (.unit 40 [10,24,30,40] (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.unit 20 [8,20,24,30] (.disj [[18,24,72],[30,45,90]]))))) (.br 90 (.unit 45 [30,45,90] (.unit 18 [10,18,30,90] (.unit 72 [10,24,30,72,90] (.disj [[5,6,30],[12,20,30]])))) (.disj [[5,6,30],[12,20,30],[18,24,72],[3,4,30,36,45]])))) (.br 90 (.unit 45 [30,45,90] (.unit 18 [10,18,30,90] (.br 72 (.unit 40 [40,72,90] (.unit 8 [8,10,72,90] (.disj [[5,6,30],[12,20,30]]))) (.disj [[5,6,30],[8,10,40],[12,20,30]])))) (.br 36 (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[8,10,40],[18,30,45]])) (.disj [[8,10,40],[12,18,36],[20,36,45],[3,5,10,30]])) (.disj [[5,6,30],[8,10,40],[12,20,30],[18,30,45]]))))) (.br 20 (.unit 12 [12,20,30] (.br 8 (.unit 24 [8,20,24,30] (.disj [[4,5,20],[18,30,45],[8,15,30,40],[8,20,30,36,72],[2,3,6]])) (.br 4 (.unit 5 [4,5,20] (.unit 3 [3,4,20,30] (.unit 6 [4,6,20,30] (.disj [[18,30,45],[15,24,40]])))) (.br 45 (.unit 18 [18,30,45] (.unit 36 [20,36,45] (.unit 90 [30,45,90] (.disj [[5,6,30]])))) (.disj [[5,6,30],[15,18,90],[24,36,72]]))))) (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.br 36 (.unit 12 [12,30,36,45] (.disj [[5,6,30],[24,36,72],[3,4,30,36,45]])) (.disj [[5,6,30],[3,4,12],[15,24,40]])))) (.br 24 (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.disj [[15,24,40],[18,24,72]])))) (.disj [[5,6,30],[15,24,40],[18,24,72],[3,4,12]])) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[15,18,90]])) (.disj [[3,4,12],[15,18,90],[5,8,30,36,72]]))))))) (.br 24 (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.br 8 (.unit 6 [6,8,24] (.unit 9 [8,9,72] (.unit 12 [8,12,24] (.disj [[8,10,40],[2,3,8,24],[15,24,72,90]])))) (.br 6 (.unit 9 [6,9,24,72] (.disj [[2,3,6],[4,6,12],[6,10,15],[40,72,90]])) (.br 90 (.unit 40 [40,72,90] (.unit 15 [15,24,72,90] (.disj [[9,10,90],[3,4,12]]))) (.br 4 (.disj [[3,4,12],[4,5,20],[15,24,40]]) (.disj [[15,24,40],[2,3,9,24,72]]))))))) (.br 12 (.unit 8 [8,12,24] (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[9,12,36],[15,24,40],[4,10,12,18,90]]))) (.br 5 (.br 20 (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.unit 40 [5,12,20,24,40] (.disj [[9,12,36],[12,20,45,90]])))) (.br 9 (.unit 36 [9,12,36] (.disj [[6,9,18],[9,10,90],[15,24,40]])) (.disj [[12,18,36],[15,24,40],[2,3,6]]))) (.disj [[9,12,36],[15,24,40],[2,3,6],[12,20,45,90]])))) (.br 6 (.unit 8 [6,8,24] (.br 10 (.unit 15 [6,10,15] (.unit 40 [6,10,24,40] (.disj [[2,3,6],[6,9,18],[4,5,20]]))) (.disj [[2,3,6],[6,9,18],[15,24,40],[4,5,20]]))) (.br 15 (.unit 40 [15,24,40] (.br 90 (.unit 18 [15,18,90] (.disj [[9,10,90],[4,5,20],[2,3,8,24]])) (.br 3 (.disj [[2,3,8,24],[4,5,20],[3,9,10,15,18]]) (.disj [[4,5,20],[8,18,24,36]])))) (.br 8 (.disj [[8,10,40],[2,3,8,24],[8,18,24,36],[4,5,20]]) (.br 5 (.br 45 (.disj [[4,5,20],[3,5,9,45],[10,24,40,45,90]]) (.disj [[4,5,20],[9,10,90]])) (.disj [[9,10,90],[20,36,45]]))))))) (.br 9 (.br 18 (.unit 6 [6,9,18] (.br 12 (.unit 36 [9,12,36] (.unit 4 [4,9,12,18] (.disj [[8,9,72],[9,10,90],[2,3,9,18],[5,9,15,45]]))) (.br 90 (.unit 10 [9,10,90] (.unit 15 [15,18,90] (.disj [[8,9,72],[2,3,9,18],[5,9,18,45,90]]))) (.br 3 (.unit 2 [2,3,9,18] (.disj [[8,9,72],[3,4,18,36],[3,5,9,45]])) (.br 8 (.unit 72 [8,9,72] (.disj [[8,10,40],[4,5,20]])) (.disj [[4,5,20],[15,36,40,72]])))))) (.br 5 (.br 45 (.unit 3 [3,5,9,45] (.unit 15 [5,9,15,45] (.disj [[4,5,20],[8,9,72],[9,10,90],[9,12,36]]))) (.disj [[4,5,20],[8,9,72],[9,10,90],[9,12,36],[2,3,6]])) (.disj [[8,9,72],[9,10,90],[9,12,36],[2,3,6],[4,9,15,20,45]]))) (.br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[12,18,36],[4,10,12,15],[40,72,90]]))) (.br 36 (.unit 18 [12,18,36] (.br 45 (.unit 20 [20,36,45] (.disj [[8,12,36,72],[3,5,12,36,45],[6,10,15]])) (.disj [[8,12,36,72],[2,3,6],[5,12,15,20]]))) (.br 90 (.disj [[15,18,90],[40,72,90],[12,20,45,90],[2,3,6]]) (.disj [[2,3,6],[8,10,40],[5,12,15,20]])))) (.br 90 (.br 10 (.br 15 (.unit 6 [6,10,15] (.unit 18 [15,18,90] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[2,3,10,15]])))) (.br 8 (.unit 40 [8,10,40] (.unit 72 [8,10,72,90] (.disj [[6,10,18,90],[4,5,20]]))) (.disj [[40,72,90],[6,10,18,90],[4,5,20]]))) (.disj [[15,18,90],[40,72,90],[2,3,6],[4,5,20]])) (.br 36 (.br 4 (.br 18 (.unit 3 [3,4,18,36] (.unit 6 [4,6,18,36] (.disj [[4,5,20],[4,10,15,18,36]]))) (.disj [[4,5,20],[2,3,6],[8,10,40]])) (.disj [[20,36,45],[2,3,6],[8,10,40]])) (.disj [[2,3,6],[4,5,20],[8,10,40]])))))))

def cert_120 : DpllCert := .br 30 (.br 120 (.unit 24 [24,30,120] (.unit 40 [30,40,120] (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.br 18 (.unit 45 [18,30,45] (.unit 72 [18,30,72,120] (.br 6 (.unit 5 [5,6,30] (.unit 9 [6,9,18] (.unit 4 [4,6,20,30] (.unit 8 [6,8,30,120] (.unit 36 [6,18,20,30,36] (.done)))))) (.disj [[4,5,20],[10,15,30],[9,20,30,36],[8,18,20,90,120]])))) (.br 6 (.unit 5 [5,6,30] (.unit 4 [4,6,20,30] (.unit 8 [6,8,30,120] (.disj [[2,3,6],[6,10,15],[20,36,45]])))) (.disj [[4,5,20],[10,15,30],[20,36,45],[30,72,90,120],[2,3,8,30,120]]))))) (.br 8 (.unit 6 [6,8,30,120] (.unit 12 [8,12,30,120] (.br 90 (.unit 45 [30,45,90] (.unit 72 [30,72,90,120] (.disj [[9,10,90],[15,18,90],[36,60,90],[3,5,8,120]]))) (.br 15 (.unit 10 [10,15,30] (.unit 5 [5,8,15,120] (.unit 60 [8,15,30,60,120] (.disj [[8,9,72],[18,30,45]])))) (.disj [[8,9,72],[18,30,45],[3,5,8,120],[8,10,60,120]]))))) (.br 18 (.unit 45 [18,30,45] (.unit 72 [18,30,72,120] (.br 10 (.unit 15 [10,15,30] (.unit 90 [10,18,30,90] (.disj [[5,6,30],[10,12,60],[2,3,9,18]]))) (.disj [[5,6,30],[12,18,36],[15,18,90],[2,3,9,18]])))) (.br 45 (.unit 90 [30,45,90] (.unit 72 [45,72,120] (.disj [[5,6,30],[10,15,30],[12,30,36,45],[2,3,9,30,45]]))) (.br 15 (.unit 10 [10,15,30] (.br 60 (.unit 12 [12,15,60] (.disj [[5,6,30],[36,60,90],[3,4,15,60]])) (.disj [[5,6,30],[9,15,30,90],[3,4,12]]))) (.br 12 (.disj [[3,4,12],[5,6,30],[9,12,36],[10,12,60]]) (.br 5 (.unit 6 [5,6,30] (.disj [[3,5,10,30],[4,5,30,60]])) (.disj [[30,72,90,120],[2,3,6]])))))))))) (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.br 9 (.unit 36 [9,20,30,36] (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.unit 6 [6,9,30,45] (.disj [[4,5,20],[8,9,72],[10,15,30],[2,3,9,30,45]])))) (.br 24 (.unit 8 [8,20,24,30] (.disj [[4,5,20],[6,9,18],[9,10,90],[15,24,40],[2,3,9,24,72]])) (.br 18 (.unit 6 [6,9,18] (.unit 5 [5,9,18,30] (.unit 4 [4,9,18,20,30] (.disj [[8,9,72],[9,10,90]])))) (.disj [[4,5,20],[8,9,72],[9,10,90],[2,3,6]]))))) (.br 8 (.unit 24 [8,20,24,30] (.br 90 (.unit 45 [30,45,90] (.disj [[4,5,20],[8,10,40],[15,18,90],[8,20,30,36,72],[2,3,6]])) (.disj [[4,5,20],[8,10,40],[18,30,45],[8,20,30,36,72],[2,3,6]]))) (.br 10 (.unit 15 [10,15,30] (.br 6 (.unit 5 [5,6,30] (.unit 4 [4,6,20,30] (.disj [[2,3,6],[18,30,45],[6,10,24,40]]))) (.br 45 (.unit 18 [18,30,45] (.unit 36 [20,36,45] (.unit 90 [30,45,90] (.disj [[4,5,20]])))) (.disj [[4,5,20],[10,18,30,90],[10,24,30,40]])))) (.br 4 (.unit 5 [4,5,20] (.unit 3 [3,4,20,30] (.unit 6 [4,6,20,30] (.disj [[18,30,45],[15,24,40]])))) (.br 45 (.unit 18 [18,30,45] (.unit 36 [20,36,45] (.unit 90 [30,45,90] (.disj [[5,6,30]])))) (.disj [[5,6,30],[15,18,90],[24,36,72]])))))))) (.br 10 (.unit 15 [10,15,30] (.br 90 (.unit 9 [9,10,90] (.unit 45 [30,45,90] (.unit 18 [10,18,30,90] (.br 24 (.unit 40 [10,24,30,40] (.unit 72 [10,24,30,72,90] (.disj [[5,6,30],[8,12,24],[36,60,90]]))) (.br 60 (.unit 12 [10,12,60] (.unit 36 [36,60,90] (.disj [[5,6,30],[8,10,40]]))) (.disj [[5,6,30],[8,10,40],[3,4,12]])))))) (.br 24 (.unit 40 [10,24,30,40] (.br 36 (.unit 72 [24,36,72] (.br 45 (.unit 18 [18,30,45] (.unit 12 [12,30,36,45] (.unit 8 [8,24,30,36,45] (.unit 60 [10,30,36,45,60] (.disj [[5,6,30]]))))) (.br 18 (.unit 12 [12,18,36] (.unit 8 [8,18,24,36] (.unit 60 [10,18,36,60] (.disj [[5,6,30]])))) (.br 12 (.unit 8 [8,12,24] (.unit 9 [9,12,36] (.unit 60 [10,12,60] (.done)))) (.disj [[5,6,30],[2,3,8,24]]))))) (.br 5 (.unit 6 [5,6,30] (.unit 3 [3,5,10,30] (.unit 8 [5,8,24,30] (.disj [[10,12,60],[18,24,72]])))) (.disj [[6,8,24],[10,12,60],[18,24,72],[2,3,9,30,45]])))) (.br 36 (.br 45 (.unit 18 [18,30,45] (.unit 12 [12,30,36,45] (.unit 60 [10,30,36,45,60] (.disj [[5,6,30],[8,10,40],[3,4,30,36,45]])))) (.br 12 (.unit 9 [9,12,36] (.unit 60 [10,12,60] (.unit 18 [12,18,36] (.disj [[3,4,12],[5,6,30]])))) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[6,9,18],[8,10,40]])) (.disj [[8,10,40],[3,5,10,30],[10,18,36,60]])))) (.br 5 (.unit 6 [5,6,30] (.unit 3 [3,5,10,30] (.disj [[8,10,40],[10,12,60],[18,30,45]]))) (.disj [[8,10,40],[10,12,60],[18,30,45],[2,3,6]])))))) (.br 9 (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.unit 6 [6,9,30,45] (.br 36 (.unit 12 [9,12,36] (.br 5 (.unit 3 [3,5,9,45] (.unit 4 [4,5,36,45] (.unit 15 [5,9,15,45] (.disj [[8,9,72]])))) (.disj [[8,9,72],[9,15,36,60],[2,3,9,30,45]]))) (.disj [[8,9,72],[3,5,9,45],[4,9,12,30,45],[15,24,40]]))))) (.br 18 (.unit 6 [6,9,18] (.unit 5 [5,9,18,30] (.disj [[8,9,72],[9,12,36],[15,18,90],[2,3,9,18],[24,40,60]]))) (.br 24 (.br 72 (.unit 8 [8,9,72] (.unit 36 [24,36,72] (.unit 6 [6,9,24,72] (.unit 5 [5,9,24,30,72] (.disj [[15,24,40],[24,60,72,90]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.disj [[15,24,40],[2,3,8,24]])))) (.br 60 (.unit 40 [24,40,60] (.disj [[5,6,30],[9,12,36],[9,15,30,90]])) (.disj [[5,6,30],[9,12,36],[15,24,40]])))) (.br 60 (.br 12 (.unit 36 [9,12,36] (.unit 15 [12,15,60] (.unit 90 [9,12,60,90] (.disj [[3,4,12],[5,6,30]])))) (.disj [[5,6,30],[8,9,72],[36,60,90],[3,4,15,60]])) (.disj [[5,6,30],[8,9,72],[9,12,36],[9,15,30,90]]))))) (.br 8 (.br 24 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.disj [[15,24,40],[18,24,72],[30,45,90],[2,3,8,24]])))) (.br 60 (.br 40 (.unit 6 [6,8,40,60] (.unit 12 [8,12,40,60] (.unit 15 [8,15,30,40] (.unit 5 [5,8,30,40,60] (.disj [[18,30,45],[36,60,90]]))))) (.br 36 (.unit 90 [36,60,90] (.disj [[5,6,30],[12,15,60],[18,30,45],[2,3,8,36,72]])) (.br 90 (.unit 45 [30,45,90] (.disj [[5,6,30],[12,15,60],[3,4,18,60,90]])) (.disj [[5,6,30],[12,15,60],[18,30,45]])))) (.br 36 (.disj [[5,6,30],[12,18,36],[30,45,90],[8,15,30,40],[2,3,8,36,72]]) (.disj [[5,6,30],[18,30,45],[8,15,30,40],[3,4,12]])))) (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.br 36 (.unit 12 [12,30,36,45] (.disj [[5,6,30],[24,36,72],[15,36,45,60]])) (.disj [[5,6,30],[3,4,12],[15,24,40]])))) (.br 60 (.br 12 (.unit 15 [12,15,60] (.disj [[3,4,12],[5,6,30],[12,18,36],[24,40,60]])) (.disj [[5,6,30],[24,40,60],[36,60,90],[3,4,15,60]])) (.disj [[5,6,30],[3,4,12],[15,18,90],[24,36,72]])))))))) (.br 60 (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.br 24 (.unit 40 [15,24,40] (.unit 8 [8,15,24,60] (.unit 120 [15,24,60,120] (.disj [[6,10,15],[15,18,90],[24,36,72],[3,4,15,60],[5,9,15,45]])))) (.br 36 (.unit 90 [36,60,90] (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.disj [[6,10,15],[40,60,120],[3,4,15,60],[8,15,36,60,72]])))) (.br 10 (.unit 6 [6,10,15] (.br 90 (.unit 9 [9,10,90] (.unit 18 [15,18,90] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[2,3,10,15]])))) (.disj [[8,10,40],[2,3,10,15],[45,72,120],[4,9,15,18,60]]))) (.br 6 (.unit 4 [4,6,15,60] (.disj [[2,3,6],[6,9,18],[40,60,120],[5,6,45,90]])) (.disj [[15,18,90],[40,60,120],[3,4,15,60],[8,9,72]]))))))) (.br 40 (.unit 24 [24,40,60] (.unit 120 [40,60,120] (.br 12 (.unit 10 [10,12,60] (.unit 8 [8,12,40,60] (.br 90 (.unit 36 [36,60,90] (.unit 72 [40,72,90] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.disj [[3,4,12]]))))) (.disj [[3,4,12],[9,12,36],[18,40,60,72],[2,5,6,12,20]])))) (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.disj [[8,9,72],[36,60,90],[5,8,20,40],[2,3,8,40,60]]))) (.br 90 (.unit 36 [36,60,90] (.unit 72 [40,72,90] (.disj [[9,10,90],[20,45,60,90],[2,3,6]]))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,20,60],[4,5,36,45]]) (.br 18 (.unit 72 [18,40,60,72] (.disj [[10,18,36,60],[4,5,20]])) (.br 20 (.disj [[4,5,20],[20,36,45]]) (.disj [[3,5,9,45]]))))))))) (.br 90 (.unit 36 [36,60,90] (.br 12 (.unit 10 [10,12,60] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.disj [[3,4,12],[8,12,24],[12,20,45,90],[5,6,72,90,120]])))) (.br 6 (.br 72 (.unit 24 [24,60,72,90] (.unit 8 [6,8,60,72,90] (.disj [[2,3,6],[6,9,18],[45,72,120],[6,10,20,60]]))) (.disj [[2,3,6],[6,8,24],[6,9,18],[5,6,45,90],[6,10,20,60]])) (.br 72 (.unit 24 [24,60,72,90] (.disj [[8,9,72],[45,72,120],[4,5,20],[2,3,10,18,90]])) (.br 45 (.unit 20 [20,45,60,90] (.disj [[9,10,90],[24,45,90,120],[4,5,45,60,90]])) (.disj [[9,10,90],[4,5,20],[8,18,24,60,90]])))))) (.br 12 (.unit 10 [10,12,60] (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 72 (.unit 24 [24,36,72] (.unit 8 [8,12,36,72] (.disj [[3,4,12],[20,36,45]]))) (.disj [[3,4,12],[8,12,24],[20,36,45]])))) (.br 24 (.unit 8 [8,12,24] (.disj [[3,4,12],[18,24,72],[20,24,120],[2,5,6,9,45]])) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[4,9,12,18]]))) (.br 9 (.disj [[6,9,18],[8,9,72],[3,5,9,45]]) (.disj [[2,3,6],[45,72,120]])))))) (.br 24 (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.br 120 (.unit 20 [20,24,120] (.unit 45 [45,72,120] (.disj [[6,8,24],[4,5,24,120]]))) (.disj [[6,8,24],[4,5,20],[2,3,9,24,72]])))) (.br 6 (.unit 8 [6,8,24] (.disj [[2,3,6],[6,9,18],[20,24,120],[6,10,36,45,60]])) (.br 20 (.unit 120 [20,24,120] (.disj [[4,5,20],[20,36,45],[2,3,8,24]])) (.disj [[2,3,8,24],[4,5,24,120],[10,18,36,60]])))) (.br 6 (.br 36 (.br 10 (.unit 20 [6,10,20,60] (.unit 18 [10,18,36,60] (.unit 45 [6,10,36,45,60] (.disj [[2,3,6],[6,8,36,72]])))) (.disj [[2,3,6],[6,9,18],[20,36,45],[6,8,36,72]])) (.disj [[2,3,6],[6,9,18],[6,10,20,60],[45,72,120]])) (.br 36 (.br 20 (.unit 45 [20,36,45] (.disj [[4,5,20],[10,18,36,60],[20,36,72,120]])) (.disj [[10,18,36,60],[8,9,72],[4,5,36,45]])) (.br 120 (.disj [[45,72,120],[8,10,60,120],[4,5,20]]) (.disj [[4,5,20],[8,9,72]]))))))))) (.br 24 (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.br 90 (.unit 40 [40,72,90] (.unit 15 [15,24,72,90] (.br 8 (.unit 6 [6,8,24] (.unit 9 [8,9,72] (.unit 12 [8,12,24] (.unit 10 [8,10,72,90] (.disj [[20,24,120]]))))) (.br 120 (.unit 20 [20,24,120] (.unit 45 [45,72,120] (.disj [[9,10,90],[4,5,24,120]]))) (.disj [[9,10,90],[2,3,6],[4,5,20]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 9 [8,9,72] (.unit 12 [8,12,24] (.disj [[8,10,40],[20,24,120],[2,3,8,24]])))) (.br 120 (.unit 20 [20,24,120] (.unit 45 [45,72,120] (.disj [[15,24,40],[4,5,24,120],[6,9,24,72]]))) (.br 6 (.unit 9 [6,9,24,72] (.disj [[2,3,6],[4,6,12],[6,10,15]])) (.br 4 (.disj [[3,4,12],[4,5,20],[15,24,40]]) (.disj [[15,24,40],[2,3,9,24,72]])))))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.br 120 (.unit 20 [20,24,120] (.disj [[8,10,40],[2,3,8,24],[4,5,24,120],[8,18,24,36],[24,45,90,120]])) (.br 3 (.unit 2 [2,3,8,24] (.br 18 (.unit 36 [8,18,24,36] (.unit 9 [3,8,9,18,24] (.disj [[8,10,40],[15,18,90]]))) (.br 45 (.disj [[8,10,40],[20,36,45],[3,5,9,45]]) (.disj [[8,10,40],[4,5,20]])))) (.br 40 (.unit 10 [8,10,40] (.unit 15 [15,24,40] (.disj [[5,8,20,40],[8,18,24,36]]))) (.disj [[8,18,24,36],[4,5,20],[9,10,90]])))))) (.br 120 (.unit 20 [20,24,120] (.br 40 (.unit 15 [15,24,40] (.br 45 (.unit 18 [18,40,45,120] (.unit 90 [24,45,90,120] (.disj [[4,5,24,120],[6,10,24,40],[12,36,40,45,120]]))) (.br 10 (.unit 6 [6,10,24,40] (.disj [[9,10,90],[4,5,24,120],[2,3,10,24,40]])) (.disj [[4,5,24,120],[2,3,6],[9,12,36]])))) (.br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.unit 5 [4,5,24,120] (.disj [[9,12,36],[4,10,12,15]])))) (.disj [[9,12,36],[24,45,90,120],[3,5,12,24,120],[6,10,15]])) (.br 90 (.unit 45 [24,45,90,120] (.disj [[9,10,90],[15,18,90],[4,5,24,120]])) (.disj [[4,5,24,120],[2,3,6],[10,24,36,45,120]]))))) (.br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[9,12,36],[15,24,40],[4,10,12,18,90]]))) (.br 5 (.br 20 (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.unit 40 [5,12,20,24,40] (.disj [[9,12,36],[12,20,45,90]])))) (.br 9 (.unit 36 [9,12,36] (.disj [[6,9,18],[9,10,90],[15,24,40]])) (.disj [[12,18,36],[15,24,40],[2,3,6]]))) (.disj [[9,12,36],[15,24,40],[2,3,6],[12,20,45,90]]))) (.br 15 (.unit 40 [15,24,40] (.br 10 (.unit 6 [6,10,15] (.disj [[9,10,90],[2,3,10,15],[4,5,20]])) (.disj [[15,18,90],[2,3,6],[4,5,20]]))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,24,40],[4,5,20]]) (.br 5 (.br 45 (.disj [[4,5,20],[3,5,9,45],[10,24,40,45,90]]) (.disj [[4,5,20],[9,10,90]])) (.disj [[9,10,90],[20,36,45]])))))))) (.br 90 (.br 10 (.unit 9 [9,10,90] (.br 15 (.unit 6 [6,10,15] (.unit 18 [15,18,90] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[2,3,10,15],[4,10,12,15],[10,15,72,90,120]])))) (.br 18 (.unit 6 [6,10,18,90] (.disj [[8,10,40],[12,18,36],[2,3,10,18,90],[4,5,20],[45,72,120]])) (.br 72 (.unit 40 [40,72,90] (.unit 8 [8,10,72,90] (.disj [[45,72,120],[2,3,6],[4,5,20]]))) (.br 45 (.disj [[8,10,40],[20,36,45],[5,6,45,90],[3,4,12]]) (.disj [[8,10,40],[2,3,6],[4,5,20]])))))) (.br 5 (.br 20 (.unit 4 [4,5,20] (.br 12 (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.unit 45 [12,20,45,90] (.unit 18 [5,12,18,20,90] (.disj [[9,12,36],[40,72,90]]))))) (.br 8 (.unit 40 [5,8,20,40] (.unit 72 [5,8,20,72,90] (.disj [[15,18,90],[20,36,45],[3,5,8,120]]))) (.disj [[15,18,90],[20,36,45],[40,72,90],[2,3,6]])))) (.br 45 (.unit 6 [5,6,45,90] (.disj [[15,18,90],[40,72,90],[3,5,9,45],[4,5,36,45],[8,12,45,90,120]])) (.br 120 (.br 72 (.unit 40 [40,72,90] (.unit 6 [5,6,72,90,120] (.disj [[8,9,72],[15,18,90],[4,5,36,72,120]]))) (.disj [[15,18,90],[3,5,8,120],[5,6,40,120],[9,12,36]])) (.disj [[15,18,90],[40,72,90],[2,3,6],[9,12,36]])))) (.br 12 (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 72 (.unit 40 [40,72,90] (.unit 8 [8,12,36,72] (.disj [[3,4,12],[20,36,45]]))) (.br 45 (.unit 20 [20,36,45] (.disj [[3,4,12],[8,12,45,90,120]])) (.disj [[3,4,12],[12,20,40,120]]))))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[15,18,90],[40,72,90],[12,20,45,90]]))) (.disj [[15,18,90],[40,72,90],[12,20,45,90],[2,3,6]]))) (.br 72 (.unit 40 [40,72,90] (.disj [[8,9,72],[15,18,90],[45,72,120],[2,3,6]])) (.br 18 (.unit 15 [15,18,90] (.br 6 (.unit 9 [6,9,18] (.disj [[2,3,6],[4,6,18,36]])) (.disj [[20,36,45],[2,3,9,18]]))) (.disj [[2,3,6],[20,36,45],[9,15,40,90,120]])))))) (.br 36 (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 5 (.br 20 (.unit 4 [4,5,20] (.unit 45 [20,36,45] (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.disj [[5,8,20,40]]))))) (.disj [[3,4,12],[8,12,36,72],[5,12,15,36,45],[5,6,40,120]])) (.disj [[3,4,12],[20,36,45],[8,12,36,72],[6,10,15]])))) (.br 72 (.br 120 (.unit 45 [45,72,120] (.unit 20 [20,36,72,120] (.disj [[8,9,72],[15,36,40,72],[4,5,36,72,120],[2,3,6]]))) (.br 6 (.unit 8 [6,8,36,72] (.disj [[2,3,6],[6,9,18],[6,10,15],[20,36,45]])) (.disj [[8,9,72],[20,36,45],[15,36,40,72],[3,4,18,36]]))) (.br 5 (.br 20 (.unit 4 [4,5,20] (.unit 45 [20,36,45] (.disj [[5,8,20,40],[3,5,18,20,36],[6,10,15]]))) (.br 45 (.unit 4 [4,5,36,45] (.disj [[3,5,9,45],[5,8,36,40,45],[6,10,15]])) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,15]]) (.disj [[8,10,40],[3,4,18,36]])))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,15],[20,36,45]]) (.disj [[20,36,45],[8,10,40],[3,4,18,36]]))))) (.br 6 (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,15],[45,72,120],[5,8,20,40]]) (.br 5 (.br 20 (.unit 4 [4,5,20] (.br 8 (.unit 40 [5,8,20,40] (.disj [[8,9,72],[3,5,8,120],[5,12,15,20]])) (.br 12 (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.disj [[12,20,40,120]]))) (.disj [[45,72,120],[2,3,9,18]])))) (.br 9 (.disj [[8,9,72],[3,5,9,45],[4,9,12,18],[10,15,40,120]]) (.disj [[3,4,12],[8,10,40],[45,72,120]]))) (.br 9 (.br 72 (.unit 8 [8,9,72] (.br 4 (.disj [[3,4,12],[45,72,120],[4,9,10,40,72]]) (.disj [[45,72,120],[2,3,9,18]]))) (.br 3 (.disj [[3,4,12],[2,3,9,18],[8,10,40]]) (.disj [[8,10,40],[4,9,12,18]]))) (.disj [[3,4,12],[8,10,40],[45,72,120]]))))))))

def cert_180 : DpllCert := .br 36 (.br 180 (.unit 30 [30,36,180] (.unit 45 [36,45,180] (.br 24 (.unit 72 [24,36,72] (.unit 120 [24,36,120,180] (.br 60 (.unit 40 [24,40,60] (.unit 90 [36,60,90] (.unit 20 [20,36,60,180] (.br 15 (.unit 12 [12,15,60] (.unit 8 [8,15,24,60] (.unit 9 [9,15,36,60] (.unit 10 [10,15,36,180] (.disj [[3,4,15,60]]))))) (.disj [[6,8,24],[9,12,36],[10,18,36,60],[4,5,36,60,180]]))))) (.br 12 (.unit 8 [8,12,24] (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 20 [12,20,36,180] (.disj [[3,4,12],[15,24,40],[5,6,36,180]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 18 [8,18,24,36] (.unit 5 [5,8,24,36,180] (.unit 20 [8,20,24,36,180] (.disj [[8,10,40],[2,3,8,24]]))))) (.br 10 (.unit 15 [10,15,36,180] (.unit 40 [10,24,36,40,180] (.disj [[9,10,90],[18,20,180],[5,6,36,180]]))) (.br 20 (.unit 18 [18,20,180] (.disj [[4,5,20],[15,24,40],[6,9,20,180]])) (.disj [[15,24,40],[5,6,36,180],[3,4,18,36]])))))))) (.br 90 (.unit 60 [36,60,90] (.br 15 (.unit 18 [15,18,90] (.unit 10 [10,15,36,180] (.unit 12 [12,15,90,180] (.unit 20 [15,20,90,180] (.unit 9 [9,15,36,90,180] (.disj [[40,72,90],[5,6,36,180],[3,4,15,90,180]])))))) (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 10 [10,12,90,180] (.unit 20 [12,20,36,180] (.disj [[3,4,12],[40,72,90],[5,6,36,180]]))))) (.br 6 (.unit 5 [5,6,36,180] (.disj [[2,3,6],[6,9,18],[40,72,90],[4,6,20,36,180],[6,8,36,120,180]])) (.br 120 (.unit 72 [72,120,180] (.unit 40 [40,90,120,180] (.disj [[9,10,90],[18,20,180],[3,5,8,120]]))) (.br 10 (.unit 9 [9,10,90] (.unit 18 [10,18,36,90,180] (.disj [[8,10,40],[3,5,10,36,180]]))) (.br 20 (.unit 18 [18,20,180] (.disj [[4,5,20],[40,72,90]])) (.disj [[40,72,90],[3,4,18,36]])))))))) (.br 20 (.unit 18 [18,20,180] (.unit 12 [12,20,36,180] (.unit 60 [20,36,60,180] (.br 120 (.unit 72 [72,120,180] (.br 6 (.unit 5 [5,6,36,180] (.unit 9 [6,9,20,180] (.unit 4 [4,6,20,36,180] (.unit 8 [6,8,36,120,180] (.done))))) (.disj [[4,5,20],[8,9,120,180],[10,15,36,180]]))) (.disj [[4,5,20],[6,9,20,180],[10,15,36,180],[2,3,8,36,72]]))))) (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[3,4,12],[10,12,60],[72,120,180],[5,6,36,180],[8,15,36,40,180]]))) (.br 15 (.unit 10 [10,15,36,180] (.disj [[72,120,180],[5,6,36,180],[9,15,36,60],[8,15,36,40,180],[3,4,18,36]])) (.br 6 (.unit 5 [5,6,36,180] (.disj [[2,3,6],[6,9,18],[72,120,180],[8,10,40]])) (.br 120 (.unit 72 [72,120,180] (.disj [[40,60,120],[8,9,120,180],[3,4,18,36]])) (.br 18 (.disj [[3,4,18,36],[10,18,36,60],[5,9,18,36,180]]) (.disj [[8,9,72],[3,5,10,36,180]]))))))))))) (.br 60 (.unit 90 [36,60,90] (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.br 40 (.unit 24 [15,24,40] (.unit 120 [40,60,120] (.unit 72 [15,36,40,72] (.disj [[6,10,15],[3,4,15,60],[8,15,30,40]])))) (.br 8 (.unit 24 [8,15,24,60] (.unit 72 [8,15,36,60,72] (.disj [[6,10,15],[3,4,15,60],[5,8,15,120]]))) (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.unit 18 [6,15,18,36,60] (.disj [[2,3,6]])))) (.disj [[10,15,30],[24,36,72],[3,4,15,60]])))))))) (.br 30 (.unit 20 [20,30,60] (.br 8 (.br 40 (.unit 10 [8,10,40] (.unit 24 [24,40,60] (.unit 120 [30,40,120] (.unit 6 [6,8,40,60] (.unit 12 [8,12,40,60] (.unit 5 [5,8,30,40,60] (.unit 18 [8,18,36,40,60] (.disj [[8,9,72]])))))))) (.br 12 (.unit 24 [8,12,24] (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.unit 120 [8,12,30,120] (.unit 72 [8,12,36,72] (.unit 45 [12,30,36,45] (.done)))))))) (.br 24 (.unit 6 [6,8,24] (.unit 120 [24,30,120] (.unit 72 [24,36,72] (.unit 5 [5,8,24,30] (.unit 18 [8,18,24,36] (.unit 45 [8,24,30,36,45] (.done))))))) (.br 6 (.unit 5 [5,6,30] (.unit 120 [6,8,30,120] (.unit 72 [6,8,36,72] (.disj [[2,3,6],[6,9,18]])))) (.disj [[8,9,72],[18,30,45],[4,5,30,60],[8,10,60,120]]))))) (.br 45 (.unit 18 [18,30,45] (.unit 12 [12,30,36,45] (.unit 10 [10,30,36,45,60] (.br 120 (.unit 24 [24,30,120] (.unit 40 [30,40,120] (.unit 72 [45,72,120] (.disj [[5,6,30]])))) (.disj [[5,6,30],[24,36,72],[3,4,30,36,45]]))))) (.br 40 (.unit 24 [24,40,60] (.unit 120 [30,40,120] (.br 12 (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.unit 72 [12,36,40,60,72] (.done))))) (.br 18 (.unit 10 [10,18,36,60] (.unit 72 [18,40,60,72] (.disj [[5,6,30]]))) (.disj [[5,6,30],[10,30,36,40,72]]))))) (.br 12 (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.disj [[3,4,12],[5,6,30]])))) (.br 18 (.unit 10 [10,18,36,60] (.disj [[5,6,30],[18,24,72],[3,4,18,36]])) (.br 5 (.unit 6 [5,6,30] (.unit 4 [4,5,30,60] (.disj [[24,30,120]]))) (.disj [[24,30,120],[2,3,6]])))))))) (.br 40 (.unit 24 [24,40,60] (.unit 120 [40,60,120] (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.unit 12 [8,12,40,60] (.unit 18 [8,18,36,40,60] (.disj [[8,9,72],[20,36,45]]))))) (.br 12 (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.unit 72 [12,36,40,60,72] (.disj [[3,4,12]]))))) (.br 18 (.unit 10 [10,18,36,60] (.unit 72 [18,40,60,72] (.disj [[6,9,18],[20,36,45]]))) (.disj [[20,36,45],[2,3,6],[4,9,10,40,72]])))))) (.br 12 (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.br 72 (.unit 24 [24,36,72] (.unit 8 [8,12,36,72] (.disj [[3,4,12],[20,36,45]]))) (.disj [[3,4,12],[8,12,24],[20,36,45]]))))) (.br 72 (.unit 24 [24,36,72] (.disj [[8,9,72],[20,36,45],[10,18,36,60],[2,3,6],[4,5,36,72,120]])) (.br 6 (.br 10 (.unit 20 [6,10,20,60] (.unit 18 [10,18,36,60] (.unit 45 [6,10,36,45,60] (.disj [[2,3,6],[6,8,24]])))) (.disj [[2,3,6],[6,8,24],[6,9,18],[20,36,45]])) (.br 20 (.unit 45 [20,36,45] (.disj [[4,5,20],[20,24,120],[10,18,36,60]])) (.disj [[10,18,36,60],[4,5,36,45],[2,3,8,24]]))))))))) (.br 30 (.br 120 (.unit 24 [24,30,120] (.unit 40 [30,40,120] (.br 45 (.unit 18 [18,30,45] (.unit 20 [20,36,45] (.unit 90 [30,45,90] (.unit 72 [45,72,120] (.unit 12 [12,30,36,45] (.disj [[5,6,30],[10,15,30],[3,4,30,36,45]])))))) (.br 72 (.unit 18 [18,30,72,120] (.unit 20 [20,36,72,120] (.unit 90 [30,72,90,120] (.unit 12 [12,30,36,72,120] (.disj [[5,6,30],[8,9,72],[10,15,30]]))))) (.br 18 (.unit 12 [12,18,36] (.unit 8 [8,18,30,36,120] (.disj [[5,6,30],[10,15,30],[3,4,18,36],[9,20,30,36]]))) (.br 12 (.unit 9 [9,12,36] (.unit 20 [12,20,30] (.unit 8 [8,12,30,120] (.disj [[3,4,12],[5,6,30]])))) (.disj [[5,6,30],[10,15,30],[9,20,30,36],[2,3,8,30,120]]))))))) (.br 45 (.unit 18 [18,30,45] (.unit 20 [20,36,45] (.unit 90 [30,45,90] (.unit 12 [12,30,36,45] (.br 6 (.unit 5 [5,6,30] (.unit 9 [6,9,30,45] (.unit 4 [4,6,30,36,45] (.disj [[2,3,6],[6,8,24]])))) (.disj [[10,15,30],[24,36,72],[4,5,36,45],[2,3,9,30,45]])))))) (.br 72 (.unit 24 [24,36,72] (.br 8 (.unit 9 [8,9,72] (.unit 6 [6,8,36,72] (.unit 12 [8,12,36,72] (.unit 5 [5,8,30,36,72] (.unit 20 [8,20,30,36,72] (.disj [[8,10,40],[2,3,8,36,72]])))))) (.br 18 (.unit 12 [12,18,36] (.disj [[5,6,30],[10,15,30],[40,72,90],[3,4,18,36],[9,20,30,36]])) (.disj [[5,6,30],[9,12,36],[10,15,30],[40,72,90],[3,4,20,30]])))) (.br 18 (.unit 12 [12,18,36] (.br 6 (.unit 5 [5,6,30] (.unit 9 [6,9,18] (.unit 4 [4,6,18,36] (.unit 20 [6,18,20,30,36] (.disj [[2,3,6],[6,8,24]]))))) (.br 10 (.unit 15 [10,15,30] (.unit 90 [10,18,30,90] (.disj [[8,10,40],[3,4,18,36],[5,9,18,30]]))) (.disj [[15,18,90],[3,4,18,36],[5,9,18,30],[8,18,24,36]])))) (.br 20 (.unit 12 [12,20,30] (.unit 9 [9,20,30,36] (.disj [[4,5,20],[10,15,30],[8,20,24,30],[2,3,6]]))) (.br 10 (.unit 15 [10,15,30] (.disj [[5,6,30],[8,10,40],[9,10,90],[3,4,12]])) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[6,8,24]])) (.br 12 (.unit 9 [9,12,36] (.disj [[3,4,12],[8,12,24]])) (.br 15 (.disj [[15,24,40],[9,15,30,90]]) (.disj [[5,8,24,30]])))))))))) (.br 72 (.unit 24 [24,36,72] (.br 8 (.unit 9 [8,9,72] (.unit 6 [6,8,36,72] (.unit 12 [8,12,36,72] (.disj [[8,10,40],[20,36,45],[2,3,8,36,72],[15,18,90],[4,5,36,72,120]])))) (.br 120 (.unit 45 [45,72,120] (.unit 20 [20,36,72,120] (.br 6 (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,15],[40,72,90]]) (.disj [[9,12,36],[40,72,90],[4,5,36,72,120],[2,3,10,15]])))) (.br 18 (.unit 12 [12,18,36] (.br 6 (.unit 9 [6,9,18] (.unit 4 [4,6,18,36] (.disj [[2,3,6],[6,10,15],[20,36,45]]))) (.br 15 (.unit 90 [15,18,90] (.unit 40 [15,36,40,72] (.disj [[20,36,45],[3,4,18,36]]))) (.disj [[20,36,45],[40,72,90],[3,4,18,36]])))) (.br 45 (.unit 20 [20,36,45] (.disj [[9,12,36],[40,72,90],[4,5,36,45],[2,3,6]])) (.disj [[9,12,36],[40,72,90],[2,3,6],[4,5,20]])))))) (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 45 (.unit 20 [20,36,45] (.br 5 (.unit 4 [4,5,36,45] (.unit 3 [3,5,12,36,45] (.unit 15 [5,12,15,36,45] (.disj [[8,12,24],[5,6,45,90]])))) (.disj [[3,4,12],[8,12,24],[12,36,40,45,120],[6,10,15]]))) (.br 24 (.unit 8 [8,12,24] (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[15,24,40]]))) (.disj [[15,24,40],[20,24,120],[2,3,6]]))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[4,10,12,15]]))) (.disj [[2,3,6],[8,10,40],[5,12,15,20]])))))) (.br 45 (.unit 20 [20,36,45] (.br 5 (.unit 4 [4,5,36,45] (.br 90 (.unit 6 [5,6,45,90] (.disj [[9,10,90],[15,18,90],[24,45,90,120],[5,8,36,40,45]])) (.br 8 (.unit 40 [5,8,36,40,45] (.disj [[6,8,24],[3,5,8,120],[5,9,15,45]])) (.disj [[3,5,9,45],[6,10,15],[18,40,45,120]])))) (.br 10 (.disj [[6,10,15],[8,10,40],[9,10,90],[10,24,36,45,120],[3,4,18,36]]) (.br 18 (.disj [[6,9,18],[15,18,90],[3,4,18,36],[8,18,24,36]]) (.br 24 (.disj [[6,8,24],[15,24,40],[24,45,90,120]]) (.disj [[2,3,6],[8,15,36,45,120]])))))) (.br 18 (.br 6 (.unit 9 [6,9,18] (.unit 4 [4,6,18,36] (.disj [[2,3,6],[6,8,24],[6,10,15],[5,6,40,120]]))) (.br 15 (.unit 90 [15,18,90] (.br 3 (.unit 4 [3,4,18,36] (.disj [[15,24,40],[2,3,9,18],[3,5,18,20,36]])) (.disj [[15,24,40],[4,10,15,18,36],[5,15,18,20,36]]))) (.br 3 (.unit 4 [3,4,18,36] (.disj [[2,3,9,18],[8,18,24,36],[3,5,18,20,36]])) (.disj [[8,18,24,36],[4,5,20],[9,10,90]])))) (.br 40 (.br 10 (.unit 8 [8,10,40] (.disj [[6,10,15],[9,10,90],[4,5,20],[2,3,10,24,40]])) (.br 120 (.br 20 (.unit 24 [20,24,120] (.unit 9 [9,20,36,40,120] (.disj [[4,5,20],[8,15,20,120]]))) (.br 5 (.unit 6 [5,6,40,120] (.disj [[15,24,40],[3,5,8,120]])) (.disj [[15,24,40],[2,3,6]]))) (.disj [[15,24,40],[2,3,6],[4,5,20]]))) (.br 6 (.disj [[2,3,6],[6,8,24],[6,10,15],[4,5,20]]) (.disj [[4,5,20],[9,10,90],[2,3,8,24]])))))))))) (.br 90 (.br 30 (.unit 45 [30,45,90] (.br 24 (.unit 120 [24,30,120] (.br 10 (.unit 9 [9,10,90] (.unit 15 [10,15,30] (.unit 18 [10,18,30,90] (.unit 40 [10,24,30,40] (.unit 72 [10,24,30,72,90] (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.unit 8 [8,20,24,30] (.unit 180 [20,30,90,180] (.done))))) (.disj [[5,6,30],[8,12,24],[60,90,180]]))))))) (.br 60 (.unit 20 [20,30,60] (.unit 40 [24,40,60] (.unit 180 [60,90,180] (.unit 72 [24,60,72,90] (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.unit 15 [8,15,24,60] (.done))))) (.disj [[5,6,30],[12,15,60],[3,4,18,60,90]])))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,30] (.unit 20 [8,20,24,30] (.disj [[8,9,72],[15,18,90],[2,3,8,24]]))))) (.br 20 (.unit 12 [12,20,30] (.unit 180 [20,30,90,180] (.disj [[4,5,20],[15,18,90],[40,72,90],[2,3,6]]))) (.br 15 (.unit 18 [15,18,90] (.unit 40 [15,24,40] (.unit 9 [9,15,30,90] (.unit 72 [15,24,72,90] (.disj [[5,6,30]]))))) (.disj [[5,6,30],[18,24,72],[24,40,90,180],[3,4,12]]))))))) (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.unit 180 [20,30,90,180] (.br 10 (.unit 9 [9,10,90] (.unit 15 [10,15,30] (.unit 18 [10,18,30,90] (.disj [[4,5,20],[8,10,40],[30,72,90,120]])))) (.disj [[4,5,20],[15,18,90],[30,40,120],[2,3,6],[8,9,72]]))))) (.br 10 (.unit 9 [9,10,90] (.unit 15 [10,15,30] (.unit 18 [10,18,30,90] (.br 120 (.unit 40 [30,40,120] (.unit 72 [30,72,90,120] (.disj [[5,6,30],[10,12,60],[8,10,90,120,180]]))) (.br 12 (.unit 60 [10,12,60] (.unit 180 [10,12,90,180] (.disj [[3,4,12],[5,6,30]]))) (.disj [[5,6,30],[8,10,40],[60,90,180]])))))) (.br 120 (.unit 40 [30,40,120] (.unit 72 [30,72,90,120] (.br 8 (.unit 6 [6,8,30,120] (.unit 12 [8,12,30,120] (.disj [[15,18,90],[60,90,180],[3,5,8,120]]))) (.disj [[5,6,30],[15,18,90],[60,90,180],[3,4,12]])))) (.br 60 (.unit 180 [60,90,180] (.br 12 (.unit 15 [12,15,60] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.disj [[3,4,12],[5,6,30]])))) (.br 18 (.unit 15 [15,18,90] (.disj [[5,6,30],[40,72,90],[3,4,18,60,90]])) (.disj [[5,6,30],[40,72,90],[9,15,30,90]])))) (.br 15 (.unit 18 [15,18,90] (.unit 9 [9,15,30,90] (.disj [[5,6,30],[40,72,90],[12,15,90,180]]))) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[6,9,18]])) (.disj [[40,72,90],[3,4,12],[5,9,18,30]]))))))))) (.br 60 (.unit 180 [60,90,180] (.br 24 (.unit 40 [24,40,60] (.unit 72 [24,60,72,90] (.br 15 (.unit 12 [12,15,60] (.unit 18 [15,18,90] (.unit 20 [15,20,60] (.unit 8 [8,15,24,60] (.unit 120 [15,24,60,120] (.disj [[6,10,15],[3,4,15,60]])))))) (.br 12 (.unit 8 [8,12,24] (.unit 10 [10,12,60] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.disj [[3,4,12],[20,24,120]]))))) (.br 45 (.unit 20 [20,45,60,90] (.unit 120 [24,45,90,120] (.disj [[6,8,24],[9,10,90],[4,5,45,60,90]]))) (.disj [[6,8,24],[9,10,90],[20,24,120],[3,4,18,60,90]])))))) (.br 12 (.unit 10 [10,12,60] (.unit 15 [12,15,60] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.disj [[3,4,12],[40,60,120],[12,20,45,90],[8,12,60,72,90]]))))) (.br 6 (.br 10 (.unit 15 [6,10,15] (.unit 9 [9,10,90] (.unit 18 [6,10,18,90] (.unit 20 [6,10,20,60] (.disj [[2,3,6],[8,10,40],[5,6,45,90]]))))) (.disj [[2,3,6],[6,9,18],[15,20,60],[40,60,120],[5,6,45,90],[6,8,60,72,90]])) (.br 40 (.unit 120 [40,60,120] (.unit 72 [40,72,90] (.br 15 (.unit 18 [15,18,90] (.unit 20 [15,20,60] (.disj [[8,10,40],[3,4,15,60]]))) (.disj [[8,10,40],[20,45,60,90],[3,4,18,60,90]])))) (.br 15 (.unit 18 [15,18,90] (.unit 20 [15,20,60] (.disj [[9,10,90],[3,4,15,60],[45,72,120]]))) (.br 20 (.unit 45 [20,45,60,90] (.disj [[4,5,20],[9,10,90],[20,60,72,90,120]])) (.disj [[9,10,90],[45,72,120],[3,4,18,60,90]])))))))) (.br 24 (.br 180 (.unit 40 [24,40,90,180] (.br 15 (.unit 18 [15,18,90] (.unit 12 [12,15,90,180] (.unit 20 [15,20,90,180] (.unit 72 [15,24,72,90] (.unit 8 [8,15,24,90,180] (.unit 120 [15,24,90,120,180] (.disj [[6,10,15],[3,4,15,90,180]]))))))) (.br 120 (.unit 20 [20,24,120] (.unit 72 [72,120,180] (.unit 18 [18,24,120,180] (.unit 45 [24,45,90,120] (.disj [[6,8,24],[9,10,90],[4,5,24,120]]))))) (.br 6 (.unit 8 [6,8,24] (.disj [[2,3,6],[4,6,12],[6,9,18],[5,6,45,90],[6,10,20,90,180]])) (.br 12 (.unit 8 [8,12,24] (.unit 10 [10,12,90,180] (.disj [[3,4,12],[18,20,180],[5,9,12,180]]))) (.disj [[9,10,90],[18,20,180],[24,45,72,180],[2,3,8,24]])))))) (.br 72 (.unit 18 [18,24,72] (.unit 40 [40,72,90] (.unit 15 [15,24,72,90] (.br 8 (.unit 6 [6,8,24] (.unit 9 [8,9,72] (.unit 12 [8,12,24] (.unit 10 [8,10,72,90] (.disj [[20,24,120]]))))) (.br 120 (.unit 20 [20,24,120] (.unit 45 [45,72,120] (.disj [[9,10,90],[4,5,24,120]]))) (.disj [[9,10,90],[2,3,6],[4,5,20]])))))) (.br 45 (.unit 120 [24,45,90,120] (.br 10 (.unit 9 [9,10,90] (.unit 15 [10,15,45,90] (.unit 40 [10,24,40,45,90] (.disj [[6,8,24],[12,20,45,90],[3,5,10,45,90]])))) (.br 5 (.unit 6 [5,6,45,90] (.unit 8 [5,8,24,45,90] (.disj [[4,5,20],[15,18,90],[3,5,9,45]]))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 20 [8,20,24,45,90] (.disj [[15,18,90]])))) (.disj [[15,18,90],[12,20,45,90],[2,3,6]]))))) (.br 6 (.unit 8 [6,8,24] (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,15],[20,24,120]])) (.br 120 (.unit 20 [20,24,120] (.disj [[8,12,24],[9,10,90],[15,18,90],[4,5,24,120]])) (.disj [[8,12,24],[9,10,90],[15,18,90],[4,5,20]])))))) (.br 10 (.unit 9 [9,10,90] (.br 15 (.unit 6 [6,10,15] (.unit 18 [15,18,90] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[2,3,10,15],[4,10,12,15],[15,20,90,180]])))) (.br 180 (.unit 12 [10,12,90,180] (.br 120 (.unit 72 [72,120,180] (.unit 40 [40,90,120,180] (.unit 8 [8,10,90,120,180] (.disj [[18,20,180],[2,3,6]])))) (.br 6 (.unit 18 [6,10,18,90] (.unit 20 [6,10,20,90,180] (.disj [[2,3,6],[8,10,40]]))) (.disj [[8,10,40],[18,20,180],[3,5,10,45,90]])))) (.br 6 (.unit 18 [6,10,18,90] (.disj [[2,3,6],[4,6,12],[8,10,40],[5,6,45,90]])) (.br 40 (.unit 8 [8,10,40] (.unit 72 [40,72,90] (.disj [[10,18,40,90,120],[3,4,12]]))) (.br 12 (.disj [[3,4,12],[8,10,72,90],[12,20,45,90]]) (.disj [[8,10,72,90],[4,5,20]]))))))) (.br 180 (.br 20 (.unit 18 [18,20,180] (.unit 15 [15,20,90,180] (.br 12 (.unit 45 [12,20,45,90] (.br 40 (.unit 72 [40,72,90] (.unit 120 [12,20,40,120] (.unit 8 [8,12,40,90,180] (.disj [[3,4,12]])))) (.disj [[3,4,12],[72,120,180],[5,9,12,180]]))) (.br 72 (.unit 40 [40,72,90] (.unit 120 [72,120,180] (.disj [[4,5,20],[8,9,72]]))) (.disj [[4,5,20],[6,9,20,180],[40,90,120,180]]))))) (.br 120 (.unit 72 [72,120,180] (.unit 40 [40,90,120,180] (.br 12 (.unit 15 [12,15,90,180] (.disj [[3,4,12],[5,9,12,180],[12,18,45,180]])) (.disj [[15,18,90],[8,9,120,180],[2,3,6]])))) (.br 12 (.unit 15 [12,15,90,180] (.disj [[3,4,12],[40,72,90],[5,9,12,180],[12,18,45,180]])) (.br 6 (.disj [[2,3,6],[6,9,18],[40,72,90],[5,6,45,90]]) (.disj [[15,18,90],[40,72,90],[3,5,9,45]]))))) (.br 5 (.br 20 (.unit 4 [4,5,20] (.br 120 (.br 8 (.unit 3 [3,5,8,120] (.unit 15 [5,8,15,120] (.unit 40 [5,8,20,40] (.unit 18 [5,8,18,90,120] (.unit 72 [5,8,20,72,90] (.done)))))) (.disj [[15,18,90],[40,72,90],[3,5,12,20],[5,6,45,90]])) (.disj [[15,18,90],[40,72,90],[3,5,12,20],[5,6,45,90]]))) (.br 120 (.br 45 (.unit 72 [45,72,120] (.unit 6 [5,6,45,90] (.br 15 (.unit 18 [15,18,90] (.unit 8 [5,8,15,120] (.unit 9 [5,9,15,45] (.done)))) (.disj [[3,5,8,120],[18,40,45,120]])))) (.disj [[15,18,90],[40,72,90],[3,5,8,120],[4,6,12]])) (.disj [[15,18,90],[40,72,90],[5,6,45,90],[3,4,12]]))) (.br 45 (.br 120 (.unit 72 [45,72,120] (.br 40 (.unit 18 [18,40,45,120] (.unit 15 [15,40,45,90,120] (.disj [[12,20,40,120],[6,8,45,90,120]]))) (.disj [[15,18,90],[12,20,45,90],[6,8,45,90,120]]))) (.disj [[15,18,90],[40,72,90],[12,20,45,90],[2,3,6]])) (.br 18 (.unit 15 [15,18,90] (.disj [[6,9,18],[40,72,90],[3,4,12]])) (.disj [[40,72,90],[2,3,6],[8,15,20,120]]))))))))) (.br 24 (.br 120 (.unit 20 [20,24,120] (.unit 30 [24,30,120] (.br 40 (.unit 15 [15,24,40] (.unit 60 [24,40,60] (.br 8 (.unit 6 [6,8,24] (.unit 10 [8,10,40] (.unit 12 [8,12,24] (.unit 5 [5,8,24,40,120] (.disj [[8,9,72],[2,3,8,24]]))))) (.br 6 (.unit 5 [5,6,40,120] (.unit 10 [6,10,24,40] (.disj [[2,3,6],[4,6,12],[6,9,18]]))) (.disj [[18,24,72],[4,5,24,120],[2,3,10,24,40],[9,12,45,180]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.disj [[8,9,72],[2,3,8,24],[4,5,24,120],[8,10,60,120],[18,24,120,180]]))) (.br 72 (.unit 18 [18,24,72] (.unit 45 [45,72,120] (.unit 180 [72,120,180] (.disj [[4,5,24,120],[6,9,24,72],[15,24,60,120]])))) (.br 60 (.unit 15 [15,24,60,120] (.disj [[10,12,60],[45,60,180],[4,5,24,120],[2,3,6]])) (.br 6 (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,15]]) (.disj [[4,5,24,120],[18,24,120,180],[2,3,10,15]])))))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.br 30 (.unit 5 [5,8,24,30] (.unit 20 [8,20,24,30] (.disj [[8,9,72],[8,10,40],[18,30,45],[2,3,8,24],[8,15,24,60]]))) (.disj [[8,9,72],[8,10,40],[2,3,8,24],[8,15,24,60],[4,5,20],[8,18,24,45,180]])))) (.br 9 (.br 30 (.br 45 (.unit 18 [18,30,45] (.unit 6 [6,9,30,45] (.unit 72 [9,24,30,45,72] (.br 5 (.unit 3 [3,5,9,45] (.unit 15 [5,9,15,45] (.unit 40 [5,9,24,40,45] (.disj [[4,5,20],[45,60,180]])))) (.disj [[10,15,30],[12,20,30],[24,40,60],[2,3,9,30,45]]))))) (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.br 6 (.unit 5 [5,6,30] (.unit 18 [6,9,18] (.unit 4 [4,6,20,30] (.unit 180 [6,9,20,180] (.unit 72 [6,9,24,72] (.done)))))) (.disj [[4,5,20],[10,15,30],[18,20,180],[2,3,9,24,72]])))) (.br 6 (.unit 5 [5,6,30] (.unit 18 [6,9,18] (.unit 72 [6,9,24,72] (.disj [[2,3,6],[4,6,12],[6,10,15]])))) (.br 10 (.unit 15 [10,15,30] (.unit 40 [10,24,30,40] (.disj [[10,12,60],[18,24,72],[3,5,10,30]]))) (.br 18 (.unit 72 [18,24,72] (.unit 5 [5,9,18,30] (.disj [[15,24,40],[2,3,9,18]]))) (.disj [[15,24,40],[5,9,24,30,72],[3,4,12]])))))) (.br 6 (.unit 18 [6,9,18] (.unit 72 [6,9,24,72] (.disj [[2,3,6],[4,6,12],[6,10,15],[24,40,60],[6,9,20,180]]))) (.br 12 (.br 180 (.unit 5 [5,9,12,180] (.unit 45 [9,12,45,180] (.disj [[3,4,12],[10,12,60],[15,24,40],[18,20,180]]))) (.br 4 (.unit 3 [3,4,12] (.unit 18 [4,9,12,18] (.unit 72 [4,9,12,24,72] (.disj [[4,5,20],[10,12,60]])))) (.disj [[10,12,60],[15,24,40],[18,24,72],[3,5,9,45]]))) (.br 40 (.unit 15 [15,24,40] (.unit 60 [24,40,60] (.disj [[18,24,72],[5,9,24,40,45],[2,3,10,24,40]]))) (.disj [[18,24,72],[4,5,20],[45,60,180],[2,3,10,15]]))))) (.br 60 (.unit 40 [24,40,60] (.disj [[10,12,60],[15,20,60],[18,24,72],[45,60,180],[2,3,6],[4,5,30,60]])) (.br 6 (.br 10 (.unit 15 [6,10,15] (.unit 40 [6,10,24,40] (.disj [[2,3,6],[4,6,12],[5,6,30],[18,24,72]]))) (.disj [[2,3,6],[4,6,12],[5,6,30],[15,24,40],[18,24,72]])) (.br 18 (.unit 72 [18,24,72] (.disj [[15,24,40],[18,20,180],[18,30,45],[3,4,12]])) (.br 15 (.unit 40 [15,24,40] (.disj [[10,15,30],[3,4,12],[24,45,72,180]])) (.disj [[3,4,12],[10,24,30,40],[24,45,72,180]])))))))) (.br 30 (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.br 9 (.br 6 (.unit 5 [5,6,30] (.unit 18 [6,9,18] (.unit 4 [4,6,20,30] (.unit 180 [6,9,20,180] (.unit 45 [6,9,30,45] (.disj [[2,3,6],[6,10,15]])))))) (.disj [[4,5,20],[8,9,72],[10,15,30],[18,20,180],[30,40,120],[2,3,9,30,45]])) (.br 120 (.unit 40 [30,40,120] (.disj [[4,5,20],[10,15,30],[18,20,180],[45,72,120],[6,8,30,120]])) (.br 4 (.unit 5 [4,5,20] (.unit 3 [3,4,20,30] (.unit 6 [4,6,20,30] (.disj [[10,15,30],[18,20,180]])))) (.br 10 (.unit 15 [10,15,30] (.disj [[5,6,30],[8,10,40],[18,20,180]])) (.disj [[5,6,30],[18,20,180],[8,15,30,40]]))))))) (.br 120 (.unit 40 [30,40,120] (.br 8 (.unit 6 [6,8,30,120] (.unit 12 [8,12,30,120] (.br 5 (.unit 3 [3,5,8,120] (.unit 15 [5,8,15,120] (.disj [[8,9,72],[18,30,45],[4,5,30,60]]))) (.disj [[8,9,72],[10,15,30],[18,30,45],[2,3,8,30,120]])))) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,15],[45,72,120]])) (.br 18 (.unit 45 [18,30,45] (.unit 72 [18,30,72,120] (.disj [[10,15,30],[5,9,18,30],[18,30,60,180]]))) (.br 60 (.br 12 (.unit 10 [10,12,60] (.unit 15 [12,15,60] (.disj [[3,4,12],[45,60,180]]))) (.disj [[10,15,30],[45,60,180],[4,5,30,60]])) (.disj [[10,15,30],[45,72,120],[3,4,12]])))))) (.br 6 (.unit 5 [5,6,30] (.br 9 (.unit 18 [6,9,18] (.unit 45 [6,9,30,45] (.disj [[2,3,6],[4,6,12],[6,10,15],[8,9,72]]))) (.disj [[2,3,6],[4,6,12],[6,10,15],[18,30,45],[6,8,40,60]]))) (.br 60 (.br 12 (.unit 10 [10,12,60] (.unit 15 [12,15,60] (.disj [[3,4,12],[18,30,45],[8,12,40,60],[5,9,12,180]]))) (.br 18 (.unit 45 [18,30,45] (.unit 180 [18,30,60,180] (.disj [[10,15,30],[4,5,30,60],[18,40,60,72]]))) (.disj [[10,15,30],[45,60,180],[4,5,30,60],[8,9,72]]))) (.br 10 (.unit 15 [10,15,30] (.disj [[8,10,40],[18,30,45],[3,5,10,30],[4,9,10,30,180]])) (.br 9 (.br 45 (.unit 18 [18,30,45] (.disj [[8,9,72],[3,5,9,45],[9,12,45,180]])) (.disj [[8,9,72],[5,9,18,30],[3,4,12]])) (.disj [[18,30,45],[3,4,12],[8,15,30,40]]))))))) (.br 60 (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.br 120 (.unit 40 [40,60,120] (.br 9 (.br 5 (.unit 8 [5,8,15,120] (.unit 45 [5,9,15,45] (.unit 180 [5,9,15,60,180] (.unit 72 [5,9,15,72,120] (.disj [[6,9,18]]))))) (.disj [[6,9,18],[8,9,72],[45,60,180],[3,4,15,60]])) (.disj [[6,10,15],[45,60,180],[3,4,15,60],[5,8,15,120]]))) (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.disj [[2,3,6],[6,9,18],[45,60,180]]))) (.br 9 (.br 3 (.unit 4 [3,4,15,60] (.disj [[8,9,72],[45,60,180],[2,3,9,18]])) (.disj [[8,9,72],[45,60,180],[4,9,15,18,60]])) (.disj [[45,60,180],[3,4,15,60],[8,10,40]])))))) (.br 40 (.unit 120 [40,60,120] (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.unit 12 [8,12,40,60] (.disj [[8,9,72],[45,60,180],[5,8,20,40]])))) (.disj [[10,12,60],[45,60,180],[18,40,60,72],[2,3,6],[4,5,20]]))) (.br 180 (.unit 45 [45,60,180] (.br 9 (.br 20 (.unit 18 [18,20,180] (.unit 6 [6,9,20,180] (.disj [[4,5,20],[8,9,72],[10,12,60]]))) (.disj [[6,9,18],[8,9,72],[10,12,60],[3,5,9,60,180]])) (.disj [[10,12,60],[18,20,180],[72,120,180],[2,3,6]]))) (.br 6 (.disj [[2,3,6],[4,6,12],[6,9,18],[6,10,20,60],[45,72,120]]) (.br 10 (.unit 12 [10,12,60] (.disj [[8,10,60,120],[4,5,20],[2,3,9,18]])) (.br 5 (.br 20 (.unit 4 [4,5,20] (.disj [[3,5,12,20],[5,8,20,60,120]])) (.disj [[3,4,12],[8,9,72]])) (.disj [[3,4,12],[8,9,72]]))))))) (.br 9 (.br 180 (.br 12 (.unit 5 [5,9,12,180] (.unit 45 [9,12,45,180] (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.unit 18 [4,9,12,18] (.unit 20 [4,9,12,20,180] (.disj [[8,9,72]]))))) (.disj [[6,9,18],[8,9,72],[12,20,40,120],[2,3,10,15]])))) (.br 120 (.unit 72 [72,120,180] (.unit 8 [8,9,120,180] (.br 6 (.unit 18 [6,9,18] (.unit 20 [6,9,20,180] (.disj [[2,3,6],[6,10,15]]))) (.disj [[18,20,180],[3,5,9,45],[10,15,40,120]])))) (.br 20 (.unit 18 [18,20,180] (.unit 6 [6,9,20,180] (.disj [[4,5,20],[8,9,72],[2,3,9,20,180]]))) (.br 6 (.unit 18 [6,9,18] (.disj [[2,3,6],[6,10,15],[8,9,72]])) (.disj [[8,9,72],[2,3,9,18],[5,9,15,45]]))))) (.br 5 (.br 120 (.br 40 (.unit 6 [5,6,40,120] (.unit 18 [5,9,18,40,120] (.disj [[4,5,20],[8,9,72],[3,5,9,45],[10,15,40,120]]))) (.br 3 (.unit 8 [3,5,8,120] (.unit 45 [3,5,9,45] (.unit 72 [3,5,9,72,120] (.disj [[2,3,6],[3,4,12]])))) (.disj [[4,5,20],[6,9,18],[8,9,72],[5,9,15,45]]))) (.br 20 (.unit 4 [4,5,20] (.disj [[6,9,18],[8,9,72],[3,5,9,45],[5,12,15,20]])) (.disj [[6,9,18],[8,9,72],[3,5,9,45],[4,10,12,15]]))) (.br 6 (.unit 18 [6,9,18] (.disj [[2,3,6],[4,6,12],[6,10,15],[8,9,72]])) (.br 72 (.unit 8 [8,9,72] (.br 4 (.disj [[3,4,12],[45,72,120],[4,9,10,40,72]]) (.disj [[45,72,120],[2,3,9,18]]))) (.br 3 (.disj [[3,4,12],[2,3,9,18],[8,10,40]]) (.disj [[8,10,40],[4,9,12,18]])))))) (.br 120 (.br 40 (.br 20 (.unit 12 [12,20,40,120] (.disj [[4,5,20],[8,10,40],[18,20,180],[45,72,120],[2,3,6]])) (.br 10 (.unit 8 [8,10,40] (.unit 15 [10,15,40,120] (.disj [[45,72,120],[5,6,40,120],[3,4,12]]))) (.br 45 (.unit 72 [45,72,120] (.unit 18 [18,40,45,120] (.disj [[5,6,40,120],[3,4,12]]))) (.disj [[72,120,180],[5,6,40,120],[3,4,12]])))) (.br 72 (.unit 45 [45,72,120] (.unit 180 [72,120,180] (.br 5 (.disj [[4,5,20],[3,5,8,120],[6,10,15]]) (.disj [[2,3,6],[8,15,20,120]])))) (.br 5 (.disj [[4,5,20],[3,5,8,120],[6,10,15],[12,18,45,180]]) (.disj [[2,3,6],[18,20,180],[4,10,12,15]])))) (.br 4 (.br 12 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[4,10,12,15],[12,18,45,180]]))) (.br 20 (.unit 5 [4,5,20] (.disj [[18,20,180],[2,3,6],[8,10,40]])) (.br 6 (.disj [[2,3,6],[6,10,15],[4,6,18,45,180]]) (.disj [[8,10,40],[3,4,18,45,180]])))) (.br 6 (.br 10 (.unit 15 [6,10,15] (.disj [[2,3,6],[8,10,40],[18,20,180]])) (.br 2 (.unit 3 [2,3,6] (.br 20 (.disj [[18,20,180],[2,5,6,12,20]]) (.disj [[12,18,45,180]]))) (.br 180 (.disj [[18,20,180],[6,8,45,72,180]]) (.disj [[3,5,12,20]])))) (.br 180 (.br 18 (.unit 20 [18,20,180] (.disj [[12,18,45,180],[8,10,40]])) (.disj [[8,10,40],[3,5,12,20]])) (.disj [[8,10,40],[3,5,12,20]]))))))))))

def cert_360 : DpllCert := .br 120 (.br 40 (.unit 30 [30,40,120] (.unit 60 [40,60,120] (.br 360 (.unit 36 [36,40,360] (.unit 45 [40,45,360] (.unit 90 [90,120,360] (.unit 180 [120,180,360] (.unit 72 [40,72,120,360] (.br 24 (.unit 15 [15,24,40] (.unit 20 [20,24,120] (.disj [[6,8,24],[4,5,24,120],[9,10,120,360],[12,18,40,360]]))) (.disj [[8,10,40],[5,6,40,120],[9,12,40,360],[15,18,120,360],[3,4,20,40,120]]))))))) (.br 24 (.unit 15 [15,24,40] (.unit 20 [20,24,120] (.br 180 (.unit 72 [72,120,180] (.unit 18 [18,24,120,180] (.unit 36 [24,36,120,180] (.unit 90 [24,40,90,180] (.disj [[6,8,24],[4,5,24,120],[9,12,45,180],[2,3,10,24,40]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 10 [8,10,40] (.unit 12 [8,12,24] (.unit 5 [5,8,24,40,120] (.disj [[8,9,72],[2,3,8,24],[8,18,24,36]]))))) (.br 45 (.unit 72 [45,72,120] (.unit 18 [18,40,45,120] (.unit 90 [24,45,90,120] (.disj [[4,5,24,120],[6,10,24,40],[12,36,40,45,120]])))) (.br 6 (.unit 5 [5,6,40,120] (.unit 10 [6,10,24,40] (.disj [[2,3,6],[4,6,12],[6,9,18]]))) (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.unit 90 [40,72,90] (.disj [[4,5,24,120]])))) (.disj [[4,5,24,120],[9,10,90],[12,18,36]])))))))) (.br 90 (.unit 72 [40,72,90] (.unit 180 [40,90,120,180] (.br 45 (.unit 18 [18,40,45,120] (.unit 15 [15,40,45,90,120] (.br 20 (.unit 36 [20,36,45] (.unit 12 [12,20,40,120] (.disj [[4,5,20],[8,10,40],[6,9,40,45,120]]))) (.br 5 (.unit 6 [5,6,40,120] (.disj [[8,10,40],[3,5,9,45],[4,5,36,45]])) (.disj [[8,10,40],[6,9,40,45,120],[12,36,40,45,120]]))))) (.br 18 (.unit 15 [15,18,90] (.unit 10 [10,18,40,90,120] (.disj [[6,9,18],[12,18,36],[5,8,18,90,120],[3,4,20,40,120]]))) (.br 20 (.unit 12 [12,20,40,120] (.disj [[4,5,20],[8,10,40],[9,15,40,90,120],[2,3,6]])) (.disj [[8,10,40],[5,6,40,120],[9,15,40,90,120],[3,4,12]])))))) (.br 36 (.br 180 (.unit 45 [36,45,180] (.unit 72 [72,120,180] (.unit 15 [15,36,40,120,180] (.br 20 (.unit 18 [18,20,180] (.unit 12 [12,20,36,180] (.unit 9 [9,20,36,40,120] (.disj [[4,5,20],[8,10,40]])))) (.disj [[8,10,40],[9,12,36],[5,6,36,180],[3,4,18,36]]))))) (.br 20 (.unit 45 [20,36,45] (.unit 12 [12,20,40,120] (.unit 72 [20,36,72,120] (.unit 9 [9,20,36,40,120] (.disj [[4,5,20],[8,10,40],[2,3,6]]))))) (.br 45 (.unit 72 [45,72,120] (.unit 18 [18,40,45,120] (.unit 12 [12,36,40,45,120] (.disj [[8,10,40],[4,5,36,45],[6,9,40,45,120]])))) (.disj [[8,10,40],[9,12,36],[5,6,40,120],[15,36,40,72],[3,4,18,36]])))) (.br 5 (.unit 6 [5,6,40,120] (.br 20 (.unit 4 [4,5,20] (.unit 8 [5,8,20,40] (.unit 12 [12,20,40,120] (.disj [[18,20,180],[45,72,120],[10,15,40,120]])))) (.br 9 (.unit 18 [5,9,18,40,120] (.disj [[8,9,72],[3,5,9,45],[5,9,12,180],[10,15,40,120]])) (.br 10 (.unit 8 [8,10,40] (.unit 15 [10,15,40,120] (.unit 3 [3,5,10,40,120] (.disj [[45,72,120]])))) (.br 45 (.unit 72 [45,72,120] (.unit 18 [18,40,45,120] (.disj [[3,5,8,120]]))) (.disj [[72,120,180],[3,5,8,120]])))))) (.br 20 (.unit 12 [12,20,40,120] (.br 180 (.unit 18 [18,20,180] (.unit 72 [72,120,180] (.disj [[8,10,40],[6,9,20,180],[3,4,20,40,120]]))) (.disj [[8,10,40],[45,72,120],[3,4,20,40,120],[6,9,18]]))) (.br 45 (.unit 72 [45,72,120] (.unit 18 [18,40,45,120] (.disj [[8,10,40],[6,9,40,45,120],[3,4,12]]))) (.disj [[8,10,40],[72,120,180],[2,3,6],[4,9,12,18]])))))))))) (.br 180 (.unit 72 [72,120,180] (.unit 360 [120,180,360] (.br 36 (.unit 30 [30,36,180] (.unit 45 [36,45,180] (.unit 24 [24,36,120,180] (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 20 [12,20,36,180] (.unit 8 [8,12,36,120,180] (.disj [[3,4,12],[10,12,60],[5,6,36,180]]))))) (.br 60 (.unit 90 [36,60,90] (.unit 20 [20,36,60,180] (.disj [[5,6,36,180],[8,9,120,180],[10,15,36,180],[3,4,18,36]]))) (.br 6 (.unit 5 [5,6,36,180] (.unit 8 [6,8,36,120,180] (.disj [[2,3,6],[6,9,18],[6,10,15]]))) (.br 15 (.unit 10 [10,15,36,180] (.disj [[15,18,90],[5,8,15,120],[3,4,20,36,180]])) (.disj [[18,20,180],[8,9,120,180],[3,5,10,36,180]])))))))) (.br 90 (.unit 60 [60,90,180] (.br 15 (.unit 18 [15,18,90] (.unit 12 [12,15,90,180] (.unit 20 [15,20,90,180] (.unit 24 [15,24,90,120,180] (.disj [[6,10,15],[30,45,90],[5,8,15,120],[3,4,15,90,180]]))))) (.br 30 (.unit 24 [24,30,120] (.unit 45 [30,45,90] (.unit 20 [20,30,90,180] (.br 10 (.unit 9 [9,10,90] (.unit 12 [10,12,90,180] (.unit 18 [10,18,30,90] (.unit 8 [8,10,90,120,180] (.done))))) (.disj [[5,6,30],[8,9,120,180],[3,4,12]]))))) (.br 8 (.unit 9 [8,9,120,180] (.unit 10 [8,10,90,120,180] (.disj [[6,8,24],[18,20,180],[3,5,8,120],[8,12,45,90,120]]))) (.br 12 (.unit 10 [10,12,90,180] (.disj [[3,4,12],[18,20,180],[5,9,12,180],[24,45,90,120]])) (.disj [[9,10,90],[18,20,180],[24,45,90,120],[2,3,6]])))))) (.br 30 (.unit 24 [24,30,120] (.br 20 (.unit 12 [12,20,30] (.unit 18 [18,20,180] (.unit 60 [20,30,60] (.disj [[4,5,20],[10,15,30],[6,8,30,120],[9,20,30,45,180]])))) (.br 9 (.unit 8 [8,9,120,180] (.br 45 (.unit 18 [18,30,45] (.unit 60 [45,60,180] (.unit 6 [6,9,30,45] (.unit 12 [9,12,45,180] (.disj [[10,15,30]]))))) (.disj [[5,6,30],[10,15,30],[18,30,60,180],[3,4,12]]))) (.br 60 (.unit 45 [45,60,180] (.unit 18 [18,30,60,180] (.disj [[5,6,30],[10,12,60],[8,15,30,60,120]]))) (.disj [[5,6,30],[10,15,30],[18,30,45],[8,12,30,120]]))))) (.br 24 (.unit 20 [20,24,120] (.unit 18 [18,24,120,180] (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 9 [8,9,120,180] (.disj [[45,60,180],[2,3,8,24]])))) (.disj [[45,60,180],[4,5,24,120],[6,9,24,120,180],[2,3,10,15]])))) (.br 9 (.unit 8 [8,9,120,180] (.br 12 (.unit 5 [5,9,12,180] (.unit 45 [9,12,45,180] (.disj [[3,4,12],[6,9,18],[10,12,60]]))) (.disj [[6,9,18],[45,60,180],[4,5,20],[2,3,10,15]]))) (.br 60 (.unit 45 [45,60,180] (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.disj [[6,10,15],[3,4,15,60]]))) (.disj [[10,12,60],[18,20,180],[2,3,6]]))) (.br 20 (.unit 18 [18,20,180] (.disj [[4,5,20],[8,15,20,120],[2,3,6]])) (.disj [[2,3,6],[5,8,15,120],[12,18,45,180]])))))))))) (.br 30 (.unit 24 [24,30,120] (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.unit 72 [45,72,120] (.unit 360 [30,45,120,360] (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.unit 36 [20,36,45] (.disj [[4,5,20],[10,15,30],[6,8,30,120]])))) (.br 6 (.unit 5 [5,6,30] (.unit 8 [6,8,30,120] (.unit 9 [6,9,30,45] (.disj [[2,3,6],[4,6,12]])))) (.br 12 (.unit 8 [8,12,30,120] (.unit 36 [12,30,36,45] (.disj [[3,4,12],[10,12,60]]))) (.br 15 (.unit 10 [10,15,30] (.disj [[5,8,15,120],[15,36,45,60]])) (.disj [[3,5,8,120],[10,30,36,45,60]]))))))))) (.br 72 (.unit 18 [18,30,72,120] (.unit 90 [30,72,90,120] (.br 8 (.unit 9 [8,9,72] (.unit 6 [6,8,30,120] (.unit 12 [8,12,30,120] (.br 20 (.unit 60 [20,30,60] (.unit 15 [8,15,20,120] (.unit 360 [20,30,72,360] (.unit 36 [20,36,72,120] (.done))))) (.disj [[10,15,30],[60,72,360],[3,5,8,120]]))))) (.br 20 (.unit 12 [12,20,30] (.unit 60 [20,30,60] (.unit 360 [20,30,72,360] (.unit 36 [20,36,72,120] (.disj [[4,5,20],[10,15,30]]))))) (.br 15 (.unit 10 [10,15,30] (.br 60 (.unit 12 [12,15,60] (.unit 360 [60,72,360] (.unit 36 [15,36,60,72,120] (.disj [[5,6,30]])))) (.br 9 (.unit 5 [5,9,15,72,120] (.unit 6 [6,9,30,72,120] (.unit 360 [9,15,30,120,360] (.done)))) (.disj [[5,6,30],[12,15,72,360]])))) (.br 12 (.unit 36 [12,30,36,72,120] (.disj [[3,4,12],[5,6,30],[10,12,60]])) (.br 5 (.unit 6 [5,6,30] (.disj [[60,72,360],[3,5,10,30]])) (.disj [[60,72,360],[6,9,30,72,120]])))))))) (.br 15 (.unit 10 [10,15,30] (.br 60 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.unit 8 [8,15,30,60,120] (.disj [[5,6,30],[15,18,90],[3,4,15,60],[9,15,36,60]])))) (.br 8 (.unit 5 [5,8,15,120] (.unit 6 [6,8,30,120] (.unit 12 [8,12,30,120] (.unit 20 [8,15,20,120] (.disj [[15,18,90],[2,3,8,30,120]]))))) (.br 18 (.unit 90 [15,18,90] (.unit 360 [15,18,120,360] (.disj [[5,6,30],[12,18,36],[2,3,9,18]]))) (.br 20 (.unit 12 [12,20,30] (.disj [[4,5,20],[90,120,360],[9,20,30,36]])) (.disj [[5,6,30],[90,120,360],[3,4,12]])))))) (.br 12 (.unit 20 [12,20,30] (.unit 8 [8,12,30,120] (.disj [[3,4,12],[5,6,30],[9,12,36],[10,12,60],[90,120,360]]))) (.br 6 (.unit 5 [5,6,30] (.unit 8 [6,8,30,120] (.disj [[2,3,6],[6,9,18],[20,30,60],[90,120,360]]))) (.br 60 (.unit 20 [20,30,60] (.disj [[36,60,90],[4,5,30,60],[8,10,60,120],[2,3,9,18]])) (.br 18 (.disj [[90,120,360],[5,9,18,30],[8,18,30,36,120],[3,4,20,30]]) (.disj [[90,120,360],[4,5,20],[2,3,8,30,120]]))))))))) (.br 15 (.br 60 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.unit 24 [15,24,60,120] (.br 36 (.unit 90 [36,60,90] (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.unit 360 [36,60,120,360] (.unit 72 [15,36,60,72,120] (.disj [[6,10,15],[3,4,15,60]])))))) (.br 10 (.unit 6 [6,10,15] (.unit 8 [8,10,60,120] (.disj [[9,10,90],[45,72,120],[2,3,10,15],[15,18,120,360]]))) (.br 360 (.unit 72 [60,72,360] (.unit 90 [90,120,360] (.unit 18 [15,18,120,360] (.disj [[3,4,15,60],[5,8,15,120]])))) (.disj [[15,18,90],[45,72,120],[3,4,15,60],[5,8,15,120]]))))))) (.br 360 (.unit 90 [90,120,360] (.unit 18 [15,18,120,360] (.br 72 (.unit 45 [45,72,120] (.unit 12 [12,15,72,360] (.unit 20 [15,20,72,360] (.unit 24 [15,24,72,120,360] (.disj [[6,10,15],[8,9,72],[3,4,15,72,360]]))))) (.br 45 (.unit 24 [15,24,45,360] (.unit 10 [10,15,45,120,360] (.br 5 (.unit 8 [5,8,15,120] (.unit 9 [5,9,15,45] (.unit 6 [5,6,45,120,360] (.disj [[4,5,20]])))) (.br 20 (.unit 36 [20,36,45] (.unit 8 [8,15,20,120] (.unit 12 [12,20,45,120,360] (.done)))) (.disj [[8,15,36,45,120],[2,3,6]]))))) (.br 24 (.unit 20 [20,24,120] (.unit 9 [9,15,24,360] (.disj [[6,8,24],[4,5,24,120],[2,3,10,15]]))) (.br 10 (.unit 6 [6,10,15] (.unit 9 [9,10,120,360] (.disj [[2,3,10,15],[4,10,12,15]]))) (.disj [[5,8,15,120],[2,3,6],[9,12,36]]))))))) (.br 5 (.unit 8 [5,8,15,120] (.br 12 (.unit 20 [5,12,15,20] (.unit 24 [5,12,15,24,120] (.disj [[3,4,12],[6,10,15],[9,12,36],[15,18,90],[45,72,120]]))) (.br 72 (.unit 45 [45,72,120] (.unit 9 [5,9,15,72,120] (.disj [[4,5,20],[6,10,15],[15,18,90],[24,36,72]]))) (.br 45 (.unit 9 [5,9,15,45] (.br 90 (.unit 18 [15,18,90] (.unit 6 [5,6,45,90] (.unit 10 [10,15,45,90] (.unit 24 [24,45,90,120] (.done))))) (.br 20 (.unit 4 [4,5,20] (.unit 24 [20,24,120] (.unit 36 [20,36,45] (.done)))) (.disj [[6,10,15],[4,5,24,120]])))) (.br 18 (.unit 90 [15,18,90] (.disj [[4,5,20],[6,9,18],[2,3,10,15]])) (.br 20 (.unit 4 [4,5,20] (.unit 24 [20,24,120] (.disj [[6,10,15]]))) (.disj [[6,10,15],[4,5,24,120]]))))))) (.br 24 (.unit 20 [20,24,120] (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.unit 45 [45,72,120] (.unit 90 [15,24,72,90] (.disj [[6,8,24],[3,4,12]]))))) (.br 10 (.unit 6 [6,10,15] (.disj [[8,12,24],[9,10,90],[2,3,10,15],[10,24,36,45,120]])) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.disj [[15,18,90],[2,3,8,24]]))) (.disj [[15,18,90],[2,3,6],[9,12,36]]))))) (.br 10 (.unit 6 [6,10,15] (.disj [[9,10,90],[45,72,120],[2,3,10,15],[4,10,12,15],[8,15,20,120]])) (.disj [[15,18,90],[45,72,120],[8,15,20,120],[2,3,6],[9,12,36]])))))) (.br 90 (.unit 360 [90,120,360] (.br 72 (.unit 45 [45,72,120] (.br 8 (.unit 9 [8,9,72] (.unit 10 [8,10,72,90] (.br 24 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 18 [18,24,72] (.unit 20 [20,24,120] (.unit 36 [24,36,72] (.done)))))) (.disj [[36,60,90],[3,5,8,120],[8,18,20,90,120],[4,6,12]])))) (.br 24 (.unit 18 [18,24,72] (.unit 20 [20,24,120] (.unit 36 [24,36,72] (.unit 60 [24,60,72,90] (.disj [[9,10,90],[4,5,24,120]]))))) (.br 12 (.unit 20 [12,20,72,90,120] (.disj [[3,4,12],[9,10,90],[12,18,36],[5,6,72,90,120]])) (.br 36 (.unit 60 [36,60,90] (.unit 20 [20,36,72,120] (.disj [[9,10,90],[4,5,36,72,120]]))) (.disj [[9,10,90],[5,6,72,90,120],[20,60,72,90,120]])))))) (.br 12 (.br 18 (.unit 36 [12,18,36] (.unit 60 [12,18,60,90] (.br 5 (.unit 8 [5,8,18,90,120] (.unit 20 [5,12,18,20,90] (.disj [[3,4,12],[6,9,18],[24,45,90,120]]))) (.disj [[3,4,12],[6,9,18],[8,12,24],[12,20,45,90]])))) (.br 45 (.unit 20 [12,20,45,90] (.unit 24 [24,45,90,120] (.unit 8 [8,12,45,90,120] (.disj [[3,4,12],[9,10,90],[36,60,90]])))) (.disj [[3,4,12],[8,12,24],[9,10,90],[36,60,90],[2,5,6,12,20]]))) (.br 45 (.unit 24 [24,45,90,120] (.br 5 (.unit 6 [5,6,45,90] (.disj [[4,5,20],[9,10,90],[36,60,90],[3,5,8,120]])) (.disj [[9,10,90],[20,36,45],[6,8,45,90,120],[3,4,18,60,90]]))) (.disj [[9,10,90],[20,24,120],[36,60,90],[2,3,6],[5,8,18,90,120]]))))) (.br 24 (.unit 20 [20,24,120] (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.disj [[8,9,72],[2,3,8,24],[4,5,24,120],[8,10,60,120],[8,18,24,36]]))) (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.unit 45 [45,72,120] (.disj [[60,72,360],[4,5,24,120],[6,9,24,72]])))) (.br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.unit 5 [4,5,24,120] (.disj [[9,12,36],[10,12,60]])))) (.br 60 (.unit 10 [10,12,60] (.disj [[9,12,36],[24,45,60,360],[3,5,12,24,120]])) (.disj [[9,12,36],[3,5,12,24,120],[10,18,24,360]]))) (.br 10 (.disj [[4,5,24,120],[9,10,120,360],[6,10,24,60,120],[10,24,36,45,120]]) (.disj [[4,5,24,120],[2,3,6],[24,45,60,360]])))))) (.br 36 (.br 72 (.unit 45 [45,72,120] (.unit 20 [20,36,72,120] (.disj [[8,9,72],[12,18,36],[60,72,360],[4,5,36,72,120],[2,3,6]]))) (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[3,4,12],[10,12,60],[20,36,45],[2,5,6,8,120]]))) (.br 60 (.unit 360 [36,60,120,360] (.br 10 (.unit 8 [8,10,60,120] (.unit 18 [10,18,36,60] (.disj [[20,36,45],[2,3,6]]))) (.br 5 (.disj [[4,5,20],[3,5,8,120],[6,9,18]]) (.disj [[20,36,45],[2,3,6]])))) (.br 5 (.br 45 (.unit 20 [20,36,45] (.unit 4 [4,5,36,45] (.disj [[3,5,8,120],[5,6,45,120,360]]))) (.disj [[4,5,20],[3,5,8,120],[6,9,18]])) (.disj [[20,36,45],[2,3,6],[9,10,120,360]]))))) (.br 60 (.br 360 (.unit 72 [60,72,360] (.br 12 (.unit 10 [10,12,60] (.unit 9 [9,12,60,120,360] (.unit 18 [12,18,60,120,360] (.disj [[3,4,12],[8,12,45,60,360]])))) (.br 8 (.unit 10 [8,10,60,120] (.disj [[3,5,8,120],[6,8,45,60,360],[8,18,20,60,360]])) (.disj [[9,10,120,360],[20,45,60,120,360],[2,3,6]])))) (.br 10 (.unit 12 [10,12,60] (.unit 8 [8,10,60,120] (.disj [[45,72,120],[6,10,20,60],[2,3,9,18]]))) (.br 5 (.disj [[4,5,20],[45,72,120],[3,5,8,120],[6,9,18]]) (.disj [[45,72,120],[2,3,6],[4,9,12,18]])))) (.br 6 (.br 5 (.br 3 (.unit 2 [2,3,6] (.unit 8 [3,5,8,120] (.disj [[3,4,12],[6,9,18],[45,72,120]]))) (.disj [[4,5,20],[6,9,18],[45,72,120],[2,5,6,8,120]])) (.disj [[2,3,6],[4,6,12],[6,9,18],[45,72,120]])) (.br 72 (.unit 45 [45,72,120] (.br 9 (.unit 8 [8,9,72] (.disj [[9,10,120,360],[3,5,9,72,120]])) (.disj [[3,4,12],[8,10,72,120,360]]))) (.br 3 (.disj [[3,4,12],[3,5,8,120],[2,3,9,18]]) (.disj [[4,5,20],[9,10,120,360]])))))))))))) (.br 180 (.br 36 (.unit 30 [30,36,180] (.unit 45 [36,45,180] (.br 60 (.unit 90 [36,60,90] (.unit 20 [20,36,60,180] (.br 15 (.unit 12 [12,15,60] (.unit 9 [9,15,36,60] (.unit 10 [10,15,36,180] (.br 40 (.unit 24 [15,24,40] (.unit 360 [36,40,360] (.unit 72 [15,36,40,72] (.unit 8 [8,15,36,40,180] (.disj [[3,4,15,60]]))))) (.disj [[24,36,72],[3,4,15,60],[5,6,36,180],[8,15,18,360]]))))) (.br 40 (.unit 24 [24,40,60] (.unit 360 [36,40,360] (.br 12 (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.unit 8 [8,12,40,60] (.unit 72 [12,36,40,60,72] (.done)))))) (.br 18 (.unit 10 [10,18,36,60] (.unit 72 [18,40,60,72] (.unit 8 [8,18,36,40,60] (.disj [[6,9,18]])))) (.br 6 (.unit 5 [5,6,36,180] (.unit 8 [6,8,40,60] (.disj [[2,3,6]]))) (.disj [[8,10,40],[4,5,36,60,180]])))))) (.br 12 (.unit 9 [9,12,36] (.unit 10 [10,12,60] (.unit 18 [12,18,36] (.disj [[3,4,12],[8,12,24],[60,72,360]])))) (.br 18 (.unit 10 [10,18,36,60] (.disj [[6,9,18],[18,24,72],[3,4,18,36],[5,8,18,60,360]])) (.br 5 (.unit 6 [5,6,36,180] (.unit 4 [4,5,36,60,180] (.disj [[24,36,72],[3,5,9,60,180]]))) (.disj [[24,36,72],[2,3,6],[8,10,60,180,360]])))))))) (.br 24 (.unit 72 [24,36,72] (.br 18 (.unit 12 [12,18,36] (.unit 20 [18,20,180] (.unit 8 [8,18,24,36] (.br 10 (.unit 15 [10,15,36,180] (.unit 360 [10,18,24,360] (.unit 90 [10,18,36,90,180] (.unit 40 [10,24,36,40,180] (.disj [[6,9,18]]))))) (.disj [[6,9,18],[15,18,90],[36,40,360],[3,4,18,36]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 5 [5,8,24,36,180] (.unit 20 [8,20,24,36,180] (.disj [[8,10,40],[2,3,8,24],[24,36,90,360]]))))) (.br 12 (.unit 9 [9,12,36] (.unit 20 [12,20,36,180] (.disj [[3,4,12],[15,24,40],[5,6,36,180],[10,12,90,180]]))) (.br 40 (.unit 15 [15,24,40] (.unit 360 [36,40,360] (.unit 90 [24,40,90,180] (.unit 10 [10,24,36,40,180] (.disj [[5,6,36,180]]))))) (.br 20 (.unit 360 [20,24,180,360] (.disj [[4,5,20],[6,9,20,180],[10,15,36,180]])) (.disj [[5,6,36,180],[10,15,36,180],[24,36,90,360]]))))))) (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 20 [12,20,36,180] (.disj [[3,4,12],[36,40,360],[5,6,36,180],[8,12,36,72],[10,12,90,180]])))) (.br 6 (.unit 5 [5,6,36,180] (.disj [[2,3,6],[6,9,18],[6,10,15],[36,40,360],[6,8,36,72],[4,6,20,36,180]])) (.br 15 (.unit 10 [10,15,36,180] (.br 20 (.unit 18 [18,20,180] (.unit 90 [15,20,90,180] (.disj [[4,5,20],[36,40,360],[8,9,72]]))) (.br 40 (.unit 360 [36,40,360] (.unit 72 [15,36,40,72] (.unit 8 [8,15,36,40,180] (.disj [[15,18,90]])))) (.br 90 (.unit 18 [15,18,90] (.unit 9 [9,15,36,90,180] (.disj [[72,90,360]]))) (.disj [[8,9,72],[3,4,18,36]]))))) (.br 18 (.unit 20 [18,20,180] (.disj [[36,40,360],[3,4,18,36],[5,9,18,36,180],[10,18,36,90,180]])) (.br 72 (.br 90 (.unit 40 [40,72,90] (.unit 360 [72,90,360] (.disj [[8,9,72],[4,5,20]]))) (.disj [[8,9,72],[36,40,360],[4,5,20]])) (.disj [[36,40,360],[4,5,20],[9,10,90]])))))))))) (.br 90 (.unit 60 [60,90,180] (.br 24 (.unit 40 [24,40,90,180] (.br 15 (.unit 18 [15,18,90] (.unit 12 [12,15,90,180] (.unit 20 [15,20,90,180] (.unit 72 [15,24,72,90] (.unit 8 [8,15,24,90,180] (.disj [[6,10,15],[30,45,90],[9,15,24,360],[3,4,15,90,180]])))))) (.br 45 (.unit 30 [30,45,90] (.unit 72 [24,45,72,180] (.unit 360 [24,45,90,180,360] (.br 12 (.unit 8 [8,12,24] (.unit 9 [9,12,45,180] (.unit 10 [10,12,90,180] (.unit 18 [12,18,45,180] (.unit 20 [12,20,45,90] (.done)))))) (.br 6 (.unit 8 [6,8,24] (.unit 5 [5,6,45,90] (.disj [[2,3,6],[6,9,18]]))) (.disj [[9,10,90],[18,20,180],[5,8,24,45,90]])))))) (.br 20 (.unit 18 [18,20,180] (.unit 360 [20,24,180,360] (.unit 30 [20,30,90,180] (.br 9 (.unit 10 [9,10,90] (.unit 6 [6,9,20,180] (.unit 72 [9,20,24,72,180] (.disj [[4,5,20]])))) (.disj [[4,5,20],[6,8,24],[10,12,90,180]]))))) (.br 360 (.unit 72 [72,90,360] (.unit 18 [18,24,90,360] (.unit 30 [24,30,180,360] (.disj [[6,8,24],[9,10,90],[4,5,24,180,360]])))) (.br 10 (.unit 9 [9,10,90] (.unit 12 [10,12,90,180] (.disj [[6,8,24],[18,24,72],[3,5,10,30]]))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.disj [[8,9,72],[2,3,8,24]]))) (.disj [[18,24,72],[2,3,6],[5,9,12,180]])))))))) (.br 20 (.unit 18 [18,20,180] (.unit 15 [15,20,90,180] (.unit 30 [20,30,90,180] (.br 12 (.unit 10 [10,12,90,180] (.unit 45 [12,20,45,90] (.br 9 (.unit 5 [5,9,12,180] (.unit 6 [6,9,20,180] (.unit 4 [4,9,12,20,180] (.disj [[8,9,72]])))) (.disj [[3,4,12],[40,72,90],[2,5,6,12,20]])))) (.br 72 (.unit 40 [40,72,90] (.unit 360 [72,90,360] (.disj [[4,5,20],[8,9,72],[6,10,20,90,180]]))) (.disj [[4,5,20],[9,10,90],[2,3,6],[40,45,360]])))))) (.br 10 (.unit 9 [9,10,90] (.unit 12 [10,12,90,180] (.br 15 (.unit 6 [6,10,15] (.unit 30 [10,15,30] (.unit 18 [15,18,90] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[72,90,360]]))))) (.br 30 (.unit 45 [30,45,90] (.unit 18 [10,18,30,90] (.disj [[5,6,30],[8,10,40],[72,90,360]]))) (.disj [[8,10,40],[72,90,360],[6,10,18,90],[3,5,10,45,90]]))))) (.br 45 (.unit 30 [30,45,90] (.br 12 (.unit 9 [9,12,45,180] (.unit 15 [12,15,90,180] (.unit 18 [12,18,45,180] (.disj [[3,4,12],[40,45,360],[5,6,45,90]])))) (.br 72 (.unit 40 [40,72,90] (.unit 360 [72,90,360] (.disj [[8,9,72],[15,18,90],[5,6,45,90]]))) (.br 6 (.unit 5 [5,6,45,90] (.disj [[2,3,6],[6,9,18],[40,45,360]])) (.disj [[15,18,90],[40,45,360],[3,5,9,45]]))))) (.br 15 (.unit 18 [15,18,90] (.unit 12 [12,15,90,180] (.disj [[40,72,90],[9,15,30,90],[3,4,15,90,180],[5,8,15,180,360]]))) (.br 40 (.unit 72 [40,72,90] (.br 6 (.unit 8 [6,8,40,90,180] (.disj [[2,3,6],[4,6,12],[5,6,30]])) (.disj [[30,40,180,360],[8,12,40,90,180],[2,3,9,18]]))) (.br 9 (.br 5 (.unit 12 [5,9,12,180] (.disj [[5,6,30],[8,9,72],[2,3,9,18]])) (.disj [[6,9,18],[8,9,72],[3,4,12]])) (.disj [[72,90,360],[2,3,6],[4,5,30,90,180]]))))))))) (.br 360 (.br 24 (.unit 20 [20,24,180,360] (.unit 30 [24,30,180,360] (.br 40 (.unit 15 [15,24,40] (.unit 60 [24,40,60] (.unit 45 [40,45,360] (.unit 72 [24,40,72,360] (.disj [[6,8,24],[9,12,40,360],[10,18,24,360],[4,5,24,180,360]]))))) (.br 45 (.unit 60 [45,60,180] (.unit 15 [15,24,45,360] (.unit 72 [24,45,72,180] (.disj [[6,8,24],[9,12,45,180],[10,18,24,360],[4,5,24,180,360]])))) (.br 15 (.unit 9 [9,15,24,360] (.unit 60 [15,24,60,180,360] (.disj [[6,8,24],[18,24,72],[4,5,24,180,360],[2,3,10,15]]))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.disj [[8,9,72],[2,3,8,24],[10,18,24,360]]))) (.disj [[18,24,72],[4,5,24,180,360],[2,3,6],[10,12,60]]))))))) (.br 60 (.unit 45 [45,60,180] (.unit 72 [60,72,360] (.unit 40 [40,60,180,360] (.br 20 (.unit 15 [15,20,60] (.unit 18 [18,20,180] (.unit 30 [20,30,60] (.disj [[4,5,20],[10,12,60],[6,9,20,180]])))) (.br 15 (.unit 12 [12,15,60] (.disj [[6,10,15],[3,4,15,60],[8,15,18,360],[5,9,15,60,180]])) (.br 30 (.unit 18 [18,30,60,180] (.br 5 (.unit 6 [5,6,30] (.unit 4 [4,5,30,60] (.disj [[10,12,60]]))) (.disj [[10,12,60],[6,8,30,180,360]]))) (.disj [[10,12,60],[2,3,6],[5,8,18,60,360]]))))))) (.br 12 (.br 20 (.unit 30 [12,20,30] (.unit 18 [18,20,180] (.unit 40 [12,20,40,180,360] (.br 5 (.unit 4 [4,5,20] (.unit 3 [3,5,12,20] (.unit 9 [5,9,12,180] (.unit 15 [5,12,15,20] (.disj [[10,12,72,360]]))))) (.disj [[3,4,12],[6,9,20,180],[10,12,72,360],[8,15,20,180,360]]))))) (.br 40 (.unit 45 [40,45,360] (.unit 9 [9,12,40,360] (.unit 18 [12,18,40,360] (.unit 30 [30,40,180,360] (.disj [[3,4,12],[8,10,40],[12,15,72,360]]))))) (.br 45 (.unit 9 [9,12,45,180] (.unit 18 [12,18,45,180] (.unit 72 [45,72,180,360] (.disj [[3,4,12],[8,10,45,360],[5,6,30]])))) (.br 15 (.unit 72 [12,15,72,360] (.disj [[3,4,12],[6,10,15],[5,9,12,180],[8,15,18,360]])) (.disj [[3,4,12],[5,9,12,180],[10,12,72,360],[8,12,30,180,360]]))))) (.br 30 (.unit 40 [30,40,180,360] (.br 20 (.unit 18 [18,20,180] (.unit 72 [20,30,72,360] (.br 6 (.unit 5 [5,6,30] (.unit 4 [4,6,20,30] (.unit 9 [6,9,20,180] (.unit 8 [6,8,30,180,360] (.done))))) (.disj [[4,5,20],[10,15,30],[9,20,30,45,180]])))) (.br 6 (.unit 5 [5,6,30] (.unit 8 [6,8,30,180,360] (.disj [[2,3,6],[6,9,18],[6,10,15]]))) (.br 18 (.unit 45 [18,30,45] (.unit 72 [18,30,72,180,360] (.disj [[10,15,30],[5,9,18,30]]))) (.disj [[10,15,30],[45,72,180,360],[3,5,8,180,360]]))))) (.br 8 (.br 15 (.unit 18 [8,15,18,360] (.unit 5 [5,8,15,180,360] (.unit 20 [8,15,20,180,360] (.disj [[6,10,15],[8,9,72],[40,45,360]])))) (.br 45 (.unit 40 [40,45,360] (.unit 10 [8,10,45,360] (.unit 72 [45,72,180,360] (.disj [[18,20,180],[3,5,8,180,360]])))) (.disj [[8,9,72],[8,10,40],[18,20,180],[3,5,8,180,360]]))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,15],[40,45,360],[4,5,20]]) (.br 45 (.unit 40 [40,45,360] (.unit 72 [45,72,180,360] (.disj [[18,20,180],[3,5,9,45]]))) (.br 20 (.unit 18 [18,20,180] (.disj [[4,5,20],[15,20,72,360]])) (.disj [[10,15,40,180,360],[2,3,9,18]]))))))))) (.br 9 (.br 20 (.unit 18 [18,20,180] (.unit 6 [6,9,20,180] (.br 5 (.unit 4 [4,5,20] (.unit 12 [5,9,12,180] (.unit 30 [5,9,20,30,180] (.br 60 (.unit 15 [15,20,60] (.unit 45 [45,60,180] (.unit 3 [3,5,9,60,180] (.disj [[8,9,72]])))) (.disj [[8,9,72],[3,5,9,45],[15,24,40]]))))) (.br 12 (.unit 30 [12,20,30] (.unit 45 [9,12,45,180] (.unit 4 [4,9,12,20,180] (.disj [[8,9,72],[10,12,60],[2,3,9,20,180]])))) (.br 30 (.unit 60 [20,30,60] (.unit 45 [9,20,30,45,180] (.disj [[8,9,72],[10,15,30],[3,4,20,30]]))) (.br 72 (.unit 8 [8,9,72] (.unit 24 [9,20,24,72,180] (.disj [[15,20,60],[2,3,9,20,180]]))) (.disj [[15,20,60],[2,3,9,20,180],[8,10,40]]))))))) (.br 45 (.unit 60 [45,60,180] (.unit 12 [9,12,45,180] (.br 6 (.unit 18 [6,9,18] (.unit 30 [6,9,30,45] (.br 72 (.unit 8 [8,9,72] (.unit 24 [6,9,24,72] (.disj [[2,3,6],[6,10,15]]))) (.disj [[2,3,6],[6,8,24],[6,10,15]])))) (.br 72 (.unit 8 [8,9,72] (.unit 24 [24,45,72,180] (.disj [[18,30,45],[3,5,9,45],[9,15,40,72,180]]))) (.br 30 (.unit 18 [18,30,45] (.br 10 (.unit 15 [10,15,30] (.unit 4 [4,9,10,30,180] (.disj [[8,10,40]]))) (.disj [[3,5,9,45],[15,24,40]]))) (.br 3 (.unit 5 [3,5,9,45] (.disj [[2,3,9,18],[8,10,40]])) (.disj [[5,9,15,45],[8,10,40]]))))))) (.br 6 (.unit 18 [6,9,18] (.disj [[2,3,6],[4,6,12],[5,6,30],[6,8,24],[6,10,15],[6,9,40,60,72]])) (.br 12 (.unit 5 [5,9,12,180] (.br 60 (.unit 10 [10,12,60] (.unit 15 [12,15,60] (.disj [[3,4,12],[8,9,72],[24,40,60]]))) (.br 4 (.unit 3 [3,4,12] (.unit 18 [4,9,12,18] (.disj [[8,9,72],[4,10,12,15]]))) (.disj [[8,9,72],[10,15,30],[2,3,9,18]])))) (.br 40 (.br 72 (.unit 8 [8,9,72] (.unit 15 [9,15,40,72,180] (.disj [[18,24,72],[4,9,10,40,72],[3,5,9,60,180]]))) (.disj [[8,10,40],[15,24,40],[2,3,9,18],[4,5,30,60]])) (.br 18 (.disj [[8,9,72],[2,3,9,18],[5,9,18,30],[4,9,15,18,60]]) (.disj [[8,9,72],[10,15,30],[3,5,9,60,180]]))))))) (.br 60 (.unit 45 [45,60,180] (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.br 24 (.unit 40 [15,24,40] (.unit 8 [8,15,24,60] (.disj [[6,10,15],[18,24,72],[3,4,15,60]]))) (.br 30 (.unit 10 [10,15,30] (.unit 18 [18,30,60,180] (.disj [[5,6,30],[3,4,15,60]]))) (.disj [[6,10,15],[3,4,15,60],[18,40,60,72]]))))) (.br 20 (.unit 18 [18,20,180] (.unit 30 [20,30,60] (.disj [[4,5,20],[10,12,60],[24,40,60],[2,3,6]]))) (.br 40 (.unit 24 [24,40,60] (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.unit 12 [8,12,40,60] (.disj [[18,30,60,180]])))) (.disj [[10,12,60],[18,30,60,180],[2,3,6]]))) (.br 12 (.unit 10 [10,12,60] (.disj [[3,4,12],[8,12,24],[18,30,60,180]])) (.br 30 (.unit 18 [18,30,60,180] (.disj [[5,6,30],[2,3,8,24]])) (.disj [[2,3,6],[18,24,72]]))))))) (.br 24 (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.disj [[8,10,40],[18,20,180],[2,3,8,24],[5,8,24,30],[24,45,72,180]]))) (.br 18 (.unit 20 [18,20,180] (.unit 72 [18,24,72] (.br 6 (.disj [[2,3,6],[4,6,12],[5,6,30],[6,10,15]]) (.disj [[15,24,40],[18,30,45],[3,4,12]])))) (.br 6 (.disj [[2,3,6],[4,6,12],[5,6,30],[6,10,15],[24,45,72,180]]) (.br 15 (.unit 40 [15,24,40] (.disj [[10,15,30],[24,45,72,180],[3,4,12]])) (.disj [[24,45,72,180],[3,4,12],[10,24,30,40]]))))) (.br 20 (.unit 18 [18,20,180] (.br 12 (.unit 30 [12,20,30] (.br 5 (.unit 4 [4,5,20] (.unit 3 [3,5,12,20] (.unit 15 [5,12,15,20] (.disj [[5,8,20,40]])))) (.disj [[3,4,12],[6,10,15],[8,12,45,72,180]]))) (.br 30 (.br 6 (.unit 5 [5,6,30] (.unit 4 [4,6,20,30] (.disj [[2,3,6],[6,10,15]]))) (.br 10 (.unit 15 [10,15,30] (.disj [[4,5,20],[8,10,40]])) (.disj [[4,5,20],[8,15,30,40]]))) (.disj [[4,5,20],[2,3,6],[8,10,40]])))) (.br 6 (.disj [[2,3,6],[4,6,12],[5,6,30],[6,10,15],[6,8,45,72,180]]) (.br 10 (.br 15 (.unit 30 [10,15,30] (.disj [[8,10,40],[2,3,10,15],[4,10,12,15]])) (.disj [[8,10,40],[3,4,12],[18,30,45]])) (.br 45 (.disj [[18,30,45],[3,4,12],[15,40,45,72,180]]) (.disj [[3,4,12],[8,15,30,40]]))))))))))) (.br 60 (.br 15 (.unit 12 [12,15,60] (.unit 20 [15,20,60] (.br 24 (.unit 40 [15,24,40] (.unit 8 [8,15,24,60] (.br 90 (.unit 18 [15,18,90] (.unit 36 [36,60,90] (.unit 72 [15,24,72,90] (.disj [[6,10,15],[30,45,90],[3,4,15,60],[9,15,24,360]])))) (.br 360 (.unit 72 [60,72,360] (.unit 9 [9,15,24,360] (.unit 45 [15,24,45,360] (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.unit 18 [6,15,18,24,360] (.done)))) (.disj [[10,15,30],[3,4,15,60]]))))) (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.disj [[2,3,6],[5,6,30],[6,9,18]]))) (.disj [[10,15,30],[18,24,72],[3,4,15,60],[9,15,36,60]])))))) (.br 36 (.unit 90 [36,60,90] (.unit 9 [9,15,36,60] (.unit 45 [15,36,45,60] (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.unit 18 [6,15,18,36,60] (.disj [[2,3,6],[5,6,30]])))) (.disj [[10,15,30],[36,40,360],[3,4,15,60],[8,15,36,60,72]]))))) (.br 90 (.unit 18 [15,18,90] (.br 10 (.unit 6 [6,10,15] (.unit 9 [9,10,90] (.unit 30 [10,15,30] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[60,72,360]]))))) (.br 72 (.unit 40 [40,72,90] (.unit 360 [60,72,360] (.disj [[8,9,72],[30,45,90],[3,4,15,60]]))) (.br 45 (.unit 30 [30,45,90] (.disj [[40,45,360],[3,4,15,60],[5,6,45,90]])) (.disj [[3,4,15,60],[9,15,30,90],[6,8,40,60]]))))) (.br 6 (.unit 10 [6,10,15] (.unit 4 [4,6,15,60] (.disj [[2,3,6],[5,6,30],[6,9,18],[60,72,360]]))) (.br 360 (.unit 72 [60,72,360] (.disj [[10,15,30],[40,45,360],[3,4,15,60],[8,15,18,360]])) (.br 30 (.unit 10 [10,15,30] (.disj [[18,30,45],[3,4,15,60],[8,15,30,40]])) (.br 9 (.disj [[8,9,72],[3,4,15,60],[5,9,15,45]]) (.disj [[3,4,15,60],[8,10,40]])))))))))) (.br 90 (.unit 36 [36,60,90] (.br 72 (.unit 40 [40,72,90] (.unit 360 [60,72,360] (.unit 24 [24,60,72,90] (.br 12 (.unit 10 [10,12,60] (.unit 9 [9,12,60,90] (.unit 18 [12,18,60,90] (.unit 8 [8,12,60,72,90] (.disj [[3,4,12],[12,20,30]]))))) (.br 6 (.unit 8 [6,8,60,72,90] (.disj [[2,3,6],[5,6,30],[6,9,18],[6,10,20,60]])) (.br 30 (.unit 20 [20,30,60] (.unit 45 [30,45,90] (.disj [[8,9,72],[4,5,30,60]]))) (.disj [[8,9,72],[20,45,60,90],[3,4,18,60,90]]))))))) (.br 18 (.unit 12 [12,18,60,90] (.br 45 (.unit 30 [18,30,45] (.unit 20 [20,45,60,90] (.br 360 (.unit 40 [40,45,360] (.unit 24 [18,24,90,360] (.disj [[6,9,18],[8,10,45,360],[3,4,18,60,90]]))) (.br 6 (.unit 9 [6,9,18] (.unit 5 [5,6,45,90] (.unit 10 [6,10,18,90] (.unit 4 [4,6,18,60,90] (.done))))) (.disj [[9,10,90],[24,40,60],[3,4,18,60,90]]))))) (.br 10 (.unit 9 [9,10,90] (.unit 6 [6,10,18,90] (.unit 30 [10,18,30,90] (.disj [[8,10,40],[10,18,24,360],[2,3,10,18,90]])))) (.disj [[6,9,18],[20,30,60],[24,40,60],[3,4,18,60,90],[5,8,18,60,360]])))) (.br 45 (.unit 30 [30,45,90] (.unit 20 [20,45,60,90] (.br 8 (.br 24 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.unit 40 [24,40,60] (.unit 360 [24,45,60,360] (.unit 5 [5,8,24,45,90] (.done)))))) (.disj [[8,10,40],[5,6,45,90],[8,9,90,360],[3,4,12]])) (.disj [[9,10,90],[24,40,60],[5,6,45,90],[3,4,12]])))) (.br 12 (.unit 10 [10,12,60] (.unit 9 [9,12,60,90] (.br 30 (.unit 20 [12,20,30] (.disj [[3,4,12],[5,6,30],[8,12,24]])) (.disj [[3,4,12],[8,12,24],[2,5,6,12,20]])))) (.br 30 (.unit 20 [20,30,60] (.br 40 (.unit 24 [24,40,60] (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.unit 5 [5,8,30,40,60] (.done)))) (.disj [[5,6,30],[9,10,90]]))) (.disj [[5,6,30],[9,10,90],[2,3,8,24]]))) (.disj [[9,10,90],[24,40,60],[2,3,6],[4,5,20]]))))))) (.br 40 (.unit 24 [24,40,60] (.br 12 (.unit 10 [10,12,60] (.unit 8 [8,12,40,60] (.br 30 (.unit 20 [12,20,30] (.disj [[3,4,12],[5,6,30],[9,12,36],[18,30,45],[60,72,360]])) (.disj [[3,4,12],[9,12,36],[40,45,360],[18,40,60,72],[2,5,6,12,20]])))) (.br 8 (.unit 10 [8,10,40] (.unit 6 [6,8,40,60] (.br 5 (.unit 20 [5,8,20,40] (.unit 30 [5,8,30,40,60] (.disj [[8,9,72],[36,40,360],[2,3,8,40,60]]))) (.disj [[8,9,72],[20,30,60],[36,40,360],[2,3,8,40,60]])))) (.br 30 (.unit 20 [20,30,60] (.br 18 (.unit 45 [18,30,45] (.unit 72 [18,40,60,72] (.disj [[5,6,30],[36,40,360],[2,3,9,18]]))) (.br 360 (.unit 36 [36,40,360] (.unit 45 [40,45,360] (.unit 72 [60,72,360] (.disj [[5,6,30]])))) (.disj [[5,6,30],[10,30,36,40,72],[2,3,9,30,45]])))) (.br 360 (.unit 36 [36,40,360] (.unit 45 [40,45,360] (.unit 72 [60,72,360] (.disj [[10,18,40,60,360],[2,3,6]])))) (.br 6 (.disj [[2,3,6],[6,9,18],[6,10,20,60],[4,5,36,45]]) (.br 18 (.unit 72 [18,40,60,72] (.disj [[10,18,36,60],[4,5,20]])) (.br 20 (.disj [[4,5,20],[20,36,45]]) (.disj [[3,5,9,45]]))))))))) (.br 30 (.unit 20 [20,30,60] (.br 12 (.unit 10 [10,12,60] (.disj [[3,4,12],[5,6,30],[8,12,24],[9,12,36],[18,30,45],[60,72,360]])) (.br 5 (.unit 6 [5,6,30] (.unit 4 [4,5,30,60] (.disj [[18,30,45],[60,72,360],[3,5,10,30],[5,8,24,30]]))) (.br 45 (.unit 18 [18,30,45] (.disj [[60,72,360],[6,9,30,45],[10,30,36,45,60],[2,3,8,24]])) (.br 72 (.unit 360 [60,72,360] (.disj [[8,9,72],[18,24,72],[2,3,6]])) (.br 18 (.disj [[6,9,18],[10,18,36,60],[2,3,8,24]]) (.br 6 (.disj [[2,3,6],[6,8,24]]) (.disj [[2,3,8,24]])))))))) (.br 12 (.unit 10 [10,12,60] (.br 36 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.disj [[3,4,12],[8,12,24],[20,36,45],[60,72,360]]))) (.br 8 (.unit 24 [8,12,24] (.disj [[3,4,12],[8,9,72],[8,12,45,60,360],[2,5,6,12,20]])) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[60,72,360]]))) (.disj [[60,72,360],[2,3,6],[5,9,20,45,60]]))))) (.br 72 (.unit 360 [60,72,360] (.br 24 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.disj [[6,8,24],[4,5,20],[2,3,9,24,72]]))) (.disj [[8,9,72],[2,3,6],[4,5,20],[10,18,36,60]]))) (.br 6 (.disj [[2,3,6],[6,8,24],[6,9,18],[6,10,20,60],[4,5,36,45]]) (.br 20 (.disj [[4,5,20],[20,36,45],[2,3,10,20,60],[8,18,20,60,360]]) (.br 18 (.disj [[10,18,36,60],[2,3,9,18],[24,45,60,360]]) (.br 45 (.disj [[24,45,60,360],[3,5,9,45]]) (.disj [[2,3,8,24]]))))))))))) (.br 24 (.br 72 (.unit 18 [18,24,72] (.unit 36 [24,36,72] (.br 360 (.unit 90 [72,90,360] (.unit 40 [24,40,72,360] (.br 15 (.unit 9 [9,15,24,360] (.unit 12 [12,15,72,360] (.unit 20 [15,20,72,360] (.unit 45 [15,24,45,360] (.unit 8 [8,15,24,72,360] (.disj [[6,10,15]])))))) (.br 30 (.unit 20 [20,30,72,360] (.br 9 (.unit 8 [8,9,72] (.unit 6 [6,9,24,72] (.unit 5 [5,9,24,30,72] (.unit 45 [9,24,30,45,72] (.done))))) (.disj [[5,6,30],[8,12,24],[10,24,30,45,360]]))) (.disj [[6,8,24],[10,12,72,360],[4,5,20],[2,3,9,24,72]]))))) (.br 8 (.unit 6 [6,8,24] (.unit 9 [8,9,72] (.unit 12 [8,12,24] (.disj [[8,10,40],[2,3,8,24],[5,8,24,30],[15,24,72,90]])))) (.br 9 (.unit 6 [6,9,24,72] (.disj [[9,10,90],[15,24,40],[2,3,9,24,72],[4,9,12,24,72],[5,9,24,30,72]])) (.br 90 (.unit 40 [40,72,90] (.unit 15 [15,24,72,90] (.disj [[30,45,90],[6,10,24,72,90],[3,4,12]]))) (.br 6 (.disj [[2,3,6],[4,6,12],[5,6,30],[6,10,15]]) (.br 15 (.unit 40 [15,24,40] (.disj [[10,15,30],[3,4,12]])) (.disj [[3,4,12],[10,24,30,40]]))))))))) (.br 8 (.unit 6 [6,8,24] (.unit 12 [8,12,24] (.br 30 (.unit 5 [5,8,24,30] (.unit 20 [8,20,24,30] (.br 15 (.unit 10 [10,15,30] (.unit 40 [15,24,40] (.disj [[15,18,90],[2,3,8,24],[9,15,24,360]]))) (.disj [[8,10,40],[18,30,45],[2,3,8,24],[8,9,90,360]])))) (.br 360 (.br 18 (.unit 15 [8,15,18,360] (.unit 36 [8,18,24,36] (.unit 10 [10,18,24,360] (.unit 90 [18,24,90,360] (.unit 40 [8,18,24,40,360] (.disj [[2,3,8,24]])))))) (.disj [[8,10,40],[2,3,8,24],[8,9,90,360],[15,24,45,360],[4,5,20]])) (.br 3 (.unit 2 [2,3,8,24] (.br 18 (.unit 36 [8,18,24,36] (.unit 9 [3,8,9,18,24] (.disj [[8,10,40],[15,18,90]]))) (.br 45 (.disj [[8,10,40],[20,36,45],[3,5,9,45]]) (.disj [[8,10,40],[4,5,20]])))) (.br 40 (.unit 10 [8,10,40] (.unit 15 [15,24,40] (.disj [[5,8,20,40],[8,18,24,36]]))) (.disj [[8,18,24,36],[4,5,20],[9,10,90]]))))))) (.br 18 (.br 30 (.unit 45 [18,30,45] (.br 10 (.unit 15 [10,15,30] (.unit 360 [10,18,24,360] (.unit 90 [10,18,30,90] (.unit 40 [10,24,30,40] (.disj [[5,6,30],[12,18,36],[2,3,9,18]]))))) (.br 9 (.unit 6 [6,9,18] (.unit 5 [5,9,18,30] (.disj [[9,12,36],[15,18,90],[2,3,9,18],[4,9,18,20,30]]))) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[15,18,90],[6,18,20,30,36]])) (.br 12 (.unit 36 [12,18,36] (.unit 20 [12,20,30] (.disj [[3,4,12],[15,18,90]]))) (.disj [[15,18,90],[4,5,20],[36,40,360]])))))) (.br 360 (.unit 10 [10,18,24,360] (.unit 90 [18,24,90,360] (.br 40 (.unit 15 [15,24,40] (.unit 36 [36,40,360] (.unit 45 [40,45,360] (.unit 12 [12,18,40,360] (.disj [[6,9,18]]))))) (.disj [[6,9,18],[12,18,36],[15,24,45,360],[4,5,20]])))) (.br 6 (.unit 9 [6,9,18] (.br 4 (.unit 12 [4,6,12] (.unit 36 [4,6,18,36] (.disj [[2,3,6],[4,5,20],[6,10,15]]))) (.disj [[2,3,6],[6,10,15],[12,18,36],[5,6,45,90]]))) (.br 12 (.unit 36 [12,18,36] (.br 4 (.unit 3 [3,4,12] (.unit 9 [4,9,12,18] (.disj [[4,5,20],[15,18,90]]))) (.disj [[15,18,90],[2,3,9,18],[5,12,20,24,40]]))) (.br 15 (.unit 90 [15,18,90] (.unit 40 [15,24,40] (.disj [[4,5,20],[2,3,9,18]]))) (.br 3 (.disj [[2,3,9,18],[3,4,18,36],[3,5,10,45,90]]) (.disj [[4,5,20],[9,10,90]]))))))) (.br 45 (.br 30 (.unit 90 [30,45,90] (.br 6 (.unit 5 [5,6,30] (.unit 9 [6,9,30,45] (.disj [[2,3,6],[4,6,12],[6,10,15],[20,36,45]]))) (.br 36 (.unit 20 [20,36,45] (.unit 12 [12,30,36,45] (.disj [[10,15,30],[36,40,360],[4,5,36,45]]))) (.disj [[10,15,30],[12,20,30],[40,45,360],[3,5,9,45]])))) (.br 15 (.unit 40 [15,24,40] (.unit 360 [15,24,45,360] (.disj [[6,10,15],[20,36,45],[5,9,15,45],[3,4,12]]))) (.br 40 (.unit 360 [40,45,360] (.disj [[20,36,45],[6,10,24,40],[5,9,24,40,45],[3,4,12]])) (.br 5 (.br 3 (.unit 9 [3,5,9,45] (.disj [[2,3,6],[3,4,12],[20,36,45]])) (.disj [[4,5,20],[5,6,45,90],[9,12,36]])) (.disj [[20,36,45],[2,3,6],[9,10,90]]))))) (.br 40 (.unit 15 [15,24,40] (.br 12 (.br 10 (.unit 6 [6,10,24,40] (.unit 30 [10,24,30,40] (.unit 4 [4,10,12,24,40] (.disj [[9,10,90],[36,40,360]])))) (.br 20 (.unit 30 [12,20,30] (.unit 5 [5,12,20,24,40] (.disj [[3,4,12],[9,12,36]]))) (.disj [[3,4,12],[9,12,36],[5,6,30]]))) (.disj [[36,40,360],[6,10,24,40],[4,5,20],[9,24,30,40,90]]))) (.br 12 (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[9,12,36],[4,10,12,15]]))) (.br 9 (.unit 36 [9,12,36] (.disj [[9,10,90],[12,20,30],[9,15,24,360]])) (.disj [[12,20,30],[2,3,6],[24,36,90,360]]))) (.br 6 (.disj [[2,3,6],[5,6,30],[6,10,15],[24,36,90,360]]) (.br 9 (.disj [[9,10,90],[9,15,24,360],[4,5,20]]) (.disj [[4,5,20],[10,15,30]]))))))))) (.br 30 (.br 45 (.unit 18 [18,30,45] (.unit 90 [30,45,90] (.br 36 (.unit 20 [20,36,45] (.unit 12 [12,30,36,45] (.disj [[5,6,30],[10,15,30],[36,40,360],[3,4,30,36,45],[8,9,72]]))) (.br 6 (.unit 5 [5,6,30] (.unit 9 [6,9,30,45] (.disj [[2,3,6],[4,6,12],[6,10,15],[40,45,360]]))) (.br 20 (.unit 12 [12,20,30] (.disj [[4,5,20],[10,15,30],[40,45,360],[8,9,72]])) (.disj [[10,15,30],[40,45,360],[3,4,12],[8,9,72]])))))) (.br 20 (.unit 12 [12,20,30] (.br 72 (.unit 360 [20,30,72,360] (.br 8 (.unit 9 [8,9,72] (.unit 36 [8,20,30,36,72] (.disj [[4,5,20],[8,10,40],[8,15,30,72,90],[2,3,6]]))) (.disj [[4,5,20],[10,15,30],[40,72,90],[9,20,30,36],[2,3,6]]))) (.br 18 (.br 9 (.unit 6 [6,9,18] (.unit 5 [5,9,18,30] (.unit 36 [9,20,30,36] (.unit 4 [4,9,18,20,30] (.disj [[9,10,90],[2,3,9,18]]))))) (.br 6 (.unit 5 [5,6,30] (.unit 4 [4,6,20,30] (.unit 36 [6,18,20,30,36] (.disj [[2,3,6],[6,10,15]])))) (.br 15 (.unit 10 [10,15,30] (.unit 90 [15,18,90] (.disj [[4,5,20],[8,15,18,360]]))) (.disj [[4,5,20],[10,18,30,90],[36,40,360]])))) (.br 5 (.unit 4 [4,5,20] (.unit 6 [5,6,30] (.disj [[10,15,30],[5,8,20,40],[9,20,30,36]]))) (.br 9 (.unit 36 [9,20,30,36] (.disj [[9,10,90],[3,4,20,30],[9,20,30,40,360]])) (.disj [[10,15,30],[3,4,20,30],[36,40,360]])))))) (.br 10 (.unit 15 [10,15,30] (.br 90 (.unit 9 [9,10,90] (.unit 18 [10,18,30,90] (.disj [[5,6,30],[8,10,40],[72,90,360],[3,4,12]]))) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[6,9,18],[8,10,40]])) (.br 12 (.disj [[3,4,12],[8,10,40],[9,12,36],[10,12,72,360]]) (.disj [[8,10,40],[3,5,10,30],[10,18,36,72,360]]))))) (.br 6 (.unit 5 [5,6,30] (.disj [[2,3,6],[4,6,12],[6,9,18],[36,40,360],[8,15,30,72,90]])) (.br 72 (.br 90 (.unit 40 [40,72,90] (.unit 360 [72,90,360] (.disj [[8,9,72],[15,18,90],[3,4,12]]))) (.br 36 (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.unit 8 [8,12,36,72] (.disj [[3,4,12]])))) (.disj [[8,9,72],[36,40,360],[3,4,18,36]])) (.br 9 (.unit 8 [8,9,72] (.disj [[5,9,18,30],[3,4,12]])) (.disj [[3,4,12],[8,15,30,40]])))) (.br 18 (.disj [[12,18,36],[15,18,90],[5,9,18,30],[3,4,18,40,360]]) (.disj [[3,4,12],[36,40,360],[9,15,30,90]]))))))) (.br 36 (.br 12 (.unit 9 [9,12,36] (.unit 18 [12,18,36] (.br 72 (.unit 8 [8,12,36,72] (.br 360 (.unit 40 [36,40,360] (.unit 90 [72,90,360] (.unit 10 [10,12,72,360] (.unit 15 [12,15,72,360] (.disj [[3,4,12]]))))) (.disj [[3,4,12],[20,36,45],[40,72,90],[6,10,15]]))) (.br 45 (.unit 20 [20,36,45] (.br 5 (.unit 4 [4,5,36,45] (.unit 3 [3,5,12,36,45] (.unit 15 [5,12,15,36,45] (.disj [[36,40,360]])))) (.disj [[3,4,12],[36,40,360],[6,10,15]]))) (.br 4 (.unit 3 [3,4,12] (.unit 6 [4,6,12] (.disj [[4,5,20],[36,40,360]]))) (.disj [[36,40,360],[2,3,6],[5,12,15,20]])))))) (.br 72 (.br 360 (.unit 40 [36,40,360] (.unit 90 [72,90,360] (.br 15 (.unit 20 [15,20,72,360] (.unit 9 [9,15,36,72,360] (.unit 45 [15,36,45,72,360] (.disj [[6,10,15],[8,15,18,360]])))) (.disj [[8,9,72],[20,36,45],[10,18,36,72,360],[2,3,6]])))) (.br 6 (.unit 8 [6,8,36,72] (.disj [[2,3,6],[6,9,18],[6,10,15],[20,36,45],[40,72,90]])) (.br 90 (.unit 40 [40,72,90] (.br 9 (.unit 8 [8,9,72] (.unit 10 [9,10,90] (.disj [[15,18,90],[20,36,45]]))) (.disj [[15,18,90],[20,36,45],[8,10,72,90]]))) (.disj [[8,9,72],[20,36,45],[15,36,40,72],[3,4,18,36]])))) (.br 45 (.unit 20 [20,36,45] (.br 5 (.unit 4 [4,5,36,45] (.br 9 (.unit 3 [3,5,9,45] (.unit 15 [5,9,15,45] (.disj [[6,9,18],[9,10,90]]))) (.disj [[36,40,360],[5,6,45,90],[2,3,10,15]]))) (.br 10 (.disj [[6,10,15],[8,10,40],[9,10,90],[3,4,18,36]]) (.disj [[36,40,360],[2,3,6],[15,18,90]])))) (.br 18 (.br 6 (.unit 9 [6,9,18] (.unit 4 [4,6,18,36] (.disj [[2,3,6],[6,10,15],[36,40,360]]))) (.br 15 (.unit 90 [15,18,90] (.disj [[36,40,360],[3,4,18,36],[5,15,18,20,36]])) (.disj [[36,40,360],[3,4,18,36],[9,10,90]]))) (.disj [[36,40,360],[2,3,6],[4,5,20],[9,10,90]]))))) (.br 90 (.br 10 (.unit 9 [9,10,90] (.br 15 (.unit 6 [6,10,15] (.unit 18 [15,18,90] (.unit 45 [10,15,45,90] (.disj [[8,10,40],[72,90,360],[2,3,10,15]])))) (.br 72 (.unit 40 [40,72,90] (.unit 360 [72,90,360] (.unit 8 [8,10,72,90] (.disj [[6,10,18,90],[3,4,12]])))) (.br 6 (.unit 18 [6,10,18,90] (.disj [[2,3,6],[4,6,12],[8,10,40]])) (.br 45 (.disj [[8,10,40],[12,20,45,90],[3,5,10,45,90]]) (.disj [[8,10,40],[3,4,12]])))))) (.br 72 (.unit 40 [40,72,90] (.unit 360 [72,90,360] (.disj [[8,9,72],[15,18,90],[2,3,6],[4,5,20]]))) (.br 45 (.br 5 (.unit 6 [5,6,45,90] (.disj [[4,5,20],[15,18,90],[40,45,360],[3,5,9,45]])) (.disj [[15,18,90],[40,45,360],[12,20,45,90],[2,3,6]])) (.disj [[15,18,90],[2,3,6],[4,5,20],[8,9,90,360]])))) (.br 6 (.br 4 (.unit 12 [4,6,12] (.disj [[2,3,6],[4,5,20],[6,9,18],[6,10,15],[40,45,360]])) (.br 9 (.unit 18 [6,9,18] (.disj [[2,3,6],[6,10,15],[8,9,72],[40,45,360]])) (.br 10 (.unit 15 [6,10,15] (.disj [[2,3,6],[8,10,40],[10,12,72,360]])) (.disj [[2,3,6],[40,45,360],[5,12,15,20]])))) (.br 40 (.br 360 (.unit 45 [40,45,360] (.br 12 (.unit 9 [9,12,40,360] (.unit 18 [12,18,40,360] (.disj [[3,4,12],[8,10,40]]))) (.disj [[8,10,40],[4,5,20],[2,3,9,18]]))) (.br 8 (.unit 10 [8,10,40] (.disj [[8,9,72],[5,8,20,40],[3,4,12]])) (.br 4 (.disj [[3,4,12],[4,5,20],[4,9,10,40,72]]) (.disj [[2,3,9,18],[5,12,15,20]])))) (.br 4 (.br 12 (.unit 3 [3,4,12] (.disj [[4,5,20],[4,9,12,18],[4,10,12,15]])) (.disj [[4,5,20],[8,9,72],[2,3,10,15]])) (.br 9 (.disj [[8,9,72],[2,3,9,18],[5,9,15,45]]) (.disj [[2,3,10,15],[5,8,20,45,360]])))))))))))

theorem cert_6_ok   : checkCert (subBox 6)   [] [] 1  cert_6   = true := by decide
theorem cert_12_ok  : checkCert (subBox 12)  [] [] 2  cert_12  = true := by decide
theorem cert_15_ok  : checkCert (subBox 15)  [] [] 3  cert_15  = true := by decide
theorem cert_20_ok  : checkCert (subBox 20)  [] [] 4  cert_20  = true := by decide
theorem cert_30_ok  : checkCert (subBox 30)  [] [] 5  cert_30  = true := by decide
theorem cert_36_ok  : checkCert (subBox 36)  [] [] 6  cert_36  = true := by decide
theorem cert_40_ok  : checkCert (subBox 40)  [] [] 7  cert_40  = true := by decide
theorem cert_45_ok  : checkCert (subBox 45)  [] [] 8  cert_45  = true := by decide
theorem cert_60_ok  : checkCert (subBox 60)  [] [] 9  cert_60  = true := by decide
theorem cert_90_ok  : checkCert (subBox 90)  [] [] 10 cert_90  = true := by decide
theorem cert_120_ok : checkCert (subBox 120) [] [] 11 cert_120 = true := by decide
theorem cert_180_ok : checkCert (subBox 180) [] [] 12 cert_180 = true := by decide
theorem cert_360_ok : checkCert (subBox 360) [] [] 13 cert_360 = true := by decide

theorem box432_nodup : box432.Nodup := nodupB_sound (by decide)

theorem omitted_ge_of_cutoff (e : Nat) {a : Nat} (ha : 0 < a) {A : List Nat}
    (hA : UnitFracFree A) :
    (box432.filter (fun x => x ≤ e && !memB (a * x) A)).length ≥
      (cutoffs.filter (· ≤ e)).length := by
  have hsub_eq : box432.filter (fun x => x ≤ e && !memB (a * x) A) =
      (subBox e).filter (fun x => !memB (a * x) A) := by
    simp [subBox, List.filter_filter, Bool.and_comm]
  rw [hsub_eq]
  have hmono : ∀ e1 e2, e1 ≤ e2 →
      ((subBox e1).filter (fun x => !memB (a * x) A)).length ≤
      ((subBox e2).filter (fun x => !memB (a * x) A)).length := by
    intro e1 e2 he
    refine nodup_length_le_of_subset ((box432_nodup.filter _).filter _) ?_
    intro x hx
    rw [List.mem_filter] at hx ⊢
    refine ⟨?_, hx.2⟩
    simp only [subBox, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1.1, Nat.le_trans hx.1.2 he⟩
  have step : ∀ k e0, e0 ≤ e → k ≤ ((subBox e0).filter (fun x => !memB (a * x) A)).length →
      k ≤ ((subBox e).filter (fun x => !memB (a * x) A)).length :=
    fun _ e0 he hk => Nat.le_trans hk (hmono e0 e he)
  by_cases h360 : 360 ≤ e
  · have : (cutoffs.filter (· ≤ e)).length ≤ 13 := by
      have := List.length_filter_le (· ≤ e) cutoffs; simpa [cutoffs] using this
    exact Nat.le_trans this (step 13 360 h360 (omitted_ge_of_cert cert_360_ok (box432_nodup.filter _) ha hA))
  · by_cases h180 : 180 ≤ e
    · have : (cutoffs.filter (· ≤ e)).length = 12 := by
        simp [cutoffs, h360, h180, show 120 ≤ e by omega, show 90 ≤ e by omega, show 60 ≤ e by omega,
          show 45 ≤ e by omega, show 40 ≤ e by omega, show 36 ≤ e by omega, show 30 ≤ e by omega,
          show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
      rw [this]; exact step 12 180 h180 (omitted_ge_of_cert cert_180_ok (box432_nodup.filter _) ha hA)
    · by_cases h120 : 120 ≤ e
      · have : (cutoffs.filter (· ≤ e)).length = 11 := by
          simp [cutoffs, h360, h180, h120, show 90 ≤ e by omega, show 60 ≤ e by omega,
            show 45 ≤ e by omega, show 40 ≤ e by omega, show 36 ≤ e by omega, show 30 ≤ e by omega,
            show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
        rw [this]; exact step 11 120 h120 (omitted_ge_of_cert cert_120_ok (box432_nodup.filter _) ha hA)
      · by_cases h90 : 90 ≤ e
        · have : (cutoffs.filter (· ≤ e)).length = 10 := by
            simp [cutoffs, h360, h180, h120, h90, show 60 ≤ e by omega,
              show 45 ≤ e by omega, show 40 ≤ e by omega, show 36 ≤ e by omega, show 30 ≤ e by omega,
              show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
          rw [this]; exact step 10 90 h90 (omitted_ge_of_cert cert_90_ok (box432_nodup.filter _) ha hA)
        · by_cases h60 : 60 ≤ e
          · have : (cutoffs.filter (· ≤ e)).length = 9 := by
              simp [cutoffs, h360, h180, h120, h90, h60,
                show 45 ≤ e by omega, show 40 ≤ e by omega, show 36 ≤ e by omega, show 30 ≤ e by omega,
                show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
            rw [this]; exact step 9 60 h60 (omitted_ge_of_cert cert_60_ok (box432_nodup.filter _) ha hA)
          · by_cases h45 : 45 ≤ e
            · have : (cutoffs.filter (· ≤ e)).length = 8 := by
                simp [cutoffs, h360, h180, h120, h90, h60, h45,
                  show 40 ≤ e by omega, show 36 ≤ e by omega, show 30 ≤ e by omega,
                  show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
              rw [this]; exact step 8 45 h45 (omitted_ge_of_cert cert_45_ok (box432_nodup.filter _) ha hA)
            · by_cases h40 : 40 ≤ e
              · have : (cutoffs.filter (· ≤ e)).length = 7 := by
                  simp [cutoffs, h360, h180, h120, h90, h60, h45, h40,
                    show 36 ≤ e by omega, show 30 ≤ e by omega,
                    show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
                rw [this]; exact step 7 40 h40 (omitted_ge_of_cert cert_40_ok (box432_nodup.filter _) ha hA)
              · by_cases h36 : 36 ≤ e
                · have : (cutoffs.filter (· ≤ e)).length = 6 := by
                    simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36,
                      show 30 ≤ e by omega, show 20 ≤ e by omega, show 15 ≤ e by omega,
                      show 12 ≤ e by omega, show 6 ≤ e by omega]
                  rw [this]; exact step 6 36 h36 (omitted_ge_of_cert cert_36_ok (box432_nodup.filter _) ha hA)
                · by_cases h30 : 30 ≤ e
                  · have : (cutoffs.filter (· ≤ e)).length = 5 := by
                      simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36, h30,
                        show 20 ≤ e by omega, show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
                    rw [this]; exact step 5 30 h30 (omitted_ge_of_cert cert_30_ok (box432_nodup.filter _) ha hA)
                  · by_cases h20 : 20 ≤ e
                    · have : (cutoffs.filter (· ≤ e)).length = 4 := by
                        simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36, h30, h20,
                          show 15 ≤ e by omega, show 12 ≤ e by omega, show 6 ≤ e by omega]
                      rw [this]; exact step 4 20 h20 (omitted_ge_of_cert cert_20_ok (box432_nodup.filter _) ha hA)
                    · by_cases h15 : 15 ≤ e
                      · have : (cutoffs.filter (· ≤ e)).length = 3 := by
                          simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36, h30, h20, h15,
                            show 12 ≤ e by omega, show 6 ≤ e by omega]
                        rw [this]; exact step 3 15 h15 (omitted_ge_of_cert cert_15_ok (box432_nodup.filter _) ha hA)
                      · by_cases h12 : 12 ≤ e
                        · have : (cutoffs.filter (· ≤ e)).length = 2 := by
                            simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36, h30, h20, h15, h12,
                              show 6 ≤ e by omega]
                          rw [this]; exact step 2 12 h12 (omitted_ge_of_cert cert_12_ok (box432_nodup.filter _) ha hA)
                        · by_cases h6 : 6 ≤ e
                          · have : (cutoffs.filter (· ≤ e)).length = 1 := by
                              simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36, h30, h20, h15, h12, h6]
                            rw [this]; exact step 1 6 h6 (omitted_ge_of_cert cert_6_ok (box432_nodup.filter _) ha hA)
                          · have : (cutoffs.filter (· ≤ e)).length = 0 := by
                              simp [cutoffs, h360, h180, h120, h90, h60, h45, h40, h36, h30, h20, h15, h12, h6]
                            rw [this]; exact Nat.zero_le _

/-! ## Section 5: Disjointness, p-adic valuations, and counting for `Box 4x3x2` -/

def valPAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n == 0 || n % p != 0 then 0 else 1 + valPAux p fuel (n / p)

def valP (p n : Nat) : Nat := valPAux p n n

theorem valPAux_eq_of_ge {p : Nat} (hp : 1 < p) : ∀ f1 f2 n, n ≤ f1 → n ≤ f2 →
    valPAux p f1 n = valPAux p f2 n
  | 0, _, n, h1, _ => by
    have hn : n = 0 := by omega
    subst hn; cases ‹Nat› <;> simp [valPAux]
  | _, 0, n, _, h2 => by
    have hn : n = 0 := by omega
    subst hn; cases ‹Nat› <;> simp [valPAux]
  | f1 + 1, f2 + 1, n, h1, h2 => by
    simp only [valPAux]
    by_cases hz : (n == 0 || n % p != 0) = true
    · simp only [hz, ↓reduceIte]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at hz
        · exact hpos
      have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp
      exact congrArg (1 + ·) (valPAux_eq_of_ge hp f1 f2 (n / p) (by omega) (by omega))

theorem valP_of_not_dvd {p n : Nat} (_hp : 1 < p) (hn : 0 < n) (hnd : n % p ≠ 0) :
    valP p n = 0 := by
  cases n with
  | zero => omega
  | succ k => simp [valP, valPAux, hnd]

theorem valP_mul_prime {p n : Nat} (hp : 1 < p) (hn : 0 < n) :
    valP p (p * n) = 1 + valP p n := by
  have hp0 : 0 < p := by omega
  have hpn_pos : 0 < p * n := Nat.mul_pos hp0 hn
  have hmod : (p * n) % p = 0 := Nat.mul_mod_right p n
  have hdiv : (p * n) / p = n := Nat.mul_div_cancel_left n hp0
  have hlt : n < p * n := by simpa [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp hn
  have hk_ex : ∃ k, p * n = k + 1 := ⟨p * n - 1, by omega⟩
  rcases hk_ex with ⟨k, hpn⟩
  have hcond : (k + 1 == 0 || (k + 1) % p != 0) = false := by
    rw [← hpn, hmod]; simp [Nat.ne_of_gt hpn_pos]
  calc valP p (p * n)
      = valPAux p (k + 1) (k + 1) := by simp only [valP, hpn]
    _ = if (k + 1 == 0 || (k + 1) % p != 0) then 0 else 1 + valPAux p k ((k + 1) / p) := rfl
    _ = 1 + valPAux p k ((k + 1) / p) := by rw [hcond]; simp
    _ = 1 + valPAux p k n := by rw [← hpn, hdiv]
    _ = 1 + valP p n := congrArg (1 + ·) (valPAux_eq_of_ge hp k n n (by omega) (Nat.le_refl n))

theorem valP_mul_coprime {p q n : Nat} (hp : 1 < p) (hn : 0 < n) (hq : 0 < q)
    (hcop : Nat.gcd p q = 1) :
    valP p (q * n) = valP p n := by
  suffices h : ∀ m, 0 < m → valP p (q * m) = valP p m from h n hn
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmod : m % p = 0
    · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · simp at hk; omega
        · exact hkp
      have hk_lt : k < m := by
        rw [hk]; exact (by simpa [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp hk_pos)
      have hqm : q * m = p * (q * k) := by rw [hk]; ac_rfl
      rw [hqm, valP_mul_prime hp (Nat.mul_pos hq hk_pos), ih k hk_lt hk_pos, hk, valP_mul_prime hp hk_pos]
    · have hnd_qm : (q * m) % p ≠ 0 := by
        intro h0
        have hpd : p ∣ q * m := Nat.dvd_of_mod_eq_zero h0
        have hpd_m : p ∣ m := Nat.Coprime.dvd_of_dvd_mul_left hcop hpd
        exact hmod (Nat.mod_eq_zero_of_dvd hpd_m)
      rw [valP_of_not_dvd hp (Nat.mul_pos hq hm) hnd_qm, valP_of_not_dvd hp hm hmod]

theorem valP_pow_mul {p n : Nat} (hp : 1 < p) (hn : 0 < n) : ∀ k : Nat,
    valP p (p ^ k * n) = k + valP p n
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ, show p ^ k * p * n = p * (p ^ k * n) by ac_rfl,
        valP_mul_prime hp (Nat.mul_pos (Nat.pow_pos (by omega)) hn),
        valP_pow_mul hp hn k]
    omega

theorem valP_prime_mul {p a b : Nat} (hprime : EuclidPrime p) (ha : 0 < a) (hb : 0 < b) :
    valP p (a * b) = valP p a + valP p b := by
  have hp : 1 < p := hprime.1
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hm : a % p = 0
    · rcases Nat.dvd_of_mod_eq_zero hm with ⟨a', ha'⟩
      have ha'_pos : 0 < a' := by
        rcases Nat.eq_zero_or_pos a' with rfl | hp'
        · simp at ha'; omega
        · exact hp'
      have ha'_lt : a' < a := by
        rw [ha']; exact (by simpa [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp ha'_pos)
      rw [ha', Nat.mul_assoc, valP_mul_prime hp (Nat.mul_pos ha'_pos hb),
          valP_mul_prime hp ha'_pos, ih a' ha'_lt ha'_pos]
      omega
    · have hnd : ¬ p ∣ a := fun hd => hm (Nat.mod_eq_zero_of_dvd hd)
      have hcop := euclidPrime_coprime_of_not_dvd hprime hnd
      rw [valP_mul_coprime hp hb ha hcop, valP_of_not_dvd hp ha hm, Nat.zero_add]

def isGood (a : Nat) : Bool :=
  0 < a && (valP 2 a % 4 == 0) && (valP 3 a % 3 == 0) && (valP 5 a % 2 == 0)

def goodList (X : Nat) : List Nat :=
  ((List.range X).map (· + 1)).filter isGood

theorem isGood_pos {a : Nat} (h : isGood a = true) : 0 < a := by
  simp only [isGood, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem box432_valP_lt : ∀ x ∈ box432, valP 2 x < 4 ∧ valP 3 x < 3 ∧ valP 5 x < 2 := by
  decide

theorem valP_box_mod_inj : ∀ x ∈ box432, ∀ y ∈ box432,
    valP 2 x = valP 2 y → valP 3 x = valP 3 y → valP 5 x = valP 5 y → x = y := by
  decide

theorem box432_pos : ∀ z ∈ box432, 0 < z := by decide

theorem box432_disjoint {a a' x x' : Nat}
    (ha : isGood a = true) (ha' : isGood a' = true)
    (hx : x ∈ box432) (hx' : x' ∈ box432)
    (heq : a * x = a' * x') :
    a = a' ∧ x = x' := by
  have ha_pos := isGood_pos ha
  have ha'_pos := isGood_pos ha'
  have hx_pos := box432_pos x hx
  have hx'_pos := box432_pos x' hx'
  simp only [isGood, Bool.and_eq_true, beq_iff_eq] at ha ha'
  have h2eq : valP 2 a + valP 2 x = valP 2 a' + valP 2 x' := by
    rw [← valP_prime_mul euclidPrime_2 ha_pos hx_pos, heq, valP_prime_mul euclidPrime_2 ha'_pos hx'_pos]
  have h3eq : valP 3 a + valP 3 x = valP 3 a' + valP 3 x' := by
    rw [← valP_prime_mul euclidPrime_3 ha_pos hx_pos, heq, valP_prime_mul euclidPrime_3 ha'_pos hx'_pos]
  have h5eq : valP 5 a + valP 5 x = valP 5 a' + valP 5 x' := by
    rw [← valP_prime_mul euclidPrime_5 ha_pos hx_pos, heq, valP_prime_mul euclidPrime_5 ha'_pos hx'_pos]
  have hb := box432_valP_lt x hx
  have hb' := box432_valP_lt x' hx'
  have hv2 : valP 2 x = valP 2 x' := by omega
  have hv3 : valP 3 x = valP 3 x' := by omega
  have hv5 : valP 5 x = valP 5 x' := by omega
  have hxx : x = x' := valP_box_mod_inj x hx x' hx' hv2 hv3 hv5
  subst hxx
  exact ⟨Nat.eq_of_mul_eq_mul_right hx_pos heq, rfl⟩

/-! ## Section 6: Counting good integers and proving `983/1170 < 16/19 < 232/273` -/

theorem sum_good_cutoffs_le_omitted (N : Nat) (A : List Nat) (hA : ValidSet N A) :
    A.length + (cutoffs.map (fun e => (goodList (N / e)).length)).sum ≤ N := by
  let allGood := goodList N
  let pairs := allGood.flatMap (fun a =>
    (box432.filter (fun x => a * x ≤ N && !memB (a * x) A)).map (fun x => a * x))
  have hallGood_nodup : allGood.Nodup :=
    (pairwise_map_inj List.nodup_range (fun _ _ h => by omega)).filter _
  have hpairs_sub : ∀ y ∈ pairs, y ∈ ((List.range N).map (· + 1)).filter (fun z => !memB z A) := by
    intro y hy
    rcases List.mem_flatMap.mp hy with ⟨a, ha_mem, hy2⟩
    rcases List.mem_map.mp hy2 with ⟨x, hx_f, rfl⟩
    rw [List.mem_filter] at hx_f
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx_f
    have ha_pos := isGood_pos (List.mem_filter.mp ha_mem).2
    have hx_pos := box432_pos x hx_f.1
    have hax_pos : 1 ≤ a * x := Nat.mul_pos ha_pos hx_pos
    refine List.mem_filter.mpr ⟨?_, by simp [hx_f.2]⟩
    exact List.mem_map.mpr ⟨a * x - 1, List.mem_range.mpr (by omega), by omega⟩
  have hpairs_nodup : pairs.Nodup :=
    nodup_flatMap_disj hallGood_nodup
      (fun a ha => nodup_map_mul (isGood_pos (List.mem_filter.mp ha).2) (box432_nodup.filter _))
      (fun a ha b hb hne y hy1 hy2 => by
        rcases List.mem_map.mp hy1 with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hy2 with ⟨x', hx', heq⟩
        have hd := box432_disjoint (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
          (List.mem_filter.mp hx).1 (List.mem_filter.mp hx').1 heq.symm
        exact hne hd.1)
  have hcomp_len : (((List.range N).map (· + 1)).filter (fun z => !memB z A)).length + A.length = N := by
    let U := (List.range N).map (· + 1)
    have hU_nd : U.Nodup := pairwise_map_inj List.nodup_range (fun _ _ h => by omega)
    have hA_in_U : ∀ x ∈ A, x ∈ U.filter (fun z => memB z A) := by
      intro x hx
      have hxb := hA.2.1 x hx
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩,
        memB_eq_true.mpr hx⟩
    have hU_in_A : ∀ x ∈ U.filter (fun z => memB z A), x ∈ A := by
      intro x hx; exact memB_eq_true.mp (List.mem_filter.mp hx).2
    have hlen_eq : (U.filter (fun z => memB z A)).length = A.length :=
      Nat.le_antisymm
        (nodup_length_le_of_subset (hU_nd.filter _) hU_in_A)
        (nodup_length_le_of_subset hA.1 hA_in_U)
    have hp := length_filter_part U (fun z => memB z A)
    have hU_len : U.length = N := by simp [U]
    change (U.filter (fun z => !memB z A)).length + A.length = N
    omega
  have hpairs_le : pairs.length ≤ N - A.length := by
    have := nodup_length_le_of_subset hpairs_nodup hpairs_sub; omega
  have hsum_eq : (cutoffs.map (fun e => (goodList (N / e)).length)).sum =
      (allGood.map (fun a => (cutoffs.filter (fun e => a * e ≤ N)).length)).sum := by
    have hswap : ∀ (es gs : List Nat) (p : Nat → Nat → Bool),
        (es.map (fun e => (gs.filter (fun a => p e a)).length)).sum =
        (gs.map (fun a => (es.filter (fun e => p e a)).length)).sum := by
      intro es gs p
      induction es with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
        have h0 : ∀ (l : List Nat), (l.map (fun _ => 0)).sum = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons _ t ih' => rw [List.map_cons, List.sum_cons, ih']
        exact (h0 gs).symm
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hstep : ∀ (l : List Nat),
            (l.filter (fun a => p e a)).length +
            (l.map (fun a => (es.filter (fun e' => p e' a)).length)).sum =
            (l.map (fun a => ((e :: es).filter (fun e' => p e' a)).length)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons g t ih' =>
            rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons]
            cases hpg : p e g <;> simp [List.length_cons] <;> omega
        exact hstep gs
    have hcongr : ∀ e ∈ cutoffs, (goodList (N / e)).length =
        (allGood.filter (fun a => decide (a * e ≤ N))).length := by
      intro e he
      have he_pos : 0 < e := (by decide : ∀ z ∈ cutoffs, 0 < z) e he
      have h1 : ∀ a ∈ goodList (N / e), a ∈ allGood.filter (fun a => decide (a * e ≤ N)) := by
        intro a ha
        rw [goodList, List.mem_filter] at ha
        rcases List.mem_map.mp ha.1 with ⟨i, hi, rfl⟩
        have hlt := List.mem_range.mp hi
        have hdiv_le : N / e ≤ N := Nat.div_le_self N e
        have hmul : (i + 1) * e ≤ N := (Nat.le_div_iff_mul_le he_pos).mp (by omega)
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_map.mpr
          ⟨i, List.mem_range.mpr (by omega), rfl⟩, ha.2⟩, decide_eq_true hmul⟩
      have h2 : ∀ a ∈ allGood.filter (fun a => decide (a * e ≤ N)), a ∈ goodList (N / e) := by
        intro a ha
        rw [List.mem_filter] at ha
        have ha_good := (List.mem_filter.mp ha.1).2
        have ha_pos := isGood_pos ha_good
        have hmul : a * e ≤ N := of_decide_eq_true ha.2
        have hle : a ≤ N / e := (Nat.le_div_iff_mul_le he_pos).mpr hmul
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩, ha_good⟩
      exact Nat.le_antisymm
        (nodup_length_le_of_subset ((pairwise_map_inj List.nodup_range (fun _ _ h => by omega)).filter _) h1)
        (nodup_length_le_of_subset (hallGood_nodup.filter _) h2)
    have hmap_eq : cutoffs.map (fun e => (goodList (N / e)).length) =
        cutoffs.map (fun e => (allGood.filter (fun a => decide (a * e ≤ N))).length) :=
      List.map_congr_left hcongr
    rw [hmap_eq]
    exact hswap cutoffs allGood (fun e a => decide (a * e ≤ N))
  have hlen_flat : pairs.length = (allGood.map (fun a =>
      (box432.filter (fun x => a * x ≤ N && !memB (a * x) A)).length)).sum := by
    change (allGood.flatMap _).length = _
    induction allGood with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]
  have hsum_le : ∀ (gs : List Nat), (∀ a ∈ gs, isGood a = true) →
      (gs.map (fun a => (cutoffs.filter (fun e => decide (a * e ≤ N))).length)).sum ≤
      (gs.map (fun a => (box432.filter (fun x => a * x ≤ N && !memB (a * x) A)).length)).sum := by
    intro gs hgd
    induction gs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha_pos := isGood_pos (hgd a (List.Mem.head as))
      have h1 : (cutoffs.filter (fun e => decide (a * e ≤ N))).length ≤
          (box432.filter (fun x => a * x ≤ N && !memB (a * x) A)).length := by
        have hfeq : cutoffs.filter (fun e => decide (a * e ≤ N)) = cutoffs.filter (· ≤ N / a) := by
          apply List.filter_congr; intro e _
          simp only [decide_eq_decide]
          constructor
          · intro h; exact (Nat.le_div_iff_mul_le ha_pos).mpr (by rwa [Nat.mul_comm])
          · intro h; rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le ha_pos).mp h
        have hbeq : box432.filter (fun x => a * x ≤ N && !memB (a * x) A) =
            box432.filter (fun x => x ≤ N / a && !memB (a * x) A) := by
          apply List.filter_congr; intro x _
          have : decide (a * x ≤ N) = decide (x ≤ N / a) := by
            simp only [decide_eq_decide]
            constructor
            · intro h; exact (Nat.le_div_iff_mul_le ha_pos).mpr (by rwa [Nat.mul_comm])
            · intro h; rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le ha_pos).mp h
          simp [this]
        rw [hfeq, hbeq]
        exact omitted_ge_of_cutoff (N / a) ha_pos hA.2.2
      exact Nat.add_le_add h1 (ih (fun b hb => hgd b (List.Mem.tail a hb)))
  have hbound := hsum_le allGood (fun a ha => (List.mem_filter.mp ha).2)
  omega

def cop30Residues : List Nat := [1, 7, 11, 13, 17, 19, 23, 29]

def geomTriples (U V W : Nat) : List (Nat × Nat × Nat) :=
  (List.range U).flatMap fun u =>
    (List.range V).flatMap fun v =>
      (List.range W).map fun w => (u, v, w)

def tripleMod (t : Nat × Nat × Nat) : Nat :=
  16 ^ t.1 * 27 ^ t.2.1 * 25 ^ t.2.2

theorem cop30_valP {r : Nat} (hr : r ∈ cop30Residues) (q : Nat) :
    valP 2 (30 * q + r) = 0 ∧ valP 3 (30 * q + r) = 0 ∧ valP 5 (30 * q + r) = 0 := by
  have hr_pos : 0 < r := (by decide : ∀ z ∈ cop30Residues, 0 < z) r hr
  have hr_nd : r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 :=
    (by decide : ∀ z ∈ cop30Residues, z % 2 ≠ 0 ∧ z % 3 ≠ 0 ∧ z % 5 ≠ 0) r hr
  refine ⟨valP_of_not_dvd (by decide) (by omega) (by omega),
          valP_of_not_dvd (by decide) (by omega) (by omega),
          valP_of_not_dvd (by decide) (by omega) (by omega)⟩

theorem valP_tripleMod_mul (u v w d : Nat) (hd : 0 < d)
    (h2d : valP 2 d = 0) (h3d : valP 3 d = 0) (h5d : valP 5 d = 0) :
    valP 2 (16 ^ u * 27 ^ v * 25 ^ w * d) = 4 * u ∧
    valP 3 (16 ^ u * 27 ^ v * 25 ^ w * d) = 3 * v ∧
    valP 5 (16 ^ u * 27 ^ v * 25 ^ w * d) = 2 * w := by
  have h16 : 16 ^ u = 2 ^ (4 * u) := by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  have h27 : 27 ^ v = 3 ^ (3 * v) := by rw [show (27 : Nat) = 3 ^ 3 by decide, ← Nat.pow_mul]
  have h25 : 25 ^ w = 5 ^ (2 * w) := by rw [show (25 : Nat) = 5 ^ 2 by decide, ← Nat.pow_mul]
  have hp2_pos : 0 < 2 ^ (4 * u) := Nat.pow_pos (by decide)
  have hp3_pos : 0 < 3 ^ (3 * v) := Nat.pow_pos (by decide)
  have hp5_pos : 0 < 5 ^ (2 * w) := Nat.pow_pos (by decide)
  have hnd : ∀ p q k, EuclidPrime p → 0 < q → ¬ p ∣ q → valP p (q ^ k) = 0 := by
    intro p q k hp hq hnpq
    apply valP_of_not_dvd hp.1 (Nat.pow_pos hq)
    intro h0; exact hnpq (euclidPrime_dvd_pow hp k (Nat.dvd_of_mod_eq_zero h0))
  rw [h16, h27, h25]
  refine ⟨?_, ?_, ?_⟩
  · rw [valP_prime_mul euclidPrime_2 (Nat.mul_pos (Nat.mul_pos hp2_pos hp3_pos) hp5_pos) hd,
        valP_prime_mul euclidPrime_2 (Nat.mul_pos hp2_pos hp3_pos) hp5_pos,
        valP_prime_mul euclidPrime_2 hp2_pos hp3_pos,
        hnd 2 3 (3 * v) euclidPrime_2 (by decide) (by decide),
        hnd 2 5 (2 * w) euclidPrime_2 (by decide) (by decide), h2d,
        show valP 2 (2 ^ (4 * u)) = 4 * u by
          have := valP_pow_mul (by decide : 1 < 2) (by decide : 0 < 1) (4 * u)
          simpa [valP, valPAux] using this]
    omega
  · rw [valP_prime_mul euclidPrime_3 (Nat.mul_pos (Nat.mul_pos hp2_pos hp3_pos) hp5_pos) hd,
        valP_prime_mul euclidPrime_3 (Nat.mul_pos hp2_pos hp3_pos) hp5_pos,
        valP_prime_mul euclidPrime_3 hp2_pos hp3_pos,
        hnd 3 2 (4 * u) euclidPrime_3 (by decide) (by decide),
        hnd 3 5 (2 * w) euclidPrime_3 (by decide) (by decide), h3d,
        show valP 3 (3 ^ (3 * v)) = 3 * v by
          have := valP_pow_mul (by decide : 1 < 3) (by decide : 0 < 1) (3 * v)
          simpa [valP, valPAux] using this]
    omega
  · rw [valP_prime_mul euclidPrime_5 (Nat.mul_pos (Nat.mul_pos hp2_pos hp3_pos) hp5_pos) hd,
        valP_prime_mul euclidPrime_5 (Nat.mul_pos hp2_pos hp3_pos) hp5_pos,
        valP_prime_mul euclidPrime_5 hp2_pos hp3_pos,
        hnd 5 2 (4 * u) euclidPrime_5 (by decide) (by decide),
        hnd 5 3 (3 * v) euclidPrime_5 (by decide) (by decide), h5d,
        show valP 5 (5 ^ (2 * w)) = 2 * w by
          have := valP_pow_mul (by decide : 1 < 5) (by decide : 0 < 1) (2 * w)
          simpa [valP, valPAux] using this]
    omega

theorem goodList_ge_geom (U V W X : Nat) :
    ((geomTriples U V W).map (fun t => 8 * (X / (30 * tripleMod t)))).sum ≤
    (goodList X).length := by
  let gen (t : Nat × Nat × Nat) : List Nat :=
    (List.range (X / (30 * tripleMod t))).flatMap fun q =>
      cop30Residues.map fun r => tripleMod t * (30 * q + r)
  let all := (geomTriples U V W).flatMap gen
  have hgen_sub : ∀ y ∈ all, y ∈ goodList X := by
    intro y hy
    rcases List.mem_flatMap.mp hy with ⟨⟨u, v, w⟩, _, hy2⟩
    rcases List.mem_flatMap.mp hy2 with ⟨q, hq, hy3⟩
    rcases List.mem_map.mp hy3 with ⟨r, hr, rfl⟩
    have hr_lt : r < 30 := (by decide : ∀ z ∈ cop30Residues, z < 30) r hr
    have hr_pos : 0 < r := (by decide : ∀ z ∈ cop30Residues, 0 < z) r hr
    have hq_lt : q < X / (30 * tripleMod (u, v, w)) := List.mem_range.mp hq
    have hd_pos : 0 < 30 * q + r := by omega
    have htm_pos : 0 < tripleMod (u, v, w) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        (Nat.pow_pos (by decide))
    have hle_X : tripleMod (u, v, w) * (30 * q + r) ≤ X := by
      have h1 : 30 * q + r ≤ 30 * (X / (30 * tripleMod (u, v, w))) := by omega
      have h2 : tripleMod (u, v, w) * (30 * (X / (30 * tripleMod (u, v, w)))) =
          (30 * tripleMod (u, v, w)) * (X / (30 * tripleMod (u, v, w))) := by ac_rfl
      exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (h2 ▸ Nat.mul_div_le X _)
    have hval_d := cop30_valP hr q
    have hval := valP_tripleMod_mul u v w (30 * q + r) hd_pos hval_d.1 hval_d.2.1 hval_d.2.2
    have hgood : isGood (tripleMod (u, v, w) * (30 * q + r)) = true := by
      simp only [isGood, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨Nat.mul_pos htm_pos hd_pos,
        by rw [show tripleMod (u,v,w) = 16^u * 27^v * 25^w by rfl, hval.1]; omega⟩,
        by rw [show tripleMod (u,v,w) = 16^u * 27^v * 25^w by rfl, hval.2.1]; omega⟩,
        by rw [show tripleMod (u,v,w) = 16^u * 27^v * 25^w by rfl, hval.2.2]; omega⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tripleMod (u, v, w) * (30 * q + r) - 1,
      List.mem_range.mpr (by have := Nat.mul_pos htm_pos hd_pos; omega),
      by have := Nat.mul_pos htm_pos hd_pos; omega⟩, hgood⟩
  have htriple_nodup : (geomTriples U V W).Nodup :=
    nodup_flatMap_disj List.nodup_range (fun u _ =>
      nodup_flatMap_disj List.nodup_range (fun v _ =>
        pairwise_map_inj List.nodup_range (fun _ _ h => by injection h with _ h2; injection h2))
      (fun v _ v' _ hne ⟨_, _, _⟩ hy1 hy2 => by
        rcases List.mem_map.mp hy1 with ⟨_, _, e1⟩
        rcases List.mem_map.mp hy2 with ⟨_, _, e2⟩
        injection e1 with _ e1'; injection e1' with ev1 _
        injection e2 with _ e2'; injection e2' with ev2 _
        exact hne (ev1.trans ev2.symm)))
      (fun u _ u' _ hne ⟨_, _, _⟩ hy1 hy2 => by
        rcases List.mem_flatMap.mp hy1 with ⟨_, _, hy1'⟩
        rcases List.mem_map.mp hy1' with ⟨_, _, e1⟩
        rcases List.mem_flatMap.mp hy2 with ⟨_, _, hy2'⟩
        rcases List.mem_map.mp hy2' with ⟨_, _, e2⟩
        injection e1 with eu1 _; injection e2 with eu2 _
        exact hne (eu1.trans eu2.symm))
  have hall_nodup : all.Nodup :=
    nodup_flatMap_disj htriple_nodup
      (fun ⟨u, v, w⟩ _ => by
        have htm_pos : 0 < tripleMod (u, v, w) :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
            (Nat.pow_pos (by decide))
        have hcop_nd : cop30Residues.Nodup := nodupB_sound (by decide)
        exact nodup_flatMap_disj List.nodup_range
          (fun _ _ => pairwise_map_inj hcop_nd
            (fun _ _ h => by have := Nat.eq_of_mul_eq_mul_left htm_pos h; omega))
          (fun q1 _ q2 _ hne y hy1 hy2 => by
            rcases List.mem_map.mp hy1 with ⟨r1, hr1, rfl⟩
            rcases List.mem_map.mp hy2 with ⟨r2, hr2, heq⟩
            have hd_eq := Nat.eq_of_mul_eq_mul_left htm_pos heq.symm
            have h1lt : r1 < 30 := (by decide : ∀ z ∈ cop30Residues, z < 30) r1 hr1
            have h2lt : r2 < 30 := (by decide : ∀ z ∈ cop30Residues, z < 30) r2 hr2
            exact hne (by omega)))
      (fun t1 _ t2 _ hne y hy1 hy2 => by
        rcases List.mem_flatMap.mp hy1 with ⟨q1, _, hy1'⟩
        rcases List.mem_map.mp hy1' with ⟨r1, hr1, rfl⟩
        rcases List.mem_flatMap.mp hy2 with ⟨q2, _, hy2'⟩
        rcases List.mem_map.mp hy2' with ⟨r2, hr2, heq⟩
        have hr1_pos : 0 < r1 := (by decide : ∀ z ∈ cop30Residues, 0 < z) r1 hr1
        have hr2_pos : 0 < r2 := (by decide : ∀ z ∈ cop30Residues, 0 < z) r2 hr2
        have hv1 := cop30_valP hr1 q1
        have hv2 := cop30_valP hr2 q2
        have hm1 := valP_tripleMod_mul t1.1 t1.2.1 t1.2.2 (30 * q1 + r1) (by omega) hv1.1 hv1.2.1 hv1.2.2
        have hm2 := valP_tripleMod_mul t2.1 t2.2.1 t2.2.2 (30 * q2 + r2) (by omega) hv2.1 hv2.2.1 hv2.2.2
        have heq' : 16 ^ t1.1 * 27 ^ t1.2.1 * 25 ^ t1.2.2 * (30 * q1 + r1) =
                    16 ^ t2.1 * 27 ^ t2.2.1 * 25 ^ t2.2.2 * (30 * q2 + r2) := heq.symm
        have h1eq : t1.1 = t2.1 := by have := congrArg (valP 2) heq'; rw [hm1.1, hm2.1] at this; omega
        have h2eq : t1.2.1 = t2.2.1 := by have := congrArg (valP 3) heq'; rw [hm1.2.1, hm2.2.1] at this; omega
        have h3eq : t1.2.2 = t2.2.2 := by have := congrArg (valP 5) heq'; rw [hm1.2.2, hm2.2.2] at this; omega
        apply hne; exact Prod.ext h1eq (Prod.ext h2eq h3eq))
  have hlen_all : all.length =
      ((geomTriples U V W).map (fun t => 8 * (X / (30 * tripleMod t)))).sum := by
    have hgen_len : ∀ t, (gen t).length = 8 * (X / (30 * tripleMod t)) := fun t => by
      have : ∀ (qs : List Nat),
          (qs.flatMap fun q => cop30Residues.map fun r => tripleMod t * (30 * q + r)).length =
          8 * qs.length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q qs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
          change 8 + 8 * qs.length = 8 * (qs.length + 1); omega
      simpa [gen, List.length_range] using this (List.range (X / (30 * tripleMod t)))
    change ((geomTriples U V W).flatMap gen).length = _
    induction (geomTriples U V W) with
    | nil => simp
    | cons t ts ih => simp [List.flatMap_cons, List.length_append, hgen_len t, ih]
  rw [← hlen_all]
  exact nodup_length_le_of_subset hall_nodup hgen_sub

def geomSumShift (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => b * (geomSumShift b n + 1)

theorem geomSumShift_closed (b : Nat) (hb : 1 ≤ b) : ∀ K : Nat,
    (b - 1) * geomSumShift b K = b * (b ^ K - 1)
  | 0 => by simp [geomSumShift]
  | k + 1 => by
    have ih := geomSumShift_closed b hb k
    have hpow : 1 ≤ b ^ k := Nat.pow_pos (by omega)
    simp only [geomSumShift, Nat.pow_succ]
    calc (b - 1) * (b * (geomSumShift b k + 1))
        = b * ((b - 1) * geomSumShift b k + (b - 1)) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add]; ac_rfl
      _ = b * (b * (b ^ k - 1) + (b - 1)) := by rw [ih]
      _ = b * (b * b ^ k - 1) := by
          congr 1
          have h1 : b * (b ^ k - 1) + b = b * b ^ k := by
            have : b * (b ^ k - 1) + b * 1 = b * ((b ^ k - 1) + 1) := (Nat.mul_add ..).symm
            rw [Nat.mul_one, Nat.sub_add_cancel hpow] at this
            exact this
          omega
      _ = b * (b ^ k * b - 1) := by rw [Nat.mul_comm b (b ^ k)]

def geomDen (U V W : Nat) : Nat := 16 ^ U * 27 ^ V * 25 ^ W
def geomNum (U V W : Nat) : Nat := geomSumShift 16 U * geomSumShift 27 V * geomSumShift 25 W

theorem geomNum_closed (U V W : Nat) :
    13 * geomNum U V W = 15 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) := by
  have h16 := geomSumShift_closed 16 (by decide) U
  have h27 := geomSumShift_closed 27 (by decide) V
  have h25 := geomSumShift_closed 25 (by decide) W
  have hmul : 9360 * geomNum U V W = 10800 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) := by
    calc 9360 * geomNum U V W
        = (15 * geomSumShift 16 U) * (26 * geomSumShift 27 V) * (24 * geomSumShift 25 W) := by
            simp only [geomNum]; ac_rfl
      _ = (16 * (16 ^ U - 1)) * (27 * (27 ^ V - 1)) * (25 * (25 ^ W - 1)) := by
            rw [h16, h27, h25]
      _ = (16 * 27 * 25) * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) := by ac_rfl
      _ = 10800 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) := by rw [show 16 * 27 * 25 = 10800 by decide]
  omega

theorem sum_range_pow_shift (b K : Nat) :
    ((List.range K).map (fun i => b ^ (K - i))).sum = geomSumShift b K := by
  induction K with
  | zero => simp [geomSumShift]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hshift : ((List.range k).map (fun i => b ^ (k + 1 - i))).sum =
        b * ((List.range k).map (fun i => b ^ (k - i))).sum := by
      have : ∀ (l : List Nat), (∀ i ∈ l, i ≤ k) →
          (l.map (fun i => b ^ (k + 1 - i))).sum = b * (l.map (fun i => b ^ (k - i))).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih' =>
          have ha := hl a (List.Mem.head as)
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          rw [show k + 1 - a = (k - a) + 1 by omega, Nat.pow_succ, Nat.mul_comm (b ^ (k - a)) b,
              ih' (fun x hx => hl x (List.Mem.tail a hx))]
      exact this (List.range k) (fun i hi => Nat.le_of_lt (List.mem_range.mp hi))
    rw [hshift, ih, show k + 1 - k = 1 by omega, Nat.pow_one]
    simp only [geomSumShift, Nat.mul_add, Nat.mul_one]

theorem geomTriples_sum_eq (U V W : Nat) :
    ((geomTriples U V W).map (fun t =>
      16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2))).sum = geomNum U V W := by
  have hflat_mul : ∀ (l : List Nat) (f : Nat → Nat) (c : Nat),
      (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro l f c; induction l with
    | nil => simp
    | cons _ _ ih => simp [Nat.mul_add, ih]
  have hflat_sum : ∀ {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat),
      ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
    intro α β xs f g; induction xs with
    | nil => simp
    | cons _ _ ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [geomTriples, hflat_sum, geomNum]
  have h1 : (List.range U).map (fun u =>
      (((List.range V).flatMap fun v => (List.range W).map fun w => (u, v, w)).map
        (fun t => 16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2))).sum) =
      (List.range U).map (fun u => (geomSumShift 27 V * geomSumShift 25 W) * 16 ^ (U - u)) := by
    apply List.map_congr_left; intro u _
    rw [hflat_sum]
    have h2 : (List.range V).map (fun v =>
        (((List.range W).map fun w => (u, v, w)).map
          (fun t => 16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2))).sum) =
        (List.range V).map (fun v => (16 ^ (U - u) * geomSumShift 25 W) * 27 ^ (V - v)) := by
      apply List.map_congr_left; intro v _
      have h3 : ((List.range W).map fun w => (u, v, w)).map
          (fun t => 16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2)) =
          (List.range W).map (fun w => (16 ^ (U - u) * 27 ^ (V - v)) * 25 ^ (W - w)) := by
        rw [List.map_map]; rfl
      rw [h3, hflat_mul, sum_range_pow_shift]; ac_rfl
    rw [h2, hflat_mul, sum_range_pow_shift]; ac_rfl
  rw [h1, hflat_mul, sum_range_pow_shift]; ac_rfl

theorem tripleMod_div_sum (U V W N e : Nat) (he : 0 < e) :
    geomDen U V W * 30 * e *
      ((goodList (N / e)).length + 8 * (geomTriples U V W).length) ≥
    8 * geomNum U V W * N := by
  have hgeom := goodList_ge_geom U V W (N / e)
  have hstep : geomDen U V W * 30 * e *
      (((geomTriples U V W).map (fun t => 8 * ((N / e) / (30 * tripleMod t)))).sum +
        8 * (geomTriples U V W).length) ≤
    geomDen U V W * 30 * e *
      ((goodList (N / e)).length + 8 * (geomTriples U V W).length) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hgeom _)
  refine Nat.le_trans ?_ hstep
  have hsingle : ∀ u v w, u < U → v < V → w < W →
      geomDen U V W * 30 * e * (8 * ((N / e) / (30 * tripleMod (u, v, w))) + 8) ≥
      8 * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) * N := by
    intro u v w hu hv hw
    let m := tripleMod (u, v, w)
    have hpow : geomDen U V W = m * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) := by
      simp only [geomDen, m, tripleMod]
      have h16 : 16 ^ U = 16 ^ u * 16 ^ (U - u) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hu)]
      have h27 : 27 ^ V = 27 ^ v * 27 ^ (V - v) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hv)]
      have h25 : 25 ^ W = 25 ^ w * 25 ^ (W - w) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hw)]
      rw [h16, h27, h25]; ac_rfl
    have hq_ge : (30 * m * e) * ((N / e) / (30 * m) + 1) ≥ N := by
      have hm_pos : 0 < 30 * m :=
        Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
          (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
      have hdiv_eq : (N / e) / (30 * m) = N / (30 * m * e) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm e (30 * m)]
      rw [hdiv_eq]
      have hmod := Nat.div_add_mod N (30 * m * e)
      have hlt := Nat.mod_lt N (Nat.mul_pos hm_pos he)
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hpow]
    calc 8 * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) * N
        ≤ 8 * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) *
            ((30 * m * e) * ((N / e) / (30 * m) + 1)) := Nat.mul_le_mul_left _ hq_ge
      _ = m * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) * 30 * e *
            (8 * ((N / e) / (30 * m)) + 8) := by
          have : 8 * ((30 * m * e) * ((N / e) / (30 * m) + 1)) =
              m * 30 * e * (8 * ((N / e) / (30 * m)) + 8) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add]; ac_rfl
          calc 8 * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) *
                ((30 * m * e) * ((N / e) / (30 * m) + 1))
              = (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) *
                (8 * ((30 * m * e) * ((N / e) / (30 * m) + 1))) := by ac_rfl
            _ = (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) *
                (m * 30 * e * (8 * ((N / e) / (30 * m)) + 8)) := by rw [this]
            _ = m * (16 ^ (U - u) * 27 ^ (V - v) * 25 ^ (W - w)) * 30 * e *
                (8 * ((N / e) / (30 * m)) + 8) := by ac_rfl
  have hsum_le : ∀ (ts : List (Nat × Nat × Nat)),
      (∀ t ∈ ts, t.1 < U ∧ t.2.1 < V ∧ t.2.2 < W) →
      geomDen U V W * 30 * e *
        ((ts.map (fun t => 8 * ((N / e) / (30 * tripleMod t)))).sum + 8 * ts.length) ≥
      8 * (ts.map (fun t => 16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2))).sum * N := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := hts t (List.Mem.head ts)
      have h1 := hsingle t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2
      have h2 := ih (fun t' ht' => hts t' (List.Mem.tail t ht'))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hl : geomDen U V W * 30 * e *
            (8 * ((N / e) / (30 * tripleMod t)) +
              (ts.map (fun t => 8 * ((N / e) / (30 * tripleMod t)))).sum +
              8 * (ts.length + 1)) =
          geomDen U V W * 30 * e * (8 * ((N / e) / (30 * tripleMod t)) + 8) +
          geomDen U V W * 30 * e *
            ((ts.map (fun t => 8 * ((N / e) / (30 * tripleMod t)))).sum + 8 * ts.length) := by
        rw [show 8 * (ts.length + 1) = 8 * ts.length + 8 by omega]
        rw [← Nat.mul_add]; congr 1; omega
      have hr : 8 * (16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2) +
            (ts.map (fun t => 16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2))).sum) * N =
          8 * (16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2)) * N +
          8 * (ts.map (fun t => 16 ^ (U - t.1) * 27 ^ (V - t.2.1) * 25 ^ (W - t.2.2))).sum * N := by
        rw [Nat.mul_add, Nat.add_mul]
      rw [hl, hr]
      exact Nat.add_le_add h1 h2
  have hts : ∀ t ∈ geomTriples U V W, t.1 < U ∧ t.2.1 < V ∧ t.2.2 < W := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨u, hu, ht2⟩
    rcases List.mem_flatMap.mp ht2 with ⟨v, hv, ht3⟩
    rcases List.mem_map.mp ht3 with ⟨w, hw, rfl⟩
    exact ⟨List.mem_range.mp hu, List.mem_range.mp hv, List.mem_range.mp hw⟩
  have hres := hsum_le (geomTriples U V W) hts
  rwa [geomTriples_sum_eq] at hres

/-- Master finite-`(U, V, W)` effective upper bound for `Box 4x3x2`. -/
theorem erdos301_master_bound (U V W : Nat) :
    ∃ C : Nat, ∀ (N : Nat) (A : List Nat), ValidSet N A →
      1170 * geomDen U V W * A.length ≤
        (1170 * geomDen U V W - 187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1))) * N + C := by
  let D := geomDen U V W
  let L := (geomTriples U V W).length
  let C0 := 10800 * D * (13 * 8 * L)
  refine ⟨13 * C0, fun N A hA => ?_⟩
  have hcut := sum_good_cutoffs_le_omitted N A hA
  have hterm : ∀ e ∈ cutoffs,
      8 * geomNum U V W * (360 / e) * N ≤
      geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L) := by
    intro e he
    have he_pos : 0 < e := (by decide : ∀ z ∈ cutoffs, 0 < z) e he
    have he_dvd : e * (360 / e) = 360 := (by decide : ∀ z ∈ cutoffs, z * (360 / z) = 360) e he
    have hbase := tripleMod_div_sum U V W N e he_pos
    have hmul := Nat.mul_le_mul_left (360 / e) hbase
    have hl : (360 / e) * (8 * geomNum U V W * N) = 8 * geomNum U V W * (360 / e) * N := by ac_rfl
    have hr : (360 / e) * (geomDen U V W * 30 * e * ((goodList (N / e)).length + 8 * L)) =
        geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L) := by
      calc (360 / e) * (geomDen U V W * 30 * e * ((goodList (N / e)).length + 8 * L))
          = geomDen U V W * 30 * (e * (360 / e)) * ((goodList (N / e)).length + 8 * L) := by ac_rfl
        _ = geomDen U V W * 30 * 360 * ((goodList (N / e)).length + 8 * L) := by rw [he_dvd]
        _ = geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L) := by
              rw [show geomDen U V W * 30 * 360 = geomDen U V W * 10800 by
                rw [Nat.mul_assoc, show 30 * 360 = 10800 by decide]]
    rw [hl, hr] at hmul; exact hmul
  have hsum_all : (cutoffs.map (fun e => 8 * geomNum U V W * (360 / e) * N)).sum ≤
      (cutoffs.map (fun e => geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L))).sum := by
    have : ∀ (es : List Nat), (∀ e ∈ es, e ∈ cutoffs) →
        (es.map (fun e => 8 * geomNum U V W * (360 / e) * N)).sum ≤
        (es.map (fun e => geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L))).sum := by
      intro es hes; induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hterm e (hes e (List.Mem.head es))) (ih (fun x hx => hes x (List.Mem.tail e hx)))
    exact this cutoffs (fun _ h => h)
  have hl_eval : (cutoffs.map (fun e => 8 * geomNum U V W * (360 / e) * N)).sum =
      1496 * geomNum U V W * N := by
    have h1 : ∀ (c : Nat), (cutoffs.map (fun e => c * (360 / e))).sum = 187 * c := by
      intro c
      simp only [cutoffs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change c * 60 + (c * 30 + (c * 24 + (c * 18 + (c * 12 + (c * 10 + (c * 9 + (c * 8 +
        (c * 6 + (c * 4 + (c * 3 + (c * 2 + (c * 1 + 0)))))))))))) = 187 * c
      omega
    have h2 : (cutoffs.map (fun e => 8 * geomNum U V W * (360 / e) * N)).sum =
        (cutoffs.map (fun e => (8 * geomNum U V W * N) * (360 / e))).sum := by
      congr 1; apply List.map_congr_left; intro e _; ac_rfl
    rw [h2, h1]; ac_rfl
  have hr_eval : (cutoffs.map (fun e => geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L))).sum =
      10800 * D * (cutoffs.map (fun e => (goodList (N / e)).length)).sum + C0 := by
    have hsum_add : ∀ (es : List Nat),
        (es.map (fun e => 10800 * D * ((goodList (N / e)).length + 8 * L))).sum =
        10800 * D * (es.map (fun e => (goodList (N / e)).length)).sum +
        es.length * (10800 * D * (8 * L)) := by
      intro es; induction es with
      | nil => simp
      | cons e es ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.add_mul, Nat.one_mul]
        rw [List.map_cons, List.sum_cons, Nat.mul_add]; omega
    have hcomm : cutoffs.map (fun e => geomDen U V W * 10800 * ((goodList (N / e)).length + 8 * L)) =
        cutoffs.map (fun e => 10800 * D * ((goodList (N / e)).length + 8 * L)) := by
      apply List.map_congr_left; intro e _; simp only [D]; ac_rfl
    rw [hcomm, hsum_add, show cutoffs.length = 13 by decide]
    simp only [C0]; ac_rfl
  rw [hl_eval, hr_eval] at hsum_all
  have homit : 10800 * D * (cutoffs.map (fun e => (goodList (N / e)).length)).sum ≤
      10800 * D * (N - A.length) := Nat.mul_le_mul_left _ (by omega)
  have hmain : 1496 * geomNum U V W * N ≤ 10800 * D * (N - A.length) + C0 :=
    Nat.le_trans hsum_all (Nat.add_le_add_right homit C0)
  have hA_le_N : A.length ≤ N := by omega
  have hmain' : 10800 * D * A.length + 1496 * geomNum U V W * N ≤ 10800 * D * N + C0 := by
    have : 10800 * D * A.length + 10800 * D * (N - A.length) = 10800 * D * N := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hA_le_N]
    omega
  have hclosed := geomNum_closed U V W
  have hscaled : 120 * (1170 * D * A.length) + 120 * (187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) ≤
      120 * (1170 * D * N) + 13 * C0 := by
    have hmul := Nat.mul_le_mul_left 13 hmain'
    have h1 : 13 * (10800 * D * A.length) = 120 * (1170 * D * A.length) := by
      calc 13 * (10800 * D * A.length) = (13 * 10800) * (D * A.length) := by ac_rfl
        _ = (120 * 1170) * (D * A.length) := by rw [show 13 * 10800 = 120 * 1170 by decide]
        _ = 120 * (1170 * D * A.length) := by ac_rfl
    have h2 : 13 * (1496 * geomNum U V W * N) =
        120 * (187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) := by
      calc 13 * (1496 * geomNum U V W * N)
          = 1496 * (13 * geomNum U V W) * N := by ac_rfl
        _ = 1496 * (15 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1))) * N := by rw [hclosed]
        _ = (1496 * 15) * (((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) := by ac_rfl
        _ = (120 * 187) * (((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) := by
              rw [show 1496 * 15 = 120 * 187 by decide]
        _ = 120 * (187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) := by ac_rfl
    have h3 : 13 * (10800 * D * N) = 120 * (1170 * D * N) := by
      calc 13 * (10800 * D * N) = (13 * 10800) * (D * N) := by ac_rfl
        _ = (120 * 1170) * (D * N) := by rw [show 13 * 10800 = 120 * 1170 by decide]
        _ = 120 * (1170 * D * N) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_add, h1, h2, h3] at hmul; exact hmul
  have hcoeff_le : 187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) ≤ 1170 * D := by
    have h1 : (16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1) ≤ D := by
      simp only [D, geomDen]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)
    omega
  have hC_le : 13 * C0 ≤ 120 * (13 * C0) := Nat.le_mul_of_pos_left _ (by decide)
  have h120 : 120 * (1170 * D * A.length) ≤
      120 * ((1170 * D - 187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1))) * N) + 120 * (13 * C0) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    have h1 : 120 * (1170 * D * A.length) +
        120 * (187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) ≤
        120 * (1170 * D * N) + 120 * (13 * C0) := Nat.le_trans hscaled (Nat.add_le_add_left hC_le _)
    have hle_mul : 120 * (187 * ((16 ^ U - 1) * (27 ^ V - 1) * (25 ^ W - 1)) * N) ≤
        120 * (1170 * D * N) := Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right N hcoeff_le)
    omega
  rw [← Nat.mul_add] at h120
  exact Nat.le_of_mul_le_mul_left h120 (by decide)

/-- Effective finite-N upper bound: 19 * |A| <= 16 * N + C
    (16/19 = 0.842105... < 232/273 = 0.849817 < 17/20 = 0.85 < 25/28 = 0.8929). -/
theorem erdos301_upper_lt_16_19 :
    ∃ C : Nat, ∀ (N : Nat) (A : List Nat), ValidSet N A →
      19 * A.length ≤ 16 * N + C := by
  rcases erdos301_master_bound 2 2 2 with ⟨C, hC⟩
  have hnum : 19 * (1170 * geomDen 2 2 2 - 187 * ((16 ^ 2 - 1) * (27 ^ 2 - 1) * (25 ^ 2 - 1))) ≤
      16 * (1170 * geomDen 2 2 2) := by
    simp only [geomDen]; omega
  refine ⟨C, fun N A hA => ?_⟩
  have h1 := Nat.mul_le_mul_left 19 (hC N A hA)
  have hD_pos : 0 < 1170 * geomDen 2 2 2 := by decide
  have hmul : (1170 * geomDen 2 2 2) * (19 * A.length) ≤
      (1170 * geomDen 2 2 2) * (16 * N + C) := by
    have hl : (1170 * geomDen 2 2 2) * (19 * A.length) =
        19 * (1170 * geomDen 2 2 2 * A.length) := by ac_rfl
    rw [hl]
    calc 19 * (1170 * geomDen 2 2 2 * A.length)
        ≤ 19 * (1170 * geomDen 2 2 2 - 187 * ((16 ^ 2 - 1) * (27 ^ 2 - 1) * (25 ^ 2 - 1))) * N + 19 * C := by
          rw [Nat.mul_add] at h1; simpa [Nat.mul_assoc] using h1
      _ ≤ 16 * (1170 * geomDen 2 2 2) * N + (1170 * geomDen 2 2 2) * C :=
          Nat.add_le_add (Nat.mul_le_mul_right N hnum)
            (Nat.mul_le_mul_right C (by decide : 19 ≤ 1170 * geomDen 2 2 2))
      _ = (1170 * geomDen 2 2 2) * (16 * N + C) := by rw [Nat.mul_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul hD_pos

/-- Asymptotic upper bound: f(N) <= (983/1170 + eps) * N for every rational eps > 0.
    983/1170 = 0.8401709401... < 16/19 < 232/273 < 17/20 < 25/28. -/
theorem erdos301_upper_bound_983_1170 (epsNum epsDen : Nat)
    (heps : 0 < epsNum) (hden : 0 < epsDen) :
    ∃ C : Nat, ∀ (N : Nat) (A : List Nat), ValidSet N A →
      1170 * epsDen * A.length ≤ (983 * epsDen + 1170 * epsNum) * N + C := by
  let K := 187 * 3 * epsDen + 1
  have h16K_gt : 187 * 3 * epsDen ≤ epsNum * 16 ^ K := by
    have hpow_ge : ∀ n : Nat, n < 16 ^ n := by
      intro n; induction n with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]; have : 1 ≤ 16 ^ k := Nat.pow_pos (by decide); omega
    have h1 : 187 * 3 * epsDen ≤ 16 ^ K := Nat.le_of_lt (by have := hpow_ge K; omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ heps)
  rcases erdos301_master_bound K K K with ⟨C, hC⟩
  let D := geomDen K K K
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have htail : D ≤ (16 ^ K - 1) * (27 ^ K - 1) * (25 ^ K - 1) +
      (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K) := by
    have ha : 1 ≤ 16 ^ K := Nat.pow_pos (by decide)
    have hb : 1 ≤ 27 ^ K := Nat.pow_pos (by decide)
    have hc : 1 ≤ 25 ^ K := Nat.pow_pos (by decide)
    have h1 : (16 ^ K - 1) * (27 ^ K - 1) + 16 ^ K + 27 ^ K ≥ 16 ^ K * 27 ^ K := by
      have hmul : ((16 ^ K - 1) + 1) * ((27 ^ K - 1) + 1) = 16 ^ K * 27 ^ K := by
        rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hmul; omega
    have h2 : (16 ^ K - 1) * (27 ^ K - 1) * (25 ^ K - 1) + (16 ^ K - 1) * (27 ^ K - 1) =
        (16 ^ K - 1) * (27 ^ K - 1) * 25 ^ K := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc]
    have h3 : (16 ^ K - 1) * (27 ^ K - 1) * 25 ^ K + (16 ^ K + 27 ^ K) * 25 ^ K ≥ D := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (25 ^ K) (by omega)
    have h4 : (16 ^ K - 1) * (27 ^ K - 1) ≤ 16 ^ K * 27 ^ K :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h5 : (16 ^ K + 27 ^ K) * 25 ^ K = 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K := Nat.add_mul ..
    omega
  have h16_27 : 16 ^ K * (16 ^ K * 27 ^ K) ≤ D := by
    simp only [D, geomDen]
    rw [show 16 ^ K * (16 ^ K * 27 ^ K) = 16 ^ K * 27 ^ K * 16 ^ K by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 16 ≤ 25) K)
  have h16_25 : 16 ^ K * (16 ^ K * 25 ^ K) ≤ D := by
    simp only [D, geomDen]
    rw [show 16 ^ K * (16 ^ K * 25 ^ K) = 16 ^ K * 16 ^ K * 25 ^ K by ac_rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 16 ≤ 27) K))
  have h27_25 : 16 ^ K * (27 ^ K * 25 ^ K) ≤ D := by
    simp only [D, geomDen]; exact Nat.le_of_eq (by ac_rfl)
  have hsum_tail : 16 ^ K * (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K) ≤ 3 * D := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have hcoeff : epsDen * (1170 * D - 187 * ((16 ^ K - 1) * (27 ^ K - 1) * (25 ^ K - 1))) ≤
      D * (983 * epsDen + 1170 * epsNum) := by
    have h16K_pos : 0 < 16 ^ K := Nat.pow_pos (by decide)
    have hmul : 16 ^ K * (epsDen * (1170 * D - 187 * ((16 ^ K - 1) * (27 ^ K - 1) * (25 ^ K - 1)))) ≤
        16 ^ K * (D * (983 * epsDen + 1170 * epsNum)) := by
      have h1 : 1170 * D - 187 * ((16 ^ K - 1) * (27 ^ K - 1) * (25 ^ K - 1)) ≤
          983 * D + 187 * (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K) := by
        have h187 := Nat.mul_le_mul_left 187 htail; rw [Nat.mul_add] at h187; omega
      have h2 := Nat.mul_le_mul_left (16 ^ K * epsDen) h1
      have hr : 16 ^ K * epsDen * (983 * D + 187 * (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K)) ≤
          16 ^ K * (D * (983 * epsDen + 1170 * epsNum)) := by
        rw [Nat.mul_add]
        have ha : 16 ^ K * epsDen * (983 * D) = 16 ^ K * (D * (983 * epsDen)) := by ac_rfl
        have hb : 16 ^ K * epsDen * (187 * (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K)) ≤
            16 ^ K * (D * (1170 * epsNum)) := by
          calc 16 ^ K * epsDen * (187 * (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K))
              = 187 * epsDen * (16 ^ K * (16 ^ K * 27 ^ K + 16 ^ K * 25 ^ K + 27 ^ K * 25 ^ K)) := by ac_rfl
            _ ≤ 187 * epsDen * (3 * D) := Nat.mul_le_mul_left _ hsum_tail
            _ = (187 * 3 * epsDen) * D := by ac_rfl
            _ ≤ (epsNum * 16 ^ K) * D := Nat.mul_le_mul_right D h16K_gt
            _ ≤ 16 ^ K * (D * (1170 * epsNum)) := by
                have : (epsNum * 16 ^ K) * D = 16 ^ K * (D * (1 * epsNum)) := by ac_rfl
                rw [this]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 1 ≤ 1170)))
        rw [ha, Nat.mul_add D, Nat.mul_add (16 ^ K)]; exact Nat.add_le_add_left hb _
      exact Nat.le_trans (by simpa [Nat.mul_assoc] using h2) hr
    exact Nat.le_of_mul_le_mul_left hmul h16K_pos
  refine ⟨C, fun N A hA => ?_⟩
  have h1 := Nat.mul_le_mul_left epsDen (hC N A hA)
  have hmul : D * (1170 * epsDen * A.length) ≤ D * ((983 * epsDen + 1170 * epsNum) * N + C) := by
    have hl : D * (1170 * epsDen * A.length) = epsDen * (1170 * D * A.length) := by ac_rfl
    rw [hl]
    calc epsDen * (1170 * D * A.length)
        ≤ epsDen * (1170 * D - 187 * ((16 ^ K - 1) * (27 ^ K - 1) * (25 ^ K - 1))) * N + epsDen * C := by
          rw [Nat.mul_add] at h1; simpa [Nat.mul_assoc] using h1
      _ ≤ D * (983 * epsDen + 1170 * epsNum) * N + D * C := by
          have heps_le_D : epsDen ≤ D := by
            have hpow : K < 16 ^ K := by
              clear h1 hcoeff hsum_tail h16_27 h16_25 h27_25 htail hD_pos h16K_gt hC
              induction K with
              | zero => decide
              | succ k ih =>
                rw [Nat.pow_succ]; have : 1 ≤ 16 ^ k := Nat.pow_pos (by decide); omega
            have h1' : epsDen ≤ 16 ^ K := by omega
            have h2' : 1 ≤ 27 ^ K * 25 ^ K := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
            calc epsDen ≤ 16 ^ K := h1'
              _ = 16 ^ K * 1 := (Nat.mul_one _).symm
              _ ≤ 16 ^ K * (27 ^ K * 25 ^ K) := Nat.mul_le_mul_left _ h2'
              _ = D := by simp only [D, geomDen]; ac_rfl
          exact Nat.add_le_add (Nat.mul_le_mul_right N hcoeff) (Nat.mul_le_mul_right C heps_le_D)
      _ = D * ((983 * epsDen + 1170 * epsNum) * N + C) := by
          rw [Nat.mul_assoc]; exact (Nat.mul_add D _ _).symm
  exact Nat.le_of_mul_le_mul_left hmul hD_pos

end Erdos301Box432
