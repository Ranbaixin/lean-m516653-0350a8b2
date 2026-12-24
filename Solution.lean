module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace MO516653

/-- One side of the rearranged equation. Exchanging the endpoints gives the other side. -/
def total (a b c : ℕ) : ℕ := a ^ c + c ^ b + b ^ c

/-- Numerator of the minimum quotient at endpoint distance at least two. -/
def envelopeNum (d : ℕ) : ℕ := (d + 2) ^ 2 + 8 * 2 ^ d

/-- Denominator of the minimum quotient at endpoint distance at least two. -/
def envelopeDen (d : ℕ) : ℕ := (d + 2) ^ 2 + 8

private theorem extendExponent (x m p q : ℕ) (hs : p * (x + 1) ^ m ≤ q * m * x ^ m) :
    ∀ k : ℕ, m ≤ k → k ≤ x → p * (x + 1) ^ k ≤ q * k * x ^ k := by
  intro k
  induction k with
  | zero =>
      intro hm hx
      have h : m = 0 := by omega
      simpa only [h] using hs
  | succ k ih =>
      intro hm hx
      by_cases h : m = k + 1
      · simpa only [h] using hs
      · have hk : k ≤ x := by omega
        have hf : k * (x + 1) ≤ (k + 1) * x := by
          rw [mul_add, mul_one, add_mul, one_mul]
          exact Nat.add_le_add_left hk _
        calc
          p * (x + 1) ^ (k + 1) = (p * (x + 1) ^ k) * (x + 1) := by
            simp only [pow_succ, mul_assoc]
          _ ≤ (q * k * x ^ k) * (x + 1) :=
            Nat.mul_le_mul_right _ (ih (by omega) hk)
          _ = q * (k * (x + 1)) * x ^ k := by ring
          _ ≤ q * ((k + 1) * x) * x ^ k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
          _ = q * (k + 1) * x ^ (k + 1) := by
            rw [pow_succ]
            ring

private theorem bernoulli (x k : ℕ) : (x + k) * x ^ k ≤ x * (x + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hf : (x + (k + 1)) * x ≤ (x + k) * (x + 1) := by
        calc
          (x + (k + 1)) * x = (x + k) * x + x := by ring
          _ ≤ (x + k) * x + (x + k) := Nat.add_le_add_left (by omega) _
          _ = (x + k) * (x + 1) := by ring
      calc
        (x + (k + 1)) * x ^ (k + 1) = ((x + (k + 1)) * x) * x ^ k := by
          rw [pow_succ]
          ring
        _ ≤ ((x + k) * (x + 1)) * x ^ k := Nat.mul_le_mul_right _ hf
        _ = ((x + k) * x ^ k) * (x + 1) := by ring
        _ ≤ (x * (x + 1) ^ k) * (x + 1) := Nat.mul_le_mul_right _ ih
        _ = x * (x + 1) ^ (k + 1) := by simp only [pow_succ, mul_assoc]

/-- The first two quotients on the ordered domain are isolated below 3/2. -/
theorem mo516653SharpGap (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a < c) :
    113 * (c ^ a + a ^ b + b ^ a) ≤ 81 * (a ^ c + c ^ b + b ^ c) ∧
      (113 * (c ^ a + a ^ b + b ^ a) = 81 * (a ^ c + c ^ b + b ^ c) ↔
        a = 3 ∧ b = 2 ∧ c = 4) ∧
      (2 * (a ^ c + c ^ b + b ^ c) ≤ 3 * (c ^ a + a ^ b + b ^ a) ↔
        (a = 3 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 2 ∧ c = 3)) := by
  by_cases he : (a = 3 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 2 ∧ c = 3)
  · rcases he with h | h
    · rcases h with ⟨rfl, rfl, rfl⟩
      decide
    · rcases h with ⟨rfl, rfl, rfl⟩
      decide
  · have hpow (x y : ℕ) (h : x ≤ y) (n : ℕ) : x ^ n ≤ y ^ n :=
      Nat.pow_le_pow_left h n
    have hexp (x : ℕ) (hx : 1 ≤ x) (m n : ℕ) (h : m ≤ n) : x ^ m ≤ x ^ n :=
      Nat.pow_le_pow_right hx h
    have hstep (y x : ℕ) (hy : 2 ≤ y) (hx : 3 ≤ x) (hyx : y ≤ x) :
        (x + 1) ^ y ≤ y * x ^ y := by
      have hl : 3 * (x + 1) ≤ 4 * x := by omega
      have hp : 9 * (x + 1) ^ 2 ≤ 16 * x ^ 2 := by
        simpa only [mul_pow, show (3 : ℕ) ^ 2 = 9 by decide,
          show (4 : ℕ) ^ 2 = 16 by decide] using hpow _ _ hl 2
      have hs : (x + 1) ^ 2 ≤ 2 * x ^ 2 := by omega
      simpa only [one_mul] using
        (extendExponent x 2 1 1 (by simpa only [one_mul] using hs) y hy hyx)
    have hprop (x n : ℕ) (hx : 2 ≤ x) (hn : x ≤ n) (h3 : 3 ≤ n)
        (hs : 8 * n ^ x ≤ 5 * x ^ n) :
        ∀ t : ℕ, n ≤ t → 8 * t ^ x ≤ 5 * x ^ t := by
      intro t
      induction t with
      | zero =>
          intro ht
          omega
      | succ t ih =>
          intro ht
          by_cases h : n = t + 1
          · simpa only [h] using hs
          · have hnt : n ≤ t := by omega
            calc
              8 * (t + 1) ^ x ≤ 8 * (x * t ^ x) :=
                Nat.mul_le_mul_left _ (hstep x t hx (by omega) (by omega))
              _ = x * (8 * t ^ x) := by ring
              _ ≤ x * (5 * x ^ t) := Nat.mul_le_mul_left _ (ih hnt)
              _ = 5 * x ^ (t + 1) := by
                rw [pow_succ]
                ring
    have hdouble (hab : a ≤ b) : 2 * a ^ b ≤ c ^ b := by
      have hm : a * (2 * a ^ b) ≤ a * c ^ b := by
        calc
          a * (2 * a ^ b) = (2 * a) * a ^ b := by ring
          _ ≤ (a + b) * a ^ b := Nat.mul_le_mul_right _ (by omega)
          _ ≤ a * (a + 1) ^ b := bernoulli a b
          _ ≤ a * c ^ b := Nat.mul_le_mul_left _ (hpow (a + 1) c (by omega) b)
      by_cases h : 2 * a ^ b ≤ c ^ b
      · exact h
      · have hlt : c ^ b < 2 * a ^ b := by omega
        exact ((not_lt_of_ge hm) (mul_lt_mul_of_pos_left hlt (show 0 < a by omega))).elim
    have hgain (d : ℕ) (hd : a + d ≤ c) : 2 ^ d * b ^ a ≤ b ^ c := by
      calc
        2 ^ d * b ^ a ≤ b ^ d * b ^ a := Nat.mul_le_mul_right _ (hpow 2 b hb d)
        _ = b ^ (a + d) := by
          rw [pow_add]
          ring
        _ ≤ b ^ c := hexp b (by omega) (a + d) c hd
    have hV : 2 * b ^ a ≤ b ^ c := by
      simpa only [pow_one] using hgain 1 (by omega)
    have htail (hc : 5 ≤ c) (hs : 8 * c ^ a ≤ 5 * a ^ c) :
        3 * (c ^ a + a ^ b + b ^ a) < 2 * (a ^ c + c ^ b + b ^ c) := by
      have hZ : 0 < b ^ a := pow_pos (show 0 < b by omega) a
      by_cases hab : a ≤ b
      · have hU := hdouble hab
        omega
      · have hU := hpow a c (Nat.le_of_lt hac) b
        have hY : 5 * a ^ b ≤ c ^ a := by
          calc
            5 * a ^ b ≤ 5 * c ^ b := Nat.mul_le_mul_left _ hU
            _ ≤ c * c ^ b := Nat.mul_le_mul_right _ hc
            _ = c ^ (b + 1) := by
              rw [pow_succ]
              ring
            _ ≤ c ^ a := hexp c (by omega) (b + 1) a (by omega)
        omega
    have hstrict : 3 * (c ^ a + a ^ b + b ^ a) < 2 * (a ^ c + c ^ b + b ^ c) := by
      by_cases ha4 : 4 ≤ a
      · have hl : 4 * (a + 1) ≤ 5 * a := by omega
        have hp : 256 * (a + 1) ^ 4 ≤ 625 * a ^ 4 := by
          simpa only [mul_pow, show (4 : ℕ) ^ 4 = 256 by decide,
            show (5 : ℕ) ^ 4 = 625 by decide] using hpow _ _ hl 4
        have hs : 8 * (a + 1) ^ a ≤ 5 * a ^ (a + 1) := by
          calc
            8 * (a + 1) ^ a ≤ 5 * a * a ^ a :=
              extendExponent a 4 8 5 (by omega) a ha4 (Nat.le_refl a)
            _ = 5 * a ^ (a + 1) := by
              rw [pow_succ]
              ring
        exact htail (by omega) (hprop a (a + 1) ha (by omega) (by omega) hs c (by omega))
      · by_cases ha2 : a = 2
        · subst a
          by_cases hc6 : 6 ≤ c
          · exact htail (by omega) (hprop 2 6 (by decide) (by decide) (by decide) (by decide) c hc6)
          · have hU := hdouble hb
            have hY : 4 ≤ 2 ^ b := by
              simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hexp 2 (by decide) 2 b hb
            have hZ : 4 ≤ b ^ 2 := by
              simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hpow 2 b hb 2
            by_cases hc3 : c = 3
            · subst c
              have hb3 : 3 ≤ b := by
                by_cases h : b = 2
                · exact (he (Or.inr ⟨rfl, h, rfl⟩)).elim
                · omega
              have hZ' : 9 ≤ b ^ 2 := by
                simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using hpow 3 b hb3 2
              change 3 * (9 + 2 ^ b + b ^ 2) < 2 * (8 + 3 ^ b + b ^ 3)
              omega
            · have hV' : 4 * b ^ 2 ≤ b ^ c := by
                simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hgain 2 (by omega)
              by_cases hc4 : c = 4
              · subst c
                change 3 * (16 + 2 ^ b + b ^ 2) < 2 * (16 + 4 ^ b + b ^ 4)
                omega
              · have hc5 : c = 5 := by omega
                subst c
                change 3 * (25 + 2 ^ b + b ^ 2) < 2 * (32 + 5 ^ b + b ^ 5)
                omega
        · have ha3 : a = 3 := by omega
          subst a
          by_cases hc5 : 5 ≤ c
          · exact htail hc5 (hprop 3 5 (by decide) (by decide) (by decide) (by decide) c hc5)
          · have hc4 : c = 4 := by omega
            subst c
            have hb3 : 3 ≤ b := by
              by_cases h : b = 2
              · exact (he (Or.inl ⟨rfl, h, rfl⟩)).elim
              · omega
            have hU := hdouble hb3
            have hY : 9 ≤ 3 ^ b := by
              simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using hexp 3 (by decide) 2 b hb
            have hZ : 27 ≤ b ^ 3 := by
              simpa only [show (3 : ℕ) ^ 3 = 27 by decide] using hpow 3 b hb3 3
            change 3 * (64 + 3 ^ b + b ^ 3) < 2 * (81 + 4 ^ b + b ^ 4)
            omega
    have hgap : 113 * (c ^ a + a ^ b + b ^ a) < 81 * (a ^ c + c ^ b + b ^ c) := by
      omega
    refine ⟨Nat.le_of_lt hgap, ?_, ?_⟩
    · exact ⟨fun h => (ne_of_lt hgap h).elim, fun h => (he (Or.inl h)).elim⟩
    · exact ⟨fun h => (not_le_of_gt hstrict h).elim, fun h => (he h).elim⟩

private theorem total_pos (a b c : ℕ) (ha : 2 ≤ a) : 0 < total a b c := by
  have h : 0 < a ^ c := Nat.pow_pos (by omega)
  unfold total
  omega

private theorem ordered_lt (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a < c) :
    total c b a < total a b c := by
  have h : 113 * total c b a ≤ 81 * total a b c := (mo516653SharpGap a b c ha hb hac).1
  have hp := total_pos c b a (by omega)
  omega

/-- The equation holds exactly on the diagonal, with no distinctness condition on b. -/
theorem equality_iff (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a ^ c + c ^ b + b ^ c = c ^ a + a ^ b + b ^ a ↔ a = c := by
  change total a b c = total c b a ↔ a = c
  constructor
  · intro h
    rcases lt_trichotomy a c with hac | hac | hca
    · exact (ne_of_gt (ordered_lt a b c ha hb hac) h).elim
    · exact hac
    · exact (ne_of_lt (ordered_lt c b a hc hb hca) h).elim
  · rintro rfl
    rfl

private theorem sortTotals (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hne : a ≠ c) :
    min (total a b c) (total c b a) = total (max a c) b (min a c) ∧
    max (total a b c) (total c b a) = total (min a c) b (max a c) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have ht := (ordered_lt a b c ha hb h).le
    rw [min_eq_right ht, max_eq_left ht, min_eq_left h.le, max_eq_right h.le]
    exact ⟨rfl, rfl⟩
  · have ht := (ordered_lt c b a hc hb h).le
    rw [min_eq_left ht, max_eq_right ht, min_eq_right h.le, max_eq_left h.le]
    exact ⟨rfl, rfl⟩

/-- The sharp symmetric relative gap, the two smallest values, and the full cutoff. -/
theorem symmetric_gap (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hne : a ≠ c) :
    let R := total a b c
    let L := total c b a
    let m := min R L
    let g := Nat.dist R L
    32 * m ≤ 81 * g ∧
      (32 * m = 81 * g ↔ min a c = 3 ∧ b = 2 ∧ max a c = 4) ∧
      (8 * m = 17 * g ↔ min a c = 2 ∧ b = 2 ∧ max a c = 3) ∧
      (2 * g ≤ m ↔ (min a c = 3 ∧ b = 2 ∧ max a c = 4) ∨
        (min a c = 2 ∧ b = 2 ∧ max a c = 3)) := by
  dsimp only
  rw [Nat.dist_eq_max_sub_min]
  obtain ⟨hm, hM⟩ := sortTotals a b c ha hb hc hne
  rw [hm, hM]
  generalize hx : min a c = x
  generalize hy : max a c = y
  have hxy : x < y := by omega
  have hx2 : 2 ≤ x := by omega
  have ht := ordered_lt x b y hx2 hb hxy
  have hs : 113 * total y b x ≤ 81 * total x b y ∧
      (113 * total y b x = 81 * total x b y ↔ x = 3 ∧ b = 2 ∧ y = 4) ∧
      (2 * total x b y ≤ 3 * total y b x ↔
        (x = 3 ∧ b = 2 ∧ y = 4) ∨ (x = 2 ∧ b = 2 ∧ y = 3)) :=
    mo516653SharpGap x b y hx2 hb hxy
  obtain ⟨hl, hfirst, hcut⟩ := hs
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← hfirst]
    omega
  · constructor
    · intro h
      rcases hcut.mp (by omega) with h₁ | h₂
      · have := hfirst.mpr h₁
        omega
      · exact h₂
    · rintro ⟨rfl, rfl, rfl⟩
      decide
  · rw [← hcut]
    omega

/-! ## Estimates when the endpoints are separated by several steps -/

/-- Increasing a base by one at least doubles its k-th power while the base is at most k. -/
private theorem baseGrowth (x d k : ℕ) (hx : 2 ≤ x) (hd : x + d ≤ k) :
    2 ^ d * x ^ k ≤ (x + d) ^ k := by
  induction d with
  | zero => simp
  | succ d ih =>
      have h : 2 * (x + d) ^ k ≤ (x + d + 1) ^ k := by
        apply Nat.le_of_mul_le_mul_left (c := x + d) _ (by omega)
        calc
          (x + d) * (2 * (x + d) ^ k) = (2 * (x + d)) * (x + d) ^ k := by ring
          _ ≤ (x + d + k) * (x + d) ^ k := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (x + d) * (x + d + 1) ^ k := bernoulli _ _
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      exact le_trans (Nat.mul_le_mul_left 2 (ih (by omega))) h

private theorem exponentGrowth (b a d : ℕ) (hb : 2 ≤ b) :
    2 ^ d * b ^ a ≤ b ^ (a + d) := by
  rw [pow_add, mul_comm (b ^ a)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb d)

/-- If b lies between the endpoints, first increase the base to b, then the exponent.
If b lies beyond both endpoints, the base steps alone suffice. -/
private theorem middleGrowth (a b d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    2 ^ d * a ^ b + 2 ^ d * b ^ a ≤ 2 * ((a + d) ^ b + b ^ (a + d)) := by
  have hb : 2 ≤ b := by omega
  have hv := exponentGrowth b a d hb
  by_cases h : a + d ≤ b
  · have hu := baseGrowth a d b ha h
    omega
  · have hy : 2 ^ d * a ^ b ≤ b ^ (a + d) := by
      calc
        2 ^ d * a ^ b = 2 ^ (a + d - b) * (2 ^ (b - a) * a ^ b) := by
          rw [← mul_assoc, ← pow_add, show a + d - b + (b - a) = d by omega]
        _ ≤ 2 ^ (a + d - b) * b ^ b := by
          apply Nat.mul_le_mul_left
          simpa only [Nat.add_sub_of_le hab] using baseGrowth a (b - a) b ha (by omega)
        _ ≤ b ^ (a + d) := by
          simpa only [Nat.add_sub_of_le (show b ≤ a + d by omega)] using
            exponentGrowth b b (a + d - b) hb
    omega

/-- Propagate a lower bound for a^(a+d) / (2^d (a+d)^a). -/
private theorem propagate (a p q n : ℕ)
    (hs : p * (2 ^ n * (a + n) ^ a) ≤ q * a ^ (a + n))
    (hstep : ∀ x : ℕ, a + n ≤ x → 2 * (x + 1) ^ a ≤ a * x ^ a)
    (d : ℕ) (hd : n ≤ d) :
    p * (2 ^ d * (a + d) ^ a) ≤ q * a ^ (a + d) := by
  induction d, hd using Nat.le_induction with
  | base => exact hs
  | succ d hd ih =>
      calc
        p * (2 ^ (d + 1) * (a + (d + 1)) ^ a) =
            p * (2 ^ d * (2 * (a + d + 1) ^ a)) := by rw [pow_succ, Nat.add_assoc a d 1, mul_assoc]
        _ ≤ p * (2 ^ d * (a * (a + d) ^ a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hstep (a + d) (by omega)))
        _ = p * (2 ^ d * (a + d) ^ a) * a := by ring
        _ ≤ q * a ^ (a + d) * a := Nat.mul_le_mul_right a ih
        _ = q * a ^ (a + (d + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_assoc]

private theorem largeEndpoint (a d : ℕ) (ha : 4 ≤ a) (hd : 2 ≤ d) :
    3 * (2 ^ d * (a + d) ^ a) ≤ 4 * a ^ (a + d) := by
  by_cases ha4 : a = 4
  · subst a
    apply propagate 4 3 4 2 (by decide) _ d hd
    intro x hx
    have ht := Nat.pow_le_pow_left (show 6 * (x + 1) ≤ 7 * x by omega) 4
    simp only [mul_pow, show (6 : ℕ) ^ 4 = 1296 by decide, show (7 : ℕ) ^ 4 = 2401 by decide] at ht
    omega
  · have ha5 : 5 ≤ a := by omega
    apply propagate a 3 4 0 (by simp only [pow_zero, one_mul, Nat.add_zero]; omega) _ d (by omega)
    intro x hx
    have ht := Nat.pow_le_pow_left (show 5 * (x + 1) ≤ 6 * x by omega) 5
    simp only [mul_pow, show (5 : ℕ) ^ 5 = 3125 by decide, show (6 : ℕ) ^ 5 = 7776 by decide] at ht
    simpa only [one_mul] using extendExponent x 5 2 1 (by omega) a ha5 (by omega)

private theorem threeEndpoint (d : ℕ) (hd : 3 ≤ d) :
    3 * (2 ^ d * (3 + d) ^ 3) ≤ 8 * 3 ^ (3 + d) := by
  by_cases h : d = 3
  · subst d
    decide
  · apply propagate 3 3 8 4 (by decide) _ d (by omega)
    intro x hx
    have ht := Nat.pow_le_pow_left (show 7 * (x + 1) ≤ 8 * x by omega) 3
    simp only [mul_pow, show (7 : ℕ) ^ 3 = 343 by decide, show (8 : ℕ) ^ 3 = 512 by decide] at ht
    omega

private theorem square_le_power (c : ℕ) (hc : 4 ≤ c) : c ^ 2 ≤ 2 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih =>
      have ht := Nat.pow_le_pow_left (show 4 * (c + 1) ≤ 5 * c by omega) 2
      simp only [mul_pow, show (4 : ℕ) ^ 2 = 16 by decide, show (5 : ℕ) ^ 2 = 25 by decide] at ht
      rw [pow_succ 2]
      omega

/-- With a = 2 and 3 ≤ b ≤ c, the term b^c alone covers the required bound. -/
private theorem fromDiagonal (b c : ℕ) (hb : 3 ≤ b) (hc : b ≤ c) :
    2 ^ c * (c ^ 2 + 2 ^ b + b ^ 2) ≤ 8 * b ^ c := by
  induction c, hc using Nat.le_induction with
  | base =>
      by_cases h : b = 3
      · subst b
        decide
      · have h4 : 4 ≤ b := by omega
        have hs := square_le_power b h4
        calc
          2 ^ b * (b ^ 2 + 2 ^ b + b ^ 2) ≤ 2 ^ b * (8 * 2 ^ b) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = 8 * 4 ^ b := by
            rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
            ring
          _ ≤ 8 * b ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 b)
  | succ c hc ih =>
      have h9 : 9 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      have hs : 2 * ((c + 1) ^ 2 + 2 ^ b + b ^ 2) ≤ 3 * (c ^ 2 + 2 ^ b + b ^ 2) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
        rw [hm]
        linarith only [h9, Nat.zero_le (2 ^ b), Nat.zero_le (m ^ 2)]
      calc
        2 ^ (c + 1) * ((c + 1) ^ 2 + 2 ^ b + b ^ 2) =
            2 ^ c * (2 * ((c + 1) ^ 2 + 2 ^ b + b ^ 2)) := by rw [pow_succ, mul_assoc]
        _ ≤ 2 ^ c * (3 * (c ^ 2 + 2 ^ b + b ^ 2)) := Nat.mul_le_mul_left _ hs
        _ = 3 * (2 ^ c * (c ^ 2 + 2 ^ b + b ^ 2)) := by ring
        _ ≤ b * (8 * b ^ c) := Nat.mul_le_mul hb ih
        _ = 8 * b ^ (c + 1) := by rw [pow_succ]; ring

private theorem two_case (b d : ℕ) (hb : 3 ≤ b) (hd : 2 ≤ d) :
    2 ^ d * total (2 + d) b 2 < 2 * total 2 b (2 + d) := by
  unfold total
  have hp : 0 < 2 ^ (2 + d) := Nat.pow_pos (by decide)
  by_cases h : 2 + d ≤ b
  · have hs := le_trans (square_le_power (2 + d) (by omega)) (Nat.pow_le_pow_right (by decide) h)
    have hx := Nat.mul_le_mul_left (2 ^ d) hs
    have hy := baseGrowth 2 d b (by decide) h
    have hz := exponentGrowth b 2 d (by omega)
    rw [mul_add, mul_add]
    omega
  · have ht := fromDiagonal b (2 + d) hb (by omega)
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide, mul_assoc] at ht
    omega

private theorem large_case (a b d : ℕ) (ha : 4 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) :
    2 ^ d * total (a + d) b a < 2 * total a b (a + d) := by
  unfold total
  rw [mul_add, mul_add]
  have hs := largeEndpoint a d ha hd
  have hp : 0 < a ^ (a + d) := Nat.pow_pos (by omega)
  by_cases h : a ≤ b
  · have hm := middleGrowth a b d (by omega) h
    omega
  · have hy : 2 * a ^ b ≤ (a + d) ^ a := by
      calc
        2 * a ^ b ≤ (a + d) * (a + d) ^ b :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) b)
        _ = (a + d) ^ (b + 1) := (pow_succ' _ _).symm
        _ ≤ (a + d) ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have ht := Nat.mul_le_mul_left (2 ^ d) hy
    rw [mul_left_comm] at ht
    have hu : 0 < (a + d) ^ b := Nat.pow_pos (by omega)
    have hz := exponentGrowth b a d hb
    omega

private theorem three_case (b d : ℕ) (hb : 2 ≤ b) (hd : 3 ≤ d) :
    11 * (2 ^ d * total (3 + d) b 3) < 32 * total 3 b (3 + d) := by
  unfold total
  rw [mul_add (2 ^ d), mul_add (2 ^ d)]
  have hs := threeEndpoint d hd
  have hp : 0 < 3 ^ (3 + d) := Nat.pow_pos (by decide)
  by_cases h : 3 ≤ b
  · have hm := middleGrowth 3 b d (by decide) h
    omega
  · have hy : 11 * 3 ^ b ≤ (3 + d) ^ 3 := by
      have h6 := Nat.pow_le_pow_left (show 6 ≤ 3 + d by omega) 3
      rw [show b = 2 by omega]
      exact le_trans (by decide) h6
    have ht := Nat.mul_le_mul_left (2 ^ d) hy
    rw [mul_left_comm] at ht
    have hu : 0 < (3 + d) ^ b := Nat.pow_pos (by omega)
    have hz := exponentGrowth b 3 d hb
    omega

private theorem three_five (b : ℕ) (hb : 2 ≤ b) :
    2 * total 5 b 3 < total 3 b 5 := by
  by_cases h : b = 2
  · subst b
    decide
  · have h3 : 3 ≤ b := by omega
    have hy : 2 * 3 ^ b ≤ 5 ^ b := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) n)
    have hz := exponentGrowth b 3 2 hb
    have h27 := Nat.pow_le_pow_left h3 3
    change 2 * (125 + 3 ^ b + b ^ 3) < 243 + 5 ^ b + b ^ 5
    change 2 * 3 ^ b ≤ 5 ^ b at hy
    change 4 * b ^ 3 ≤ b ^ 5 at hz
    change 27 ≤ b ^ 3 at h27
    omega

/-! ## Exact minimum at every fixed endpoint distance -/

private theorem envelopeUpper (d : ℕ) (hd : 3 ≤ d) :
    32 * envelopeNum d ≤ 11 * (2 ^ d * envelopeDen d) := by
  have hp : 8 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (by decide) hd
  have ht : 25 ≤ (d + 2) ^ 2 := Nat.pow_le_pow_left (show 5 ≤ d + 2 by omega) 2
  have hx := Nat.mul_le_mul_right ((d + 2) ^ 2) hp
  have hy := Nat.mul_le_mul_left (2 ^ d) ht
  unfold envelopeNum envelopeDen
  rw [mul_add (2 ^ d)]
  omega

private theorem except_minimizer (a b d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hne : ¬ (a = 2 ∧ b = 2)) :
    (d = 2 → 2 * total (a + d) b a < total a b (a + d)) ∧
    (3 ≤ d → 11 * (2 ^ d * total (a + d) b a) < 32 * total a b (a + d)) := by
  have h : a ≠ 3 → 2 ^ d * total (a + d) b a < 2 * total a b (a + d) := by
    intro h3
    by_cases h2 : a = 2
    · subst a
      exact two_case b d (by omega) hd
    · exact large_case a b d (by omega) hb hd
  constructor
  · rintro rfl
    by_cases h3 : a = 3
    · subst a
      exact three_five b hb
    · have ht := h h3
      rw [show (2 : ℕ) ^ 2 = 4 by decide] at ht
      omega
  · intro hd3
    by_cases h3 : a = 3
    · subst a
      exact three_case b d hb hd3
    · have hu := h h3
      omega

private theorem strict_distance (a b d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hne : ¬ (a = 2 ∧ b = 2)) :
    envelopeNum d * total (a + d) b a < envelopeDen d * total a b (a + d) := by
  obtain ⟨h2, h3⟩ := except_minimizer a b d ha hb hd hne
  by_cases hd2 : d = 2
  · subst d
    rw [show envelopeNum 2 = 48 by decide, show envelopeDen 2 = 24 by decide]
    have := h2 rfl
    omega
  · have hd3 : 3 ≤ d := by omega
    have ht := h3 hd3
    have hpos : 0 < envelopeDen d := by unfold envelopeDen; omega
    apply Nat.lt_of_mul_lt_mul_left (a := 32)
    calc
      32 * (envelopeNum d * total (a + d) b a) =
          (32 * envelopeNum d) * total (a + d) b a := by ring
      _ ≤ (11 * (2 ^ d * envelopeDen d)) * total (a + d) b a :=
        Nat.mul_le_mul_right _ (envelopeUpper d hd3)
      _ = envelopeDen d * (11 * (2 ^ d * total (a + d) b a)) := by ring
      _ < envelopeDen d * (32 * total a b (a + d)) := Nat.mul_lt_mul_of_pos_left ht hpos
      _ = 32 * (envelopeDen d * total a b (a + d)) := by ring

private theorem ordered_distance (a b d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) :
    envelopeNum d * total (a + d) b a ≤ envelopeDen d * total a b (a + d) ∧
      (envelopeNum d * total (a + d) b a = envelopeDen d * total a b (a + d) ↔
        a = 2 ∧ b = 2) := by
  by_cases he : a = 2 ∧ b = 2
  · rcases he with ⟨rfl, rfl⟩
    have hN : total 2 2 (2 + d) = envelopeNum d := by
      unfold total envelopeNum
      rw [pow_add]
      ring
    have hD : total (2 + d) 2 2 = envelopeDen d := by
      unfold total envelopeDen
      ring
    rw [hN, hD, mul_comm (envelopeNum d)]
    exact ⟨le_rfl, iff_of_true rfl ⟨rfl, rfl⟩⟩
  · have ht := strict_distance a b d ha hb hd he
    exact ⟨ht.le, iff_of_false (ne_of_lt ht) he⟩

/-- At every fixed distance d ≥ 2 the unique unordered extremizer has smaller endpoint
and middle variable both equal to 2. -/
theorem fixed_distance (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (hdis : Nat.dist a c = d) :
    let R := total a b c
    let L := total c b a
    envelopeNum d * min R L ≤ envelopeDen d * max R L ∧
      (envelopeNum d * min R L = envelopeDen d * max R L ↔ min a c = 2 ∧ b = 2) := by
  have hne : a ≠ c := by
    intro he
    rw [he, Nat.dist_self] at hdis
    omega
  obtain ⟨hm, hM⟩ := sortTotals a b c ha hb hc hne
  rw [Nat.dist_eq_max_sub_min] at hdis
  dsimp only
  rw [hm, hM, show max a c = min a c + d by omega]
  exact ordered_distance (min a c) b d (le_min ha hc) hb hd

/-! ## Best uniform exponential rates -/

/-- Beyond the small distances, even the exponential term of the numerator suffices. -/
private theorem envelopeGrowth (d : ℕ) (hd : 7 ≤ d) :
    7 ^ d * envelopeDen d ≤ 5 ^ d * envelopeNum d := by
  have h : 7 ^ d * envelopeDen d ≤ 5 ^ d * (8 * 2 ^ d) := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
        have hs : 7 * envelopeDen (d + 1) ≤ 10 * envelopeDen d := by
          unfold envelopeDen
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
          linarith only [Nat.zero_le k, Nat.zero_le (k ^ 2)]
        calc
          7 ^ (d + 1) * envelopeDen (d + 1) =
              7 ^ d * (7 * envelopeDen (d + 1)) := by rw [pow_succ, mul_assoc]
          _ ≤ 7 ^ d * (10 * envelopeDen d) := Nat.mul_le_mul_left _ hs
          _ = 10 * (7 ^ d * envelopeDen d) := by ring
          _ ≤ 10 * (5 ^ d * (8 * 2 ^ d)) := Nat.mul_le_mul_left 10 ih
          _ = 5 ^ (d + 1) * (8 * 2 ^ (d + 1)) := by rw [pow_succ, pow_succ 2]; ring
  exact le_trans h (Nat.mul_le_mul_left _ (by unfold envelopeNum; omega))

private theorem envelopeFourth (d : ℕ) (hd : 2 ≤ d) :
    41 ^ d * envelopeDen d ^ 4 ≤ 11 ^ d * envelopeNum d ^ 4 ∧
      (41 ^ d * envelopeDen d ^ 4 = 11 ^ d * envelopeNum d ^ 4 ↔ d = 4) := by
  by_cases hd7 : 7 ≤ d
  · have hs : 41 ^ d * envelopeDen d ^ 4 < 11 ^ d * envelopeNum d ^ 4 := by
      have ht := Nat.pow_lt_pow_left (show 41 * 5 ^ 4 < 11 * 7 ^ 4 by decide) (n := d) (by omega)
      have hp : 0 < envelopeDen d ^ 4 := Nat.pow_pos (by unfold envelopeDen; omega)
      apply Nat.lt_of_mul_lt_mul_left (a := (5 ^ d) ^ 4)
      calc
        (5 ^ d) ^ 4 * (41 ^ d * envelopeDen d ^ 4) =
            (41 * 5 ^ 4) ^ d * envelopeDen d ^ 4 := by
          rw [mul_pow, ← pow_mul 5, ← pow_mul 5, Nat.mul_comm d 4]
          ring
        _ < (11 * 7 ^ 4) ^ d * envelopeDen d ^ 4 := Nat.mul_lt_mul_of_pos_right ht hp
        _ = 11 ^ d * (7 ^ d * envelopeDen d) ^ 4 := by
          rw [mul_pow, mul_pow, ← pow_mul 7, ← pow_mul 7, Nat.mul_comm d 4]
          ring
        _ ≤ 11 ^ d * (5 ^ d * envelopeNum d) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (envelopeGrowth d hd7) _)
        _ = (5 ^ d) ^ 4 * (11 ^ d * envelopeNum d ^ 4) := by rw [mul_pow]; ring
    exact ⟨hs.le, iff_of_false (ne_of_lt hs) (by omega)⟩
  · have h : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem transferFourth (d N D m M : ℕ) (hD : 0 < D) (hm : 0 < m) (hb : N * m ≤ D * M)
    (hs : 41 ^ d * D ^ 4 ≤ 11 ^ d * N ^ 4) :
    41 ^ d * m ^ 4 ≤ 11 ^ d * M ^ 4 ∧
    (41 ^ d * m ^ 4 = 11 ^ d * M ^ 4 ↔ 41 ^ d * D ^ 4 = 11 ^ d * N ^ 4 ∧ N * m = D * M) := by
  have hx : D ^ 4 * (41 ^ d * m ^ 4) = 41 ^ d * D ^ 4 * m ^ 4 := by ring
  have hy : 11 ^ d * N ^ 4 * m ^ 4 = 11 ^ d * (N * m) ^ 4 := by rw [mul_pow, mul_assoc]
  have hz : D ^ 4 * (11 ^ d * M ^ 4) = 11 ^ d * (D * M) ^ 4 := by rw [mul_pow]; ring
  have h₁ := Nat.mul_le_mul_right (m ^ 4) hs
  have h₂ := Nat.mul_le_mul_left (11 ^ d) (Nat.pow_le_pow_left hb 4)
  have hp : 0 < D ^ 4 := Nat.pow_pos hD
  refine ⟨Nat.le_of_mul_le_mul_left (c := D ^ 4) (by omega) hp, ?_⟩
  constructor
  · intro h
    have he := congrArg (D ^ 4 * ·) h
    change D ^ 4 * (41 ^ d * m ^ 4) = D ^ 4 * (11 ^ d * M ^ 4) at he
    constructor
    · exact Nat.mul_right_cancel (Nat.pow_pos hm (n := 4)) (by omega)
    · apply (Nat.pow_left_inj (n := 4) (by decide)).mp
      exact Nat.mul_left_cancel (show 0 < 11 ^ d from Nat.pow_pos (by decide)) (by omega)
  · rintro ⟨he, hk⟩
    apply Nat.mul_left_cancel hp
    rw [hx, hz, he, hy, hk]

/-- The sharp uniform base is the fourth root of 41/11. Equality requires distance four. -/
theorem optimal_base (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hne : a ≠ c) :
    let d := Nat.dist a c
    let R := total a b c
    let L := total c b a
    41 ^ d * min R L ^ 4 ≤ 11 ^ d * max R L ^ 4 ∧
      (41 ^ d * min R L ^ 4 = 11 ^ d * max R L ^ 4 ↔ min a c = 2 ∧ b = 2 ∧ max a c = 6) := by
  dsimp only
  have hm : 0 < min (total a b c) (total c b a) := lt_min (total_pos a b c ha) (total_pos c b a hc)
  by_cases hd : Nat.dist a c = 1
  · have hs := (symmetric_gap a b c ha hb hc hne).1
    rw [Nat.dist_eq_max_sub_min] at hs
    have ht : 113 * min (total a b c) (total c b a) ≤ 81 * max (total a b c) (total c b a) := by omega
    rw [hd]
    obtain ⟨hle, heq⟩ := transferFourth 1 113 81 _ _ (by decide) hm ht (by decide)
    refine ⟨hle, ?_⟩
    rw [heq]
    rw [Nat.dist_eq_max_sub_min] at hd
    omega
  · have hdist : 2 ≤ Nat.dist a c := by have := Nat.dist_pos_of_ne hne; omega
    obtain ⟨h, he⟩ := fixed_distance a b c _ ha hb hc hdist rfl
    obtain ⟨hs, he₀⟩ := envelopeFourth _ hdist
    obtain ⟨hle, heq⟩ := transferFourth _ _ _ _ _ (by unfold envelopeDen; omega) hm h hs
    refine ⟨hle, ?_⟩
    rw [heq, he₀, he, Nat.dist_eq_max_sub_min]
    omega

private theorem envelopeCompare (d : ℕ) (hd : 2 ≤ d) (hne : ¬ (d = 3 ∨ d = 4)) :
    113 ^ d * envelopeDen d < 81 ^ d * envelopeNum d := by
  by_cases hd7 : 7 ≤ d
  · have ht := Nat.pow_lt_pow_left (show 113 * 5 < 81 * 7 by decide) (n := d) (by omega)
    have hp : 0 < envelopeDen d := by unfold envelopeDen; omega
    apply Nat.lt_of_mul_lt_mul_left (a := 5 ^ d)
    calc
      5 ^ d * (113 ^ d * envelopeDen d) = (113 * 5) ^ d * envelopeDen d := by rw [mul_pow]; ring
      _ < (81 * 7) ^ d * envelopeDen d := Nat.mul_lt_mul_of_pos_right ht hp
      _ = 81 ^ d * (7 ^ d * envelopeDen d) := by rw [mul_pow, mul_assoc]
      _ ≤ 81 ^ d * (5 ^ d * envelopeNum d) := Nat.mul_le_mul_left _ (envelopeGrowth d hd7)
      _ = 5 ^ d * (81 ^ d * envelopeNum d) := by ring
  · have h : d = 2 ∨ d = 5 ∨ d = 6 := by omega
    rcases h with rfl | rfl | rfl <;> decide

private theorem ordered_compare (a b d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 1 ≤ d) :
    (113 ^ d * total (a + d) b a ≤ 81 ^ d * total a b (a + d) ↔
      ¬ (a = 2 ∧ b = 2 ∧ (d = 3 ∨ d = 4))) ∧
    (113 ^ d * total (a + d) b a = 81 ^ d * total a b (a + d) ↔ a = 3 ∧ b = 2 ∧ d = 1) := by
  by_cases hd1 : d = 1
  · subst d
    obtain ⟨h, he, _⟩ := mo516653SharpGap a b (a + 1) ha hb (by omega)
    rw [pow_one, pow_one]
    refine ⟨iff_of_true h (by omega), ?_⟩
    unfold total
    rw [he]
    omega
  · have hd2 : 2 ≤ d := by omega
    by_cases hex : d = 3 ∨ d = 4
    · by_cases h22 : a = 2 ∧ b = 2
      · rcases h22 with ⟨rfl, rfl⟩
        rcases hex with rfl | rfl <;> decide
      · have ht := (except_minimizer a b d ha hb hd2 h22).2 (by omega)
        have hs : 113 ^ d * total (a + d) b a < 81 ^ d * total a b (a + d) := by
          rcases hex with rfl | rfl <;> norm_num at ht ⊢ <;> omega
        exact ⟨iff_of_true hs.le (by omega), iff_of_false (ne_of_lt hs) (by omega)⟩
    · have hm := total_pos (a + d) b a (by omega)
      have he := envelopeCompare d hd2 hex
      have h := (ordered_distance a b d ha hb hd2).1
      have hs : 113 ^ d * total (a + d) b a < 81 ^ d * total a b (a + d) := by
        apply Nat.lt_of_mul_lt_mul_left (a := envelopeDen d)
        calc
          envelopeDen d * (113 ^ d * total (a + d) b a) =
              113 ^ d * envelopeDen d * total (a + d) b a := by ring
          _ < 81 ^ d * envelopeNum d * total (a + d) b a := Nat.mul_lt_mul_of_pos_right he hm
          _ = 81 ^ d * (envelopeNum d * total (a + d) b a) := by ring
          _ ≤ 81 ^ d * (envelopeDen d * total a b (a + d)) := Nat.mul_le_mul_left _ h
          _ = envelopeDen d * (81 ^ d * total a b (a + d)) := by ring
      exact ⟨iff_of_true hs.le (by omega), iff_of_false (ne_of_lt hs) (by omega)⟩

/-- The sharp base 113/81 on pairwise distinct inputs works on the full domain
except for two triples and their endpoint reversals. -/
theorem distinct_base (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hne : a ≠ c) :
    let d := Nat.dist a c
    let R := total a b c
    let L := total c b a
    (113 ^ d * min R L ≤ 81 ^ d * max R L ↔
      ¬ (min a c = 2 ∧ b = 2 ∧ (d = 3 ∨ d = 4))) ∧
    (113 ^ d * min R L = 81 ^ d * max R L ↔ min a c = 3 ∧ b = 2 ∧ max a c = 4) := by
  dsimp only
  obtain ⟨hm, hM⟩ := sortTotals a b c ha hb hc hne
  have hd : 1 ≤ Nat.dist a c := Nat.dist_pos_of_ne hne
  have he : max a c = min a c + Nat.dist a c := by rw [Nat.dist_eq_max_sub_min]; omega
  obtain ⟨h, hh⟩ := ordered_compare (min a c) b _ (le_min ha hc) hb hd
  rw [hm, hM, he, h, hh]
  omega

/-! ## Fixed modular tests -/

private theorem eventual_period (x m : ℕ) (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ∀ i : ℕ, m ≤ i → ∀ q : ℕ, x ^ (i + k * q) ≡ x ^ i [MOD m] := by
  let f : Fin (m + 1) → Fin m := fun i => ⟨x ^ i.val % m, Nat.mod_lt _ hm⟩
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hval : x ^ u.val ≡ x ^ v.val [MOD m] := congrArg Fin.val he
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have h : ∃ i j : ℕ, i < j ∧ j ≤ m ∧ x ^ j ≡ x ^ i [MOD m] := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, by omega, hval.symm⟩
    · exact ⟨_, _, h, by omega, hval⟩
  obtain ⟨s, t, hst, ht, heq⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst.le
  have hstep (j : ℕ) (hj : m ≤ j) : x ^ (j + k) ≡ x ^ j [MOD m] := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ j by omega)
    rw [show s + r + k = s + k + r by omega, pow_add x (s + k), pow_add x s r]
    exact heq.mul_right _
  refine ⟨k, by omega, by omega, ?_⟩
  intro i hi q
  induction q with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.ModEq.refl _
  | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hstep _ (by omega)).trans ih

/-- For any distance, all moduli through N fail simultaneously on a rectangular set
of pairs of positive multiples of N!. The third variable can be arbitrary and positive. -/
theorem common_multiples (N a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfa : N.factorial ∣ a) (hfb : N.factorial ∣ b) :
    ∀ m : ℕ, 0 < m → m ≤ N → total a b c ≡ total c b a [MOD m] := by
  intro m hm hN
  obtain ⟨k, hk, hkm, hshift⟩ := eventual_period c m hm
  have hdiv := Nat.dvd_factorial hk (hkm.trans hN)
  have hdm := Nat.dvd_factorial hm hN
  have hma := hdm.trans hfa
  have hmb := hdm.trans hfb
  have hpow : c ^ b ≡ c ^ a [MOD m] := by
    obtain ⟨i, hi⟩ := hdiv.trans hfa
    obtain ⟨j, hj⟩ := hdiv.trans hfb
    have hu := hshift a (Nat.le_of_dvd ha hma) j
    have hv := hshift b (Nat.le_of_dvd hb hmb) i
    rw [← hj] at hu
    rw [← hi, Nat.add_comm b a] at hv
    exact hv.symm.trans hu
  have ha0 := Nat.modEq_zero_iff_dvd.mpr hma
  have hb0 := Nat.modEq_zero_iff_dvd.mpr hmb
  have h1 := ((ha0.pow c).add hpow).add (hb0.pow c)
  have h2 := ((Nat.ModEq.refl (n := m) (c ^ a)).add (ha0.pow b)).add (hb0.pow a)
  simp only [zero_pow ha.ne', zero_pow hb.ne', zero_pow hc.ne', zero_add, add_zero] at h1 h2
  exact h1.trans h2.symm

/-- Even after fixing the endpoint distance and the strict order b < a < c, the
modular equalities can all hold simultaneously while the actual sums differ. -/
theorem fixed_distance_congruences (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    let b := N.factorial
    let a := 2 * b
    let c := a + d
    2 ≤ b ∧ b < a ∧ a < c ∧ total a b c ≠ total c b a ∧
      ∀ m : ℕ, 0 < m → m ≤ N → total a b c ≡ total c b a [MOD m] := by
  dsimp only
  have hh := Nat.self_le_factorial N
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro he
    have ht := (equality_iff (2 * N.factorial) N.factorial (2 * N.factorial + d)
      (by omega) (by omega) (by omega)).mp he
    omega
  · exact common_multiples N _ _ _ (by omega) (by omega) (by omega) (by simp) (dvd_refl _)

private theorem unit_pow (p m N : ℕ) (hm : 0 < m) (hN : m ≤ N) (hp : p.Coprime m) :
    p ^ N.factorial ≡ 1 [MOD m] := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr hm) ((Nat.totient_le m).trans hN)
  rw [hk, pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hp).pow k

private theorem prime_pow (p m N : ℕ) (hp : p.Prime) (hm : 0 < m) (hN : m ≤ N)
    (hne : ¬ p ^ 2 ∣ m) : p ^ (N.factorial + 1) ≡ p [MOD m] := by
  rw [pow_succ']
  by_cases h : p ∣ m
  · obtain ⟨k, rfl⟩ := h
    have hk : 0 < k := Nat.pos_of_mul_pos_left hm
    have hkN := (Nat.le_of_dvd hm (dvd_mul_left k p)).trans hN
    have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun ht => by
      apply hne
      rw [pow_two]
      exact Nat.mul_dvd_mul_left _ ht
    simpa only [mul_one] using (unit_pow p k N hk hkN hcop).mul_left' p
  · simpa only [mul_one] using (unit_pow p m N hm hN (hp.coprime_iff_not_dvd.mpr h)).mul_left p

/-- Fix both endpoints at 2,3 and take b = N! + 1. Exactly the moduli divisible
by 4 or 9 detect the mismatch among the positive moduli at most N. -/
theorem fixed_endpoints_moduli (N m : ℕ) (hN : 3 ≤ N) (hm : 0 < m) (hle : m ≤ N) :
    let b := N.factorial + 1
    3 < b ∧ (total 2 b 3 ≡ total 3 b 2 [MOD m] ↔ ¬ 4 ∣ m ∧ ¬ 9 ∣ m) := by
  let b := N.factorial + 1
  have hb : 3 < b := by unfold b; have := Nat.self_le_factorial N; omega
  have hb1 : b ≡ 1 [MOD m] := by
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial hm hle)).add (Nat.ModEq.refl 1)
  have hc : b ^ 3 ≡ b ^ 2 [MOD m] := by
    have h3 := hb1.pow 3
    have h2 := hb1.pow 2
    rw [one_pow] at h3 h2
    exact h3.trans h2.symm
  refine ⟨hb, ?_⟩
  change 8 + 3 ^ b + b ^ 3 ≡ 9 + 2 ^ b + b ^ 2 [MOD m] ↔ _
  constructor
  · intro he
    have hs : 8 + 3 ^ b ≡ 9 + 2 ^ b [MOD m] := Nat.ModEq.add_right_cancel hc he
    constructor
    · intro h4
      have hn := (Nat.le_of_dvd hm h4).trans hle
      have h3 : 3 ^ b ≡ 3 [MOD 4] := prime_pow _ _ _ Nat.prime_three (by decide) hn (by decide)
      have h2 : 2 ^ b ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (show 2 ≤ b by omega))
      have hbad : 8 + 3 ≡ 9 + 0 [MOD 4] := ((Nat.ModEq.refl 8).add h3.symm).trans
        ((hs.of_dvd h4).trans ((Nat.ModEq.refl 9).add h2))
      exact (by decide : ¬ 8 + 3 ≡ 9 + 0 [MOD 4]) hbad
    · intro h9
      have hn := (Nat.le_of_dvd hm h9).trans hle
      have h2 : 2 ^ b ≡ 2 [MOD 9] := prime_pow _ _ _ Nat.prime_two (by decide) hn (by decide)
      have h3 : 3 ^ b ≡ 0 [MOD 9] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 (show 2 ≤ b by omega))
      have hbad : 8 + 0 ≡ 9 + 2 [MOD 9] := ((Nat.ModEq.refl 8).add h3.symm).trans
        ((hs.of_dvd h9).trans ((Nat.ModEq.refl 9).add h2))
      exact (by decide : ¬ 8 + 0 ≡ 9 + 2 [MOD 9]) hbad
  · rintro ⟨h4, h9⟩
    have h2 : 2 ^ b ≡ 2 [MOD m] := prime_pow _ _ _ Nat.prime_two hm hle h4
    have h3 : 3 ^ b ≡ 3 [MOD m] := prime_pow _ _ _ Nat.prime_three hm hle h9
    have hs : 8 + 3 ^ b ≡ 9 + 2 ^ b [MOD m] :=
      ((Nat.ModEq.refl 8).add h3).trans ((Nat.ModEq.refl 9).add h2.symm)
    exact hs.add hc

/-- The two fixed endpoints 2 and 3 suffice to defeat every prescribed finite list
of prime tests, including primes congruent to 1 modulo 6. -/
theorem fixed_endpoints_primes (N : ℕ) (hN : 3 ≤ N) :
    let b := N.factorial + 1
    3 < b ∧ total 2 b 3 ≠ total 3 b 2 ∧
      ∀ p : ℕ, p.Prime → p ≤ N → total 2 b 3 ≡ total 3 b 2 [MOD p] := by
  dsimp only
  have hh := Nat.self_le_factorial N
  refine ⟨by omega, ?_, ?_⟩
  · intro he
    have ht := (equality_iff 2 (N.factorial + 1) 3 (by decide) (by omega) (by decide)).mp he
    omega
  · intro p hp hle
    apply (fixed_endpoints_moduli N p hN hp.pos hle).2.mpr
    constructor
    · intro h4
      rcases (Nat.dvd_prime hp).mp h4 with h | rfl
      · omega
      · exact (by decide : ¬ Nat.Prime 4) hp
    · intro h9
      rcases (Nat.dvd_prime hp).mp h9 with h | rfl
      · omega
      · exact (by decide : ¬ Nat.Prime 9) hp

/-! ## Accumulation points after a finite list of modular tests -/

open Real

/-- Two elementary estimates for raising x+w to a fixed integer power. -/
private theorem power_bounds (x w : ℝ) (k : ℕ) (hx : 0 < x) (hw : 0 ≤ w) :
    exp (k * (w / (x+w))) * x ^ k ≤ (x+w) ^ k ∧
    (x+w) ^ k ≤ exp (k * (w/x)) * x ^ k := by
  have hy : 0 < x+w := by linarith
  have h₁ : exp (w / (x+w)) * x ≤ x+w := by
    rw [mul_comm]
    apply (le_div_iff₀ (exp_pos _)).mp
    rw [div_eq_mul_inv, ← exp_neg]
    calc
      x = (x+w) * (-(w/(x+w)) + 1) := by
        rw [mul_add, mul_neg, mul_div_cancel₀ w hy.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hy.le
  have h₂ : x+w ≤ exp (w/x) * x := by
    calc
      x+w = (w/x+1)*x := by rw [add_mul, div_mul_cancel₀ _ hx.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) hx.le
  rw [exp_nat_mul, exp_nat_mul, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) h₁ _, pow_le_pow_left₀ hy.le h₂ _⟩

/-- The contribution of b^(a+d) is O_d(1/a) relative to a^b whenever b>a+d. -/
private theorem small_power (a b d : ℕ) (ha : 0 < a) (hd : d ≤ a) (hb : a+d < b)
    (hlarge : exp 2 ≤ a) :
    (a : ℝ) * (b : ℝ) ^ (a+d) ≤ exp (2 * (d+1 : ℝ)) * (a : ℝ) ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show a+d+1 ≤ b by omega)
  have ha' : 0 < (a : ℝ) := by positivity
  let w : ℝ := (d : ℝ)+1+k
  have hw : 0 ≤ w := by unfold w; positivity
  have h₀ : ((a+d : ℕ) : ℝ) * (w / a) ≤ 2 * w := by
    rw [← mul_div_assoc, div_le_iff₀ ha']
    have h₁ : ((a+d : ℕ) : ℝ) ≤ 2 * a := by
      rw [Nat.cast_add]
      linarith only [(Nat.cast_le (α := ℝ)).mpr hd]
    calc
      _ ≤ (2 * a : ℝ) * w := mul_le_mul_of_nonneg_right h₁ hw
      _ = _ := by ring
  have h₁ : exp (2*w) ≤ exp (2 * (d+1 : ℝ)) * (a : ℝ) ^ k := by
    unfold w
    rw [mul_add 2 ((d:ℝ)+1) k, mul_comm 2 (k:ℝ), exp_add, exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hlarge _) (exp_pos _).le
  have h₂ : ((a+d+1+k : ℕ) : ℝ) = (a : ℝ) + w := by
    unfold w
    push_cast
    ring
  rw [h₂]
  calc
    _ ≤ (a : ℝ) * (exp (((a+d : ℕ) : ℝ) * (w / a)) * (a : ℝ) ^ (a+d)) :=
      mul_le_mul_of_nonneg_left (power_bounds a w (a+d) ha' hw).2 ha'.le
    _ ≤ (a : ℝ) * ((exp (2 * (d+1 : ℝ)) * (a : ℝ) ^ k) * (a : ℝ) ^ (a+d)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr h₀).trans h₁) (by positivity)) ha'.le
    _ = _ := by rw [pow_add _ (a+d+1) k, pow_succ]; ring

private theorem lower_ratio (a b d : ℕ) (y : ℝ) (ha : 2 ≤ a) (hd : 1 ≤ d)
    (hb : a + d ≤ b) (hy : 0 < y) (hlarge : 2*y ≤ b)
    (hl : y ≤ exp ((b : ℝ) * ((d : ℝ) / ((a:ℝ)+d)))) :
    y * (total (a+d) b a : ℝ) < (total a b (a+d) : ℝ) := by
  have ha' : 0 < (a : ℝ) := by positivity
  have hu : y * (a : ℝ) ^ b ≤ ((a : ℝ)+d) ^ b :=
    le_trans (mul_le_mul_of_nonneg_right hl (by positivity))
      (power_bounds a d b ha' (by positivity)).1
  have hv : y * (((a : ℝ)+d) ^ a + (b : ℝ) ^ a) ≤ (b : ℝ) ^ (a+d) := by
    have ht : (a : ℝ) + d ≤ b := by exact_mod_cast hb
    have hh : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    calc
      _ ≤ y * ((b : ℝ) ^ a + (b : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (pow_le_pow_left₀ (by positivity) ht a) _) hy.le
      _ = 2*y * (b : ℝ) ^ a := by ring
      _ ≤ b * (b : ℝ) ^ a := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = (b : ℝ) ^ (a+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hh (by omega)
  have hA : 0 < (a : ℝ) ^ (a + d) := by positivity
  unfold total
  push_cast
  linarith only [hu, hv, hA]

private theorem upper_ratio (a b d : ℕ) (y δ : ℝ) (ha : 2 ≤ a) (hd : d ≤ a)
    (hb : a + d < b) (hy : 0 < y) (hδ : 0 < δ) (hlarge : exp 2 ≤ a)
    (hsmall : 1 + exp (2 * (d+1 : ℝ)) < δ*a)
    (hupp : exp ((b : ℝ) * ((d:ℝ)/a)) ≤ y+δ) :
    (total a b (a+d) : ℝ) < (y + 2*δ) * (total (a+d) b a : ℝ) := by
  have ha' : 0 < (a : ℝ) := by positivity
  have hu : ((a : ℝ) + d) ^ b ≤ (y+δ) * (a : ℝ) ^ b :=
    le_trans (power_bounds a d b ha' (by positivity)).2
      (mul_le_mul_of_nonneg_right hupp (by positivity))
  have hv := small_power a b d (by omega) hd hb hlarge
  have hA : (a : ℝ) * (a : ℝ) ^ (a+d) ≤ (a : ℝ) ^ b := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ a by omega)) (by omega)
  have hsum : (a : ℝ) ^ (a+d) + (b : ℝ) ^ (a+d) < δ * (a : ℝ) ^ b := by
    apply lt_of_mul_lt_mul_left _ ha'.le
    have hmul := mul_lt_mul_of_pos_right hsmall (show 0 < (a : ℝ) ^ b by positivity)
    linarith only [hmul, hv, hA]
  have hpos : 0 ≤ (y + 2*δ) * (((a : ℝ) + d) ^ a + (b : ℝ) ^ a) := by positivity
  unfold total
  push_cast
  linarith only [hu, hsum, hpos]

private theorem next_multiple (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ n : ℕ, N.factorial ∣ n ∧ x < n ∧ (n : ℝ) ≤ x + N.factorial := by
  have hM : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨(⌊x / N.factorial⌋₊ + 1) * N.factorial, dvd_mul_left _ _, ?_, ?_⟩
  · push_cast
    exact (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one _)
  · push_cast
    rw [add_mul, one_mul]
    have h := (le_div_iff₀ hM).mp (Nat.floor_le (div_nonneg hx hM.le))
    exact add_le_add_left h _

private theorem choose_pair (N d : ℕ) (y δ : ℝ) (hd : 1 ≤ d)
    (hy : exp (d : ℝ) ≤ y) (hδ : 0 < δ) :
    ∃ a b : ℕ, N.factorial ∣ a ∧ N.factorial ∣ b ∧ 2 ≤ a ∧ a + d < b ∧
      y * (total (a+d) b a : ℝ) < (total a b (a+d) : ℝ) ∧
      (total a b (a+d) : ℝ) < (y + 2*δ) * (total (a+d) b a : ℝ) := by
  have hd' : 0 < (d : ℝ) := by positivity
  have hyp := lt_of_lt_of_le (exp_pos _) hy
  let z := log y
  let t := log (y+δ)
  have hz : (d : ℝ) ≤ z := by simpa only [z, log_exp] using log_le_log (exp_pos _) hy
  have ht : z < t := log_lt_log hyp (by linarith)
  have hgap := sub_pos.mpr ht
  let C := max (2 : ℝ) (max (d : ℝ) (max (exp 2) (max (2*y)
    (max ((1 + exp (2 * (d+1 : ℝ))) / δ) ((d * (z + N.factorial)) / (t-z))))))
  obtain ⟨a, hfa, ha, _⟩ := next_multiple N C (le_max_of_le_left (by norm_num))
  simp only [C, max_lt_iff] at ha
  obtain ⟨ha₂, hda, he, hyb, hsmall, hlog⟩ := ha
  have ha' : 0 < (a : ℝ) := by linarith only [ha₂]
  have ha2 : 2 ≤ a := by exact_mod_cast ha₂.le
  have hdle : d ≤ a := by exact_mod_cast hda.le
  have hca : (a : ℝ) + d ≤ ((a : ℝ)+d)*z/d :=
    (le_div_iff₀ hd').mpr (mul_le_mul_of_nonneg_left hz (by positivity))
  obtain ⟨b, hfb, hb, hbu⟩ := next_multiple N (((a : ℝ)+d)*z/d) (le_trans (by positivity) hca)
  have hb' := hca.trans_lt hb
  have hab : a+d < b := by exact_mod_cast hb'
  have hh : 2*y ≤ b := by linarith only [hyb, hb', hd']
  have hl : y ≤ exp ((b : ℝ) * ((d : ℝ) / ((a:ℝ)+d))) := by
    rw [← mul_div_assoc]
    calc
      y = exp z := (exp_log hyp).symm
      _ ≤ _ := exp_le_exp.mpr ((le_div_iff₀ (by positivity : 0 < (a : ℝ)+d)).mpr (by
        rw [mul_comm z]
        exact ((div_lt_iff₀ hd').mp hb).le))
  have hu : exp ((b : ℝ) * ((d:ℝ)/a)) ≤ y+δ := by
    rw [← mul_div_assoc]
    have hx := (div_lt_iff₀ hgap).mp hlog
    have hk := mul_le_mul_of_nonneg_right hbu hd'.le
    rw [add_mul, div_mul_cancel₀ _ hd'.ne'] at hk
    calc
      _ ≤ exp t := exp_le_exp.mpr ((div_le_iff₀ ha').mpr (by linarith only [hx, hk]))
      _ = y+δ := exp_log (by positivity)
  refine ⟨a, b, hfa, hfb, ha2, hab, lower_ratio a b d y ha2 hd hab.le hyp hh hl,
    upper_ratio a b d y δ ha2 hdle hab hyp hδ he.le ?_ hu⟩
  rw [mul_comm δ]
  exact (div_lt_iff₀ hδ).mp hsmall

/-- Every value from exp d onward is approached strictly from above, even by
pairwise distinct triples passing all modular tests up to any prescribed N. -/
theorem approach_after_sieves (N d : ℕ) (hd : 1 ≤ d)
    (y ε : ℝ) (hy : exp (d : ℝ) ≤ y) (hε : 0 < ε) :
    ∃ a b : ℕ, 2 ≤ a ∧ a + d < b ∧
      (∀ m : ℕ, 0 < m → m ≤ N → total a b (a+d) ≡ total (a+d) b a [MOD m]) ∧
      y < (total a b (a+d) : ℝ) / total (a+d) b a ∧
      (total a b (a+d) : ℝ) / total (a+d) b a < y + ε := by
  obtain ⟨a, b, hfa, hfb, ha, hb, hl, hu⟩ := choose_pair N d y (ε/2) hd hy (by positivity)
  have hp : 0 < (total (a+d) b a : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold total
    have h : 0 < (a+d) ^ a := Nat.pow_pos (by omega)
    omega
  rw [show 2 * (ε/2) = ε by ring] at hu
  exact ⟨a, b, ha, hb, common_multiples N a b (a+d) (by omega) (by omega) (by omega) hfa hfb,
    (lt_div_iff₀ hp).mpr hl, (div_lt_iff₀ hp).mpr hu⟩

private theorem lower_short (a b d : ℕ) (ha : 2 ≤ a) (hd : 1 ≤ d) (hb : b < a+d) :
    (a : ℝ) * (total (a+d) b a : ℝ) ≤
      (1 + 2 * exp (d : ℝ)) * (total a b (a+d) : ℝ) := by
  have ha' : 0 < (a : ℝ) := by positivity
  have ha1 : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hb' : (b : ℝ) ≤ (a : ℝ) + d := by exact_mod_cast hb.le
  have hx := (power_bounds a d a ha' (by positivity)).2
  rw [mul_div_cancel₀ _ ha'.ne'] at hx
  have hz := (pow_le_pow_left₀ (by positivity) hb' a).trans hx
  have hc : (a : ℝ) * (a : ℝ) ^ a ≤ (a : ℝ) ^ (a+d) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ ha1 (by omega)
  have hy : (a : ℝ) * (a : ℝ) ^ b ≤ (a : ℝ) ^ (a+d) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ ha1 (by omega)
  have h₁ := mul_le_mul_of_nonneg_left hx ha'.le
  have h₂ := mul_le_mul_of_nonneg_left hz ha'.le
  have h₃ := mul_le_mul_of_nonneg_left hc (exp_pos (d : ℝ)).le
  have h₄ : 0 ≤ (1 + 2 * exp (d : ℝ)) * (((a:ℝ)+d)^b + (b:ℝ)^(a+d)) := by positivity
  unfold total
  push_cast
  linarith only [h₁, h₂, h₃, h₄, hy]

/-- All ordered triples at a fixed positive distance that give a quotient below
exp d fit in a single finite box. This includes repeated variables. -/
theorem below_exp_bounded (d : ℕ) (hd : 1 ≤ d) :
    ∃ H : ℕ, ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      (total a b (a+d) : ℝ) / total (a+d) b a < exp (d : ℝ) → a ≤ H ∧ b ≤ H := by
  let y := exp (d : ℝ)
  have hy : 0 < y := exp_pos _
  obtain ⟨H, hH⟩ := exists_nat_gt (max (2 * y) ((1 + 2 * y)*y))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hH
  refine ⟨H+d, ?_⟩
  intro a b ha hb hq
  have hp : 0 < (total (a+d) b a : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold total
    have h : 0 < (a+d) ^ a := Nat.pow_pos (by omega)
    omega
  have hu : (total a b (a+d) : ℝ) < y * (total (a+d) b a : ℝ) := (div_lt_iff₀ hp).mp hq
  by_cases h : b < a+d
  · have hL := lower_short a b d ha hd h
    have hR := mul_lt_mul_of_pos_left hu (by positivity : 0 < 1+2*y)
    have hh : (a : ℝ) < (1+2*y)*y := by
      apply lt_of_mul_lt_mul_right _ hp.le
      rw [mul_assoc (1+2*y)]
      exact lt_of_le_of_lt hL hR
    have hlt : a < H := Nat.cast_lt.mp (hh.trans h₂)
    omega
  · have hba : a + d ≤ b := by omega
    have ha' : 0 < (a : ℝ) := by positivity
    have hbc : (a : ℝ) + d ≤ b := by exact_mod_cast hba
    have hbase : y ≤ exp ((b : ℝ) * ((d:ℝ)/((a:ℝ)+d))) := by
      rw [← mul_div_assoc]
      apply exp_le_exp.mpr
      apply (le_div_iff₀ (by positivity : 0 < (a:ℝ)+d)).mpr
      rw [mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_right hbc (by positivity)
    have hlt : (b : ℝ) < 2*y := by
      by_contra! hlarge
      exact (not_lt_of_ge hu.le) (lower_ratio a b d y ha hd hba hy hlarge hbase)
    have hnat : b < H := Nat.cast_lt.mp (hlt.trans h₁)
    omega

/-- The quotient at positive endpoint distance d for the ordered triple (a,b,a+d). -/
noncomputable def ratio (d a b : ℕ) : ℝ := (total a b (a+d) : ℝ) / total (a+d) b a

/-- The complete range at distance d, allowing repeated variables. -/
def allRatios (d : ℕ) : Set ℝ :=
  {r | ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ r = ratio d a b}

/-- The range for a < a+d < b, restricted to triples passing all congruence
tests with positive modulus at most N. -/
def siftedRatios (N d : ℕ) : Set ℝ :=
  {r | ∃ a b : ℕ, 2 ≤ a ∧ a + d < b ∧
      (∀ m : ℕ, 0 < m → m ≤ N → total a b (a+d) ≡ total (a+d) b a [MOD m]) ∧
      r = ratio d a b}

/-- The full range, the range on pairwise distinct triples and even the range
surviving any prescribed finite list of moduli all have exactly the same
accumulation points. -/
theorem accumulation_iff (N d : ℕ) (hd : 1 ≤ d) (S : Set ℝ)
    (hsub : siftedRatios N d ⊆ S) (hsup : S ⊆ allRatios d) (y : ℝ) :
    AccPt y (Filter.principal S) ↔ exp (d : ℝ) ≤ y := by
  rw [accPt_iff_nhds]
  constructor
  · intro h
    by_contra! hy
    obtain ⟨H, hH⟩ := below_exp_bounded d hd
    let q : Fin (H+1) × Fin (H+1) → ℝ := fun p => ratio d p.1.val p.2.val
    have hf : (Set.range q \ {y}).Finite := (Set.finite_range q).sdiff
    have hU : (Set.range q \ {y})ᶜ ∈ nhds y :=
      hf.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨r, ⟨⟨hr, hnr⟩, hrS⟩, hrne⟩ := h _
      (Filter.inter_mem (Iio_mem_nhds hy) hU)
    obtain ⟨a,b,ha,hb,rfl⟩ := hsup hrS
    obtain ⟨haH,hbH⟩ := hH a b ha hb hr
    exact hnr ⟨⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩, hrne⟩
  · intro hy U hU
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨a,b,ha,hb,hm,hlo,hhi⟩ := approach_after_sieves N d hd y ε hy hε
    have hl : y < ratio d a b := hlo
    have hu : ratio d a b < y + ε := hhi
    refine ⟨ratio d a b, ⟨hball ?_, hsub ⟨a,b,ha,hb,hm,rfl⟩⟩, ne_of_gt hl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hl)]
    linarith only [hu]

end MO516653
