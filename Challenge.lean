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

/-- The first two quotients on the ordered domain are isolated below 3/2. -/
theorem mo516653SharpGap (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hac : a < c) :
    113 * (c ^ a + a ^ b + b ^ a) ≤ 81 * (a ^ c + c ^ b + b ^ c) ∧
      (113 * (c ^ a + a ^ b + b ^ a) = 81 * (a ^ c + c ^ b + b ^ c) ↔
        a = 3 ∧ b = 2 ∧ c = 4) ∧
      (2 * (a ^ c + c ^ b + b ^ c) ≤ 3 * (c ^ a + a ^ b + b ^ a) ↔
        (a = 3 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 2 ∧ c = 3)) := by sorry

/-- The equation holds exactly on the diagonal, with no distinctness condition on b. -/
theorem equality_iff (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a ^ c + c ^ b + b ^ c = c ^ a + a ^ b + b ^ a ↔ a = c := by sorry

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
        (min a c = 2 ∧ b = 2 ∧ max a c = 3)) := by sorry

/-- At every fixed distance d ≥ 2 the unique unordered extremizer has smaller endpoint
and middle variable both equal to 2. -/
theorem fixed_distance (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (hdis : Nat.dist a c = d) :
    let R := total a b c
    let L := total c b a
    envelopeNum d * min R L ≤ envelopeDen d * max R L ∧
      (envelopeNum d * min R L = envelopeDen d * max R L ↔ min a c = 2 ∧ b = 2) := by sorry

/-- The sharp uniform base is the fourth root of 41/11. Equality requires distance four. -/
theorem optimal_base (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hne : a ≠ c) :
    let d := Nat.dist a c
    let R := total a b c
    let L := total c b a
    41 ^ d * min R L ^ 4 ≤ 11 ^ d * max R L ^ 4 ∧
      (41 ^ d * min R L ^ 4 = 11 ^ d * max R L ^ 4 ↔ min a c = 2 ∧ b = 2 ∧ max a c = 6) := by sorry

/-- The sharp base 113/81 on pairwise distinct inputs works on the full domain
except for two triples and their endpoint reversals. -/
theorem distinct_base (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hne : a ≠ c) :
    let d := Nat.dist a c
    let R := total a b c
    let L := total c b a
    (113 ^ d * min R L ≤ 81 ^ d * max R L ↔
      ¬ (min a c = 2 ∧ b = 2 ∧ (d = 3 ∨ d = 4))) ∧
    (113 ^ d * min R L = 81 ^ d * max R L ↔ min a c = 3 ∧ b = 2 ∧ max a c = 4) := by sorry

/-- For any distance, all moduli through N fail simultaneously on a rectangular set
of pairs of positive multiples of N!. The third variable can be arbitrary and positive. -/
theorem common_multiples (N a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfa : N.factorial ∣ a) (hfb : N.factorial ∣ b) :
    ∀ m : ℕ, 0 < m → m ≤ N → total a b c ≡ total c b a [MOD m] := by sorry

/-- Even after fixing the endpoint distance and the strict order b < a < c, the
modular equalities can all hold simultaneously while the actual sums differ. -/
theorem fixed_distance_congruences (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    let b := N.factorial
    let a := 2 * b
    let c := a + d
    2 ≤ b ∧ b < a ∧ a < c ∧ total a b c ≠ total c b a ∧
      ∀ m : ℕ, 0 < m → m ≤ N → total a b c ≡ total c b a [MOD m] := by sorry

/-- Fix both endpoints at 2,3 and take b = N! + 1. Exactly the moduli divisible
by 4 or 9 detect the mismatch among the positive moduli at most N. -/
theorem fixed_endpoints_moduli (N m : ℕ) (hN : 3 ≤ N) (hm : 0 < m) (hle : m ≤ N) :
    let b := N.factorial + 1
    3 < b ∧ (total 2 b 3 ≡ total 3 b 2 [MOD m] ↔ ¬ 4 ∣ m ∧ ¬ 9 ∣ m) := by sorry

/-- The two fixed endpoints 2 and 3 suffice to defeat every prescribed finite list
of prime tests, including primes congruent to 1 modulo 6. -/
theorem fixed_endpoints_primes (N : ℕ) (hN : 3 ≤ N) :
    let b := N.factorial + 1
    3 < b ∧ total 2 b 3 ≠ total 3 b 2 ∧
      ∀ p : ℕ, p.Prime → p ≤ N → total 2 b 3 ≡ total 3 b 2 [MOD p] := by sorry

open Real

/-- Every value from exp d onward is approached strictly from above, even by
pairwise distinct triples passing all modular tests up to any prescribed N. -/
theorem approach_after_sieves (N d : ℕ) (hd : 1 ≤ d)
    (y ε : ℝ) (hy : exp (d : ℝ) ≤ y) (hε : 0 < ε) :
    ∃ a b : ℕ, 2 ≤ a ∧ a + d < b ∧
      (∀ m : ℕ, 0 < m → m ≤ N → total a b (a+d) ≡ total (a+d) b a [MOD m]) ∧
      y < (total a b (a+d) : ℝ) / total (a+d) b a ∧
      (total a b (a+d) : ℝ) / total (a+d) b a < y + ε := by sorry

/-- All ordered triples at a fixed positive distance that give a quotient below
exp d fit in a single finite box. This includes repeated variables. -/
theorem below_exp_bounded (d : ℕ) (hd : 1 ≤ d) :
    ∃ H : ℕ, ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      (total a b (a+d) : ℝ) / total (a+d) b a < exp (d : ℝ) → a ≤ H ∧ b ≤ H := by sorry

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
    AccPt y (Filter.principal S) ↔ exp (d : ℝ) ≤ y := by sorry

end MO516653
