import Std

/-!
## Source of the hypothesis

The final result `multiples_of_criterion` assumes `GaussianCriterion`.
Its mathematical justification uses Hsin-Seng Fred Hao, *The Fermat Equation
over Quadratic Fields* (Virginia Tech, 1982), Theorem 5, p. 43 (regularity),
and Theorem 4, condition (2), p. 28 (Fermat), specialized to m = −1.
https://vtechworks.lib.vt.edu/bitstreams/2133df86-4aac-4bd7-8bca-b719995cff20/download

See also H.-S. F. Hao and C. J. Parry, “The Fermat equation over quadratic
fields,” Journal of Number Theory (1984).
https://doi.org/10.1016/0022-314X(84)90096-9

Lean verifies the finite checks and the deduction conditional on this
hypothesis. The citations document the mathematical argument outside Lean.
-/


/-! Gaussian Fermat equations, using only Lean's standard library.
See Arithmetic.multiples_of_criterion for the conditional result and its dependency. -/
namespace GaussianFermat

structure GInt where
  re : Int
  im : Int

namespace GInt

instance : Zero GInt := ⟨⟨0, 0⟩⟩
instance : One GInt := ⟨⟨1, 0⟩⟩
instance : Add GInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Mul GInt := ⟨fun a b =>
  ⟨a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re⟩⟩

def power (a : GInt) : Nat → GInt
  | 0 => 1
  | n+1 => power a n * a

instance : Pow GInt Nat := ⟨power⟩

theorem mr (a b : GInt) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mi (a b : GInt) : (a*b).im = a.re*b.im + a.im*b.re := rfl
theorem one_re : (1 : GInt).re = 1 := rfl
theorem one_im : (1 : GInt).im = 0 := rfl

theorem assoc (a b c : GInt) : a * b * c = a * (b * c) := by
  change GInt.mk _ _ = GInt.mk _ _
  congr 1 <;> simp only [mr, mi] <;> grind

theorem power_add (a : GInt) (m n : Nat) :
    a ^ (m+n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    change a ^ m = a ^ m * (1 : GInt)
    generalize a ^ m = b
    cases b
    change GInt.mk _ _ = GInt.mk _ _
    congr 1 <;> simp only [one_re, one_im] <;> grind
  | succ n ih =>
    change a ^ (m+n) * a = a ^ m * (a ^ n * a)
    rw [ih, assoc]

theorem power_mul (a : GInt) (m n : Nat) :
    a ^ (m*n) = (a ^ m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, power_add, ih]
    rfl

end GInt

def Holds (k : Nat) : Prop :=
  ∀ a b c : GInt, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ k + b ^ k ≠ c ^ k

def norm (a : GInt) : Int := a.re*a.re + a.im*a.im

theorem norm_mul (a b : GInt) : norm (a*b) = norm a * norm b := by
  simp only [norm, GInt.mr, GInt.mi]
  grind

theorem norm_ne {a : GInt} (ha : a ≠ 0) : norm a ≠ 0 := by
  intro h
  unfold norm at h
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have hx : 0 ≤ -x := by omega
      have hh := Int.mul_nonneg hx hx
      grind
  have hr := sq a.re
  have hi := sq a.im
  have xr : a.re * a.re = 0 := by omega
  have xi : a.im * a.im = 0 := by omega
  have r := (Int.mul_eq_zero.mp xr).elim id id
  have i := (Int.mul_eq_zero.mp xi).elim id id
  apply ha
  cases a
  simp at r i
  subst_vars
  rfl

theorem power_ne {a : GInt} (n : Nat) (ha : a ≠ 0) : a ^ n ≠ 0 := by
  induction n with
  | zero => exact fun h => absurd (congrArg GInt.re h) (by decide : (1:Int) ≠ 0)
  | succ n ih =>
    intro h
    change a ^ n * a = 0 at h
    have hz := congrArg norm h
    rw [norm_mul] at hz
    exact (Int.mul_eq_zero.mp hz).elim (norm_ne ih) (norm_ne ha)
/-- A solution at k*n would give one at k by taking nth powers. -/
theorem of_multiple {k : Nat} (hk : Holds k) (n : Nat) : Holds (k * n) := by
  intro a b c ha hb hc heq
  rw [Nat.mul_comm k n, GInt.power_mul, GInt.power_mul, GInt.power_mul] at heq
  exact hk (a ^ n) (b ^ n) (c ^ n)
    (power_ne n ha) (power_ne n hb) (power_ne n hc) heq

/-- The requested generalization, with the base case explicit. -/
theorem fermat29n (h29 : Holds 29) (n : Nat) (_hn : 0 < n) :
    Holds (29 * n) :=
  of_multiple h29 n

/-- Taking n = 1 recovers exactly the original exponent-29 problem. -/
theorem fermat29_iff_all_multiples :
    Holds 29 ↔ ∀ n : Nat, 0 < n → Holds (29 * n) := by
  constructor
  · exact fermat29n
  · intro h
    simpa only [Nat.mul_one] using h 1 Nat.one_pos

/- Arithmetic inputs to the Gaussian specialization of Hao's Theorems 4 and 5.
   The implication from these checks to Holds p is NOT proved here.
   All arithmetic below is checked by the kernel, without native_decide. -/
namespace Arithmetic

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def choose (n k : Nat) : Nat :=
  factorial n / (factorial k * factorial (n-k))

-- Entry j is B_j modulo p. Check the defining recurrence after clearing
-- its denominator r+1. Only indices r ≤ p-3 are used.
def bernCheck (p : Nat) (b : List Nat) : Bool :=
  b.length == p-2 && b[0]? == some 1 &&
  (List.range (p-3)).all fun i =>
    let r := i+1
    let s := (List.range r).foldl (fun t j => t + choose (r+1) j * (b[j]?.getD 0)) 0
    ((r+1)*(b[r]?.getD 0) + s) % p == 0 &&
    (r % 2 != 0 || (b[r]?.getD 0) % p != 0)

-- Entry j is E_(2j). The final test checks the numerator factor
-- in B_(2j+1,chi) = -(2j+1)*E_(2j)/2 for the character modulo 4.
def eulerCheck (p : Nat) (e : List Nat) : Bool :=
  e.length == (p-1)/2 && e[0]? == some 1 &&
  (List.range e.length).all fun r =>
    let s := (List.range (r+1)).foldl
      (fun t j => t + choose (2*r) (2*j) * (e[j]?.getD 0)) 0
    s % p == (if r == 0 then 1 else 0) &&
    ((2*r+1)*(e[r]?.getD 0)) % p != 0

def primeCheck (p : Nat) : Bool :=
  5 ≤ p && (List.range (p-2)).all fun j => p % (j+2) != 0

def b29 : List Nat := [1, 14, 5, 0, 28, 0, 9, 0, 28, 0, 26, 0, 23, 0, 6, 0, 9, 0, 9, 0, 13, 0, 25, 0, 8, 0, 27]
def e29 : List Nat := [1, 28, 5, 26, 22, 26, 23, 12, 17, 28, 17, 28, 2, 26]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem bern29 : bernCheck 29 b29 = true := by decide +kernel
theorem euler29 : eulerCheck 29 e29 = true := by decide +kernel
theorem prime29 : primeCheck 29 = true := by decide +kernel
theorem split29 : (12^2 + 1) % 29 = 0 := by decide
theorem modThree29 : 29 % 3 = 2 := by decide

/-- Independent local check. No t in 1,...,27 passes the normalized
    exponent-29 congruence modulo 29². This alone cannot rule out
    triples with a base divisible by a Gaussian prime over 29. -/
theorem normalized_obstruction (t : Nat) (lo : 1 ≤ t) (hi : t ≤ 27) :
    (1 + t^29) % 841 ≠ ((1+t)^29) % 841 := by
  have allCases : ∀ j : Fin 27,
      (1 + (j.val+1)^29) % 841 ≠ ((1+(j.val+1))^29) % 841 := by
    decide +kernel
  have h := allCases ⟨t-1, by omega⟩
  change (1 + (t-1+1)^29) % 841 ≠ ((1+(t-1+1))^29) % 841 at h
  rw [show t-1+1 = t by omega] at h
  exact h

/-- External hypothesis based on Hao (1982), Theorem 5 (p. 43) and
Theorem 4(2) (p. 28). This formulation combines those results for Q(i)
with Kummer's regularity criterion and the Euler-number identity in
Section 3 of Gaussian29Reviewed.pdf. Section 4 derives the implication. It also assumes that our Boolean
checks implement the mathematical tests correctly. These connections
and Hao's proofs have not been formalized here. -/
def GaussianCriterion : Prop :=
  ∀ (p u : Nat) (b e : List Nat), primeCheck p = true →
    (u^2 + 1) % p = 0 → p % 3 = 2 →
    bernCheck p b = true → eulerCheck p e = true → Holds p

theorem base29_of_criterion (criterion : GaussianCriterion) : Holds 29 :=
  criterion 29 12 b29 e29 prime29 split29 modThree29 bern29 euler29

/-- Conditional on the cited Hao-based criterion. The hypothesis is a
function argument, so it appears in the theorem type and not in the
output of `#print axioms`. -/
theorem multiples_of_criterion (criterion : GaussianCriterion)
    (n : Nat) (hn : 0 < n) : Holds (29*n) :=
  fermat29n (base29_of_criterion criterion) n hn

end Arithmetic
end GaussianFermat

#print axioms GaussianFermat.Arithmetic.prime29
#print axioms GaussianFermat.Arithmetic.split29
#print axioms GaussianFermat.Arithmetic.modThree29
#print axioms GaussianFermat.Arithmetic.base29_of_criterion
#print axioms GaussianFermat.Arithmetic.bern29
#print axioms GaussianFermat.Arithmetic.euler29
#print axioms GaussianFermat.Arithmetic.multiples_of_criterion
#check GaussianFermat.Arithmetic.multiples_of_criterion

#print GaussianFermat.Arithmetic.GaussianCriterion

namespace GaussianFermat
theorem paper_form {k : Nat} (hk : Holds k) (a b c : GInt)
    (h : a ^ k + b ^ k = c ^ k) : a * b * c = 0 := by
  have zl (x : GInt) : 0 * x = 0 := by
    change GInt.mk (0*x.re - 0*x.im) (0*x.im + 0*x.re) = GInt.mk 0 0
    simp
  have zr (x : GInt) : x * 0 = 0 := by
    change GInt.mk (x.re*0 - x.im*0) (x.re*0 + x.im*0) = GInt.mk 0 0
    simp
  by_cases ha : a = 0
  · subst a
    simp only [zl]
  by_cases hb : b = 0
  · subst b
    simp only [zl, zr]
  by_cases hc : c = 0
  · subst c
    simp only [zr]
  exact (hk a b c ha hb hc h).elim
end GaussianFermat

namespace GaussianFermat.Arithmetic
theorem paper29 (criterion : GaussianCriterion) (n : Nat) (hn : 0 < n)
    (a b c : GInt) (h : a ^ (29*n) + b ^ (29*n) = c ^ (29*n)) :
    a * b * c = 0 :=
  paper_form (multiples_of_criterion criterion n hn) a b c h
end GaussianFermat.Arithmetic

namespace GaussianFermat.Exact
open Arithmetic

/- Exact integer certificates. B[j] represents D times the j-th Bernoulli
number. The following checks use only integer equalities, before reduction.
The interpretation via the generating functions is given in the paper. -/
def D : Int := Int.ofNat (factorial 28)
def B : List Int := [304888344611713860501504000000, -152444172305856930250752000000, 50814724101952310083584000000, 0, -10162944820390462016716800000, 0, 7259246300278901440512000000, 0, -10162944820390462016716800000, 0, 23097601864523777310720000000, 0, -77171372207580321467596800000, 0, 355703068713666170585088000000, 0, -2162315965608958889086156800000, 0, 16760071444964977341628416000000, 0, -161323814366654451200085196800000, 0, 1887906188544851058541461504000000, 0, -26397310047854393622541683916800000, 0, 434623569160580609232832561152000000, 0]
def E : List Int := [1, -1, 5, -61, 1385, -50521, 2702765, -199360981, 19391512145, -2404879675441, 370371188237525, -69348874393137901, 15514534163557086905, -4087072509293123892361]

def sumTo (n : Nat) (f : Nat → Int) : Int :=
  (List.range (n+1)).foldl (fun t j => t + f j) 0

def bernRow (r : Nat) : Int :=
  sumTo r fun j => (choose (r+1) j : Int) * (B[j]?.getD 0)

def eulerRow (r : Nat) : Int :=
  sumTo r fun j => (choose (2*r) (2*j) : Int) * (E[j]?.getD 0)

-- D * 4^k * (B_k(1/4) - B_k(3/4)), i.e. 4*D times B_(k,chi).
def characterScaled (k : Nat) : Int :=
  sumTo k fun j => (choose k j : Int) * (B[j]?.getD 0) *
    4^j * (1 - (3:Int)^(k-j))

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem scale_unit : (4*D) % 29 ≠ 0 ∧ D % 29 ≠ 0 := by decide +kernel
theorem exactBern : B.length = 28 ∧ B[0]? = some D ∧
    ∀ j : Fin 27, bernRow (j.val + 1) = 0 := by decide +kernel
theorem exactEuler : E.length = 14 ∧ E[0]? = some 1 ∧
    ∀ j : Fin 13, eulerRow (j.val + 1) = 0 := by decide +kernel
theorem ordinary_nonzero : ∀ j : Fin 13,
    (B[2*j.val+2]?.getD 0) % 29 ≠ 0 := by decide +kernel
theorem character_identity : ∀ r : Fin 14,
    characterScaled (2*r.val+1) =
    -2 * D * (2*(r.val : Int)+1) * (E[r.val]?.getD 0) := by decide +kernel
theorem character_nonzero : ∀ r : Fin 14,
    characterScaled (2*r.val+1) % 29 ≠ 0 := by decide +kernel
end GaussianFermat.Exact

#print axioms GaussianFermat.Exact.exactBern
#print axioms GaussianFermat.Exact.exactEuler
#print axioms GaussianFermat.Exact.character_identity
#print axioms GaussianFermat.Exact.character_nonzero
#print axioms GaussianFermat.Exact.ordinary_nonzero
#print axioms GaussianFermat.Exact.scale_unit
#print axioms GaussianFermat.Arithmetic.paper29
#check GaussianFermat.Arithmetic.paper29
