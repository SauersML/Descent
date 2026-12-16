/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.PopGen.LDDecayTheory
import Descent.Portability.TransportCoordinates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

assert_below Descent.Decision Descent.Program

/-!
# How well neighbours tag a variant that arose once

A variant that arose by one mutation sits on one branch of the local genealogy.  Every
nucleotide variant whose mutation fell on the same branch is carried by the same
chromosomes, and tags it perfectly until recombination separates them.  Tagging is then a
race: mutation puts tags on the branch, recombination since the variant arose breaks them.
This module solves that race.

## The model

* A same-branch tag starts with correlation `1` to the variant.  Its disequilibrium decays by
  `1 - c` per generation (`PopGen.ldRecurrence`), so after `t` generations at recombination
  fraction `c` the correlation is `(1 - c) ^ t`: `sameBranch_retention`.  At distance `x` with
  recombination rate `r` per unit distance this is `exp (-(r t) x)`.
* Correlations multiply along the chromosome: two loci keep their association only if every
  interval between them does.  This is the chain hypothesis of `IsLeftTag` and `IsRightTag`.
* Same-branch mutations fall uniformly at rate `m = μ ℓ` per unit distance, with `μ` the
  mutation rate and `ℓ` the length of the branch in generations, so the nearest one on each
  side is at an exponential distance.  This is for sequenced cohorts, where every such
  mutation is typed.  If only a random share `π` of them is, `μ` becomes `π μ`.

The frequencies of the variant and its tags are held fixed; drift moves the realised `r²`
around these values.  This is not a law for the average `r²` of two arbitrary loci at a
distance, which `PopGen.LDDecayTheory` treats and which is not exponential: it is conditional
on both mutations sharing a branch.

## Results

* `flanks_screen_farther_tags`: only the nearest same-branch tag on each side matters.  No
  linear combination of farther ones adds anything.
* `flanks_attain`: the share of the variant's variance the two flanks leave untagged is
  `(1 - A) (1 - B) / (1 - A B)`, with `A` and `B` their squared correlations with it.
* `integral_untagged_eq`: averaged over the positions of the flanks the untagged share is
  `expectedUntagged k = ∑ₙ (k / ((k + n) (k + n + 1)))²` with the single number
  `k = m / (2 r t) = μ ℓ / (2 r t)`.
* `expectedUntagged_eq`: in closed form it is `2 k² ψ₁(k) - 2 k - 1`, with
  `ψ₁(k) = ∑ₙ 1 / (k + n)²` the trigamma function.
* `expectedUntagged_mem_Icc`: `1 / (k + 1)² ≤ expectedUntagged k ≤ 1 / (k + 1)`.  The upper
  end is the untagged share with a tag on one side only (`integral_flank_zero`).

Variants on other branches are left out.  They can only improve a linear prediction, so
within this model `expectedUntagged` is a ceiling on the mean untagged share, and in regions
of high recombination a loose one.  `HaplotypeTags` says what all typed sites can do
together.  For a variant that arose more than once see `RecurrentVariantTags`.

VanLiere and Rosenberg (2008), Theoretical Population Biology 74:130-137, bound `r²` by the
two allele frequencies.  That bound is `1` for a same-branch tag, which is why the race and
not the frequency decides here.

## Empirical status

UNTESTED as a statement about genomes.  The bodies are a regression identity and an integral;
that a cohort's variants follow the model is an empirical claim nothing here measures.
-/

namespace Descent.Portability.FlankingTags

open Foundations MeasureTheory Set Filter Topology

noncomputable section

/-! ### Retention along one branch -/

/-- A tag on the same branch starts at correlation `1`, and its disequilibrium decays by
`1 - c` per generation: after `t` generations the correlation is `(1 - c) ^ t`. -/
theorem sameBranch_retention (c : ℝ) (t : ℕ) {v : ℝ} (hv : v ≠ 0) :
    PopGen.ldRecurrence c v t / v = (1 - c) ^ t := by
  rw [PopGen.ld_decay_closed_form, mul_div_assoc, div_self hv, mul_one]

/-! ### Two flanking tags -/

section Flanks

variable {Ω : Type*}

/-- Share of a variant's variance left untagged by its two nearest same-branch tags, whose
squared correlations with it are `A` and `B`. -/
def untaggedByFlanks (A B : ℝ) : ℝ := (1 - A) * (1 - B) / (1 - A * B)

/-- `T` lies beyond the left flank `L` of the variant `Z`: it is associated with everything
to the right of `L` only through `L`. -/
def IsLeftTag (E : ExpFunctional Ω) (Z L R : Ω → ℝ) (a b : ℝ) (T : Ω → ℝ) : Prop :=
  E (fun ω ↦ T ω * Z ω) = E (fun ω ↦ T ω * L ω) * a ∧
    E (fun ω ↦ T ω * R ω) = E (fun ω ↦ T ω * L ω) * (a * b)

/-- `T` lies beyond the right flank `R` of the variant `Z`. -/
def IsRightTag (E : ExpFunctional Ω) (Z L R : Ω → ℝ) (a b : ℝ) (T : Ω → ℝ) : Prop :=
  E (fun ω ↦ T ω * Z ω) = E (fun ω ↦ T ω * R ω) * b ∧
    E (fun ω ↦ T ω * L ω) = E (fun ω ↦ T ω * R ω) * (a * b)

/-- The left flank is itself such a tag. -/
theorem isLeftTag_left {E : ExpFunctional Ω} {Z L R : Ω → ℝ} {a b : ℝ}
    (hL : E (fun ω ↦ L ω * L ω) = 1) (hLZ : E (fun ω ↦ L ω * Z ω) = a)
    (hLR : E (fun ω ↦ L ω * R ω) = a * b) : IsLeftTag E Z L R a b L :=
  ⟨by rw [hLZ, hL, one_mul], by rw [hLR, hL, one_mul]⟩

/-- The right flank is itself such a tag. -/
theorem isRightTag_right {E : ExpFunctional Ω} {Z L R : Ω → ℝ} {a b : ℝ}
    (hR : E (fun ω ↦ R ω * R ω) = 1) (hRZ : E (fun ω ↦ R ω * Z ω) = b)
    (hRL : E (fun ω ↦ R ω * L ω) = a * b) : IsRightTag E Z L R a b R :=
  ⟨by rw [hRZ, hR, one_mul], by rw [hRL, hR, one_mul]⟩

/-- Weight of the left flank in the best linear prediction from both flanks. -/
def leftWeight (a b : ℝ) : ℝ := a * (1 - b ^ 2) / (1 - a ^ 2 * b ^ 2)

/-- What the two flanks leave of the variant. -/
def flankResidual (Z L R : Ω → ℝ) (a b : ℝ) : Ω → ℝ :=
  fun ω ↦ Z ω - leftWeight a b * L ω - leftWeight b a * R ω

theorem flankResidual_expand (E : ExpFunctional Ω) (Z L R T : Ω → ℝ) (a b : ℝ) :
    E (fun ω ↦ T ω * flankResidual Z L R a b ω)
      = E (fun ω ↦ T ω * Z ω) - leftWeight a b * E (fun ω ↦ T ω * L ω)
        - leftWeight b a * E (fun ω ↦ T ω * R ω) := by
  have hsplit : (fun ω ↦ T ω * flankResidual Z L R a b ω)
      = (fun ω ↦ T ω * Z ω) - (leftWeight a b) • (fun ω ↦ T ω * L ω)
        - (leftWeight b a) • (fun ω ↦ T ω * R ω) := by
    funext ω
    simp only [flankResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, E.eval_sub, E.eval_sub, E.smul_eval, E.smul_eval]

/-- The weights solve the normal equations of the two flanks. -/
theorem leftWeight_add {a b : ℝ} (hab : a ^ 2 * b ^ 2 ≠ 1) :
    leftWeight a b + leftWeight b a * (a * b) = a := by
  have hden : 1 - a ^ 2 * b ^ 2 ≠ 0 := fun hzero ↦ hab (by linarith)
  have hden' : 1 - b ^ 2 * a ^ 2 ≠ 0 := by rwa [mul_comm (b ^ 2)]
  unfold leftWeight
  field_simp
  ring

/-- **Nothing beyond a flank reaches the residual.** -/
theorem flankResidual_orthogonal (E : ExpFunctional Ω) (Z L R T : Ω → ℝ) {a b : ℝ}
    (hab : a ^ 2 * b ^ 2 ≠ 1) (hT : IsLeftTag E Z L R a b T ∨ IsRightTag E Z L R a b T) :
    E (fun ω ↦ T ω * flankResidual Z L R a b ω) = 0 := by
  rw [flankResidual_expand]
  have hleft := leftWeight_add hab
  have hright : leftWeight b a + leftWeight a b * (b * a) = b :=
    leftWeight_add (by rwa [mul_comm (b ^ 2)])
  rcases hT with ⟨hZ, hR⟩ | ⟨hZ, hL⟩
  · rw [hZ, hR]
    linear_combination (-E (fun ω ↦ T ω * L ω)) * hleft
  · rw [hZ, hL]
    linear_combination (-E (fun ω ↦ T ω * R ω)) * hright

variable {E : ExpFunctional Ω} {Z L R : Ω → ℝ} {a b : ℝ}

/-- **The two flanks leave exactly `(1 - a²) (1 - b²) / (1 - a² b²)`.**  All three loci are
standardised; `a` and `b` are the correlations of the flanks with the variant, and the flanks
are associated with each other only through it. -/
theorem flanks_attain (hZ : E (fun ω ↦ Z ω * Z ω) = 1) (hL : E (fun ω ↦ L ω * L ω) = 1)
    (hR : E (fun ω ↦ R ω * R ω) = 1) (hLZ : E (fun ω ↦ L ω * Z ω) = a)
    (hRZ : E (fun ω ↦ R ω * Z ω) = b) (hLR : E (fun ω ↦ L ω * R ω) = a * b)
    (hab : a ^ 2 * b ^ 2 ≠ 1) :
    E (fun ω ↦ flankResidual Z L R a b ω ^ 2) = untaggedByFlanks (a ^ 2) (b ^ 2) := by
  have hleft : E (fun ω ↦ L ω * flankResidual Z L R a b ω) = 0 :=
    flankResidual_orthogonal E Z L R L hab (Or.inl (isLeftTag_left hL hLZ hLR))
  have hRL : E (fun ω ↦ R ω * L ω) = a * b := by
    rw [← hLR]
    exact congrArg E (funext fun ω ↦ mul_comm _ _)
  have hright : E (fun ω ↦ R ω * flankResidual Z L R a b ω) = 0 :=
    flankResidual_orthogonal E Z L R R hab (Or.inr (isRightTag_right hR hRZ hRL))
  have hsquare : (fun ω ↦ flankResidual Z L R a b ω ^ 2)
      = (fun ω ↦ Z ω * flankResidual Z L R a b ω)
        - (leftWeight a b) • (fun ω ↦ L ω * flankResidual Z L R a b ω)
        - (leftWeight b a) • (fun ω ↦ R ω * flankResidual Z L R a b ω) := by
    funext ω
    simp only [flankResidual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hZL : E (fun ω ↦ Z ω * L ω) = a := by
    rw [← hLZ]
    exact congrArg E (funext fun ω ↦ mul_comm _ _)
  have hZR : E (fun ω ↦ Z ω * R ω) = b := by
    rw [← hRZ]
    exact congrArg E (funext fun ω ↦ mul_comm _ _)
  rw [hsquare, E.eval_sub, E.eval_sub, E.smul_eval, E.smul_eval, hleft, hright,
    flankResidual_expand, hZ, hZL, hZR]
  have hden : 1 - a ^ 2 * b ^ 2 ≠ 0 := fun hzero ↦ hab (by linarith)
  have hden' : 1 - b ^ 2 * a ^ 2 ≠ 0 := by rwa [mul_comm (b ^ 2)]
  unfold leftWeight untaggedByFlanks
  field_simp
  ring

/-- **The nearest same-branch tag on each side screens all others.**  No linear combination
of any family of tags beyond the flanks, the flanks included, predicts the variant better
than the two flanks do. -/
theorem flanks_screen_farther_tags {J : Type*} [Fintype J] [DecidableEq J]
    (hZ : E (fun ω ↦ Z ω * Z ω) = 1) (hL : E (fun ω ↦ L ω * L ω) = 1)
    (hR : E (fun ω ↦ R ω * R ω) = 1) (hLZ : E (fun ω ↦ L ω * Z ω) = a)
    (hRZ : E (fun ω ↦ R ω * Z ω) = b) (hLR : E (fun ω ↦ L ω * R ω) = a * b)
    (hab : a ^ 2 * b ^ 2 ≠ 1) (X : Ω → J → ℝ)
    (hX : ∀ j, IsLeftTag E Z L R a b (fun ω ↦ X ω j) ∨ IsRightTag E Z L R a b (fun ω ↦ X ω j))
    (w : J → ℝ) :
    untaggedByFlanks (a ^ 2) (b ^ 2) ≤ expMse E Z (linScore w X) := by
  set res := flankResidual Z L R a b with hres
  have hRL : E (fun ω ↦ R ω * L ω) = a * b := by
    rw [← hLR]
    exact congrArg E (funext fun ω ↦ mul_comm _ _)
  have hleft : E (fun ω ↦ L ω * res ω) = 0 :=
    flankResidual_orthogonal E Z L R L hab (Or.inl (isLeftTag_left hL hLZ hLR))
  have hright : E (fun ω ↦ R ω * res ω) = 0 :=
    flankResidual_orthogonal E Z L R R hab (Or.inr (isRightTag_right hR hRZ hRL))
  have hscore : E (fun ω ↦ dot w (X ω) * res ω) = 0 := by
    rw [TransportCoordinates.crossMoment_dot]
    have hzero : TransportCoordinates.crossMomentVector E X res = 0 := by
      funext j
      exact flankResidual_orthogonal E Z L R (fun ω ↦ X ω j) hab (hX j)
    rw [hzero, TransportCoordinates.dot_zero_right]
  set d : Ω → ℝ := fun ω ↦ leftWeight a b * L ω + leftWeight b a * R ω - dot w (X ω) with hd
  have hcross : E (fun ω ↦ d ω * res ω) = 0 := by
    have hsplit : (fun ω ↦ d ω * res ω)
        = (leftWeight a b) • (fun ω ↦ L ω * res ω) + (leftWeight b a) • (fun ω ↦ R ω * res ω)
          - (fun ω ↦ dot w (X ω) * res ω) := by
      funext ω
      simp only [hd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, E.eval_sub, E.add_eval, E.smul_eval, E.smul_eval, hleft, hright, hscore]
    ring
  have hsum : (fun ω ↦ (Z ω - linScore w X ω) ^ 2)
      = (fun ω ↦ res ω ^ 2) + (2 : ℝ) • (fun ω ↦ d ω * res ω) + (fun ω ↦ d ω ^ 2) := by
    funext ω
    simp only [hd, hres, flankResidual, linScore, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd_nonneg : 0 ≤ E (fun ω ↦ d ω ^ 2) := E.nonneg_eval _ fun ω ↦ sq_nonneg _
  unfold expMse
  rw [hsum, E.add_eval, E.add_eval, E.smul_eval, hcross,
    flanks_attain hZ hL hR hLZ hRZ hLR hab]
  linarith

end Flanks

/-! ### Averaging over the positions of the tags -/

/-- The chance that a mixed geometric variable takes the value `n`: with a squared
correlation `A` whose law has `P(A ≤ s) = s ^ k`, this is the mean of `(1 - A) A ^ n`. -/
def raceWeight (k : ℝ) (n : ℕ) : ℝ := k / ((k + n) * (k + n + 1))

/-- Mean untagged share of a variant that arose once, when same-branch mutations and
recombination since it arose race at the ratio `k = μ ℓ / (2 r t)`. -/
def expectedUntagged (k : ℝ) : ℝ := ∑' n, raceWeight k n ^ 2

theorem raceWeight_nonneg {k : ℝ} (hk : 0 < k) (n : ℕ) : 0 ≤ raceWeight k n := by
  unfold raceWeight
  positivity

theorem raceWeight_eq_sub {k : ℝ} (hk : 0 < k) (n : ℕ) :
    raceWeight k n = k / (k + n) - k / (k + (n + 1 : ℕ)) := by
  have h₁ : k + (n : ℝ) ≠ 0 := by positivity
  have h₂ : k + (n : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : k + ((n : ℝ) + 1) ≠ 0 := by positivity
  unfold raceWeight
  push_cast
  field_simp
  ring

/-- The race weights are a probability law on the natural numbers. -/
theorem hasSum_raceWeight {k : ℝ} (hk : 0 < k) : HasSum (raceWeight k) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (raceWeight_nonneg hk)]
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, raceWeight k n = 1 - k / (k + N) := by
    intro N
    simp_rw [raceWeight_eq_sub hk]
    rw [Finset.sum_range_sub' (fun n : ℕ ↦ k / (k + n))]
    simp [div_self hk.ne']
  simp_rw [hpartial]
  have hgrow : Tendsto (fun N : ℕ ↦ k + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  simpa using (hgrow.const_div_atTop k).const_sub 1

theorem raceWeight_zero {k : ℝ} (hk : 0 < k) : raceWeight k 0 = 1 / (k + 1) := by
  unfold raceWeight
  have h₁ : k ≠ 0 := hk.ne'
  have h₂ : k + 1 ≠ 0 := by positivity
  simp only [Nat.cast_zero, add_zero]
  field_simp

theorem raceWeight_le_zero {k : ℝ} (hk : 0 < k) (n : ℕ) :
    raceWeight k n ≤ raceWeight k 0 := by
  unfold raceWeight
  apply div_le_div_of_nonneg_left hk.le (by positivity)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [Nat.cast_zero, add_zero]
  nlinarith

theorem summable_raceWeight_sq {k : ℝ} (hk : 0 < k) :
    Summable fun n ↦ raceWeight k n ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((hasSum_raceWeight hk).summable.mul_left (raceWeight k 0))
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (raceWeight_le_zero hk n) (raceWeight_nonneg hk n)

/-- **The race in one inequality.**  `1 / (k + 1)² ≤ expectedUntagged k ≤ 1 / (k + 1)`. -/
theorem expectedUntagged_mem_Icc {k : ℝ} (hk : 0 < k) :
    expectedUntagged k ∈ Set.Icc ((1 / (k + 1)) ^ 2) (1 / (k + 1)) := by
  have hsum := summable_raceWeight_sq hk
  constructor
  · have hfirst := hsum.le_tsum 0 fun n _ ↦ sq_nonneg (raceWeight k n)
    rwa [raceWeight_zero hk] at hfirst
  · have hbound : ∑' n, raceWeight k n ^ 2 ≤ ∑' n, raceWeight k 0 * raceWeight k n := by
      refine hsum.tsum_le_tsum (fun n ↦ ?_)
        ((hasSum_raceWeight hk).summable.mul_left (raceWeight k 0))
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (raceWeight_le_zero hk n) (raceWeight_nonneg hk n)
    rw [tsum_mul_left, (hasSum_raceWeight hk).tsum_eq, mul_one, raceWeight_zero hk] at hbound
    exact hbound

theorem share_mul_share {k : ℝ} (n : ℕ) :
    k / (k + n) * (k / (k + (n + 1 : ℕ))) = k * raceWeight k n := by
  unfold raceWeight
  push_cast
  rw [div_mul_div_comm, ← add_assoc, mul_div_assoc]

theorem summable_share_sq {k : ℝ} (hk : 0 < k) :
    Summable fun n : ℕ ↦ (k / (k + n)) ^ 2 := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((hasSum_raceWeight hk).summable.mul_left k)
  show (k / (k + ((n + 1 : ℕ) : ℝ))) ^ 2 ≤ k * raceWeight k n
  rw [← share_mul_share n, pow_two]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply div_le_div_of_nonneg_left hk.le (by positivity)
  push_cast
  linarith

/-- **The race in closed form.**  `∑ₙ (k / (k + n))²` is `k² ψ₁(k)`, with `ψ₁` the trigamma
function, so the mean untagged share is `2 k² ψ₁(k) - 2 k - 1`. -/
theorem expectedUntagged_eq {k : ℝ} (hk : 0 < k) :
    expectedUntagged k = 2 * ∑' n : ℕ, (k / (k + n)) ^ 2 - 2 * k - 1 := by
  have hsum := summable_share_sq hk
  have hshift : Summable fun n : ℕ ↦ (k / (k + (n + 1 : ℕ))) ^ 2 :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (k / (k + n)) ^ 2) 1).mpr hsum
  have hfirst := hsum.tsum_eq_zero_add
  simp only [Nat.cast_zero, add_zero, div_self hk.ne', one_pow] at hfirst
  have hterm : ∀ n : ℕ, raceWeight k n ^ 2
      = (k / (k + n)) ^ 2 + (k / (k + (n + 1 : ℕ))) ^ 2 - 2 * k * raceWeight k n := by
    intro n
    have hprod := share_mul_share (k := k) n
    rw [raceWeight_eq_sub hk n] at hprod ⊢
    linear_combination (-2) * hprod
  have hrace := hasSum_raceWeight hk
  unfold expectedUntagged
  simp_rw [hterm]
  rw [(hsum.add hshift).tsum_sub (hrace.summable.mul_left (2 * k)), hsum.tsum_add hshift,
    tsum_mul_left, hrace.tsum_eq]
  linarith [hfirst]

/-- One flank at an exponential distance with rate `m`, whose squared correlation decays at
rate `2 s` with `s = r t`, contributes the integrand `(1 - A) A ^ n`. -/
def flankTerm (m s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * s) * x)) * Real.exp (-(2 * s) * x) ^ n * (m * Real.exp (-m * x))

theorem flankTerm_eq (m s : ℝ) (n : ℕ) (x : ℝ) :
    flankTerm m s n x = m * Real.exp (-(m + 2 * s * n) * x)
      - m * Real.exp (-(m + 2 * s * (n + 1)) * x) := by
  have h₁ : Real.exp (-(m + 2 * s * n) * x)
      = Real.exp (-(2 * s) * x) ^ n * Real.exp (-m * x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (-(m + 2 * s * (n + 1)) * x)
      = Real.exp (-(2 * s) * x) * Real.exp (-(2 * s) * x) ^ n * Real.exp (-m * x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold flankTerm
  rw [h₁, h₂]
  ring

variable {m s : ℝ}

theorem flankTerm_nonneg (hm : 0 < m) (hs : 0 < s) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ flankTerm m s n x := by
  have hle : Real.exp (-(2 * s) * x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_pos hs hx]
  unfold flankTerm
  exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (Real.exp_pos _).le n))
    (mul_nonneg hm.le (Real.exp_pos _).le)

theorem flankTerm_integrableOn (hm : 0 < m) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (flankTerm m s n) (Ioi 0) := by
  have h₁ : -(m + 2 * s * n) < 0 := by
    have : 0 ≤ 2 * s * n := by positivity
    linarith
  have h₂ : -(m + 2 * s * (n + 1)) < 0 := by
    have : 0 ≤ 2 * s * ((n : ℝ) + 1) := by positivity
    linarith
  have hint := ((integrableOn_exp_mul_Ioi h₁ 0).const_mul m).sub
    ((integrableOn_exp_mul_Ioi h₂ 0).const_mul m)
  refine hint.congr ?_
  exact Eventually.of_forall fun x ↦ (flankTerm_eq m s n x).symm

/-- The mean of `(1 - A) A ^ n` over the position of one flank. -/
theorem integral_flankTerm (hm : 0 < m) (hs : 0 < s) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), flankTerm m s n x = raceWeight (m / (2 * s)) n := by
  have h₁ : -(m + 2 * s * n) < 0 := by
    have : 0 ≤ 2 * s * n := by positivity
    linarith
  have h₂ : -(m + 2 * s * (n + 1)) < 0 := by
    have : 0 ≤ 2 * s * ((n : ℝ) + 1) := by positivity
    linarith
  simp_rw [flankTerm_eq]
  rw [integral_sub ((integrableOn_exp_mul_Ioi h₁ 0).const_mul m)
    ((integrableOn_exp_mul_Ioi h₂ 0).const_mul m), integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi h₁, integral_exp_mul_Ioi h₂]
  have hd₁ : m + 2 * s * n ≠ 0 := by linarith
  have hd₂ : m + 2 * s * (n + 1) ≠ 0 := by linarith
  have hs' := hs.ne'
  have he₁ : m / (2 * s) + n = (m + 2 * s * n) / (2 * s) := by field_simp
  have he₂ : (m + 2 * s * n) / (2 * s) + 1 = (m + 2 * s * (n + 1)) / (2 * s) := by
    field_simp
    ring
  unfold raceWeight
  rw [he₁, he₂]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **A tag on one side only.**  Its mean untagged share is `1 / (k + 1)`. -/
theorem integral_flank_zero (hm : 0 < m) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(2 * s) * x)) * (m * Real.exp (-m * x))
      = 1 / (m / (2 * s) + 1) := by
  rw [← raceWeight_zero (div_pos hm (by positivity)), ← integral_flankTerm hm hs 0]
  simp [flankTerm]

/-- For flanks at positive distances the untagged share is a geometric series. -/
theorem hasSum_untaggedByFlanks (hs : 0 < s) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun n ↦ flankTerm m s n x * flankTerm m s n y)
      (untaggedByFlanks (Real.exp (-(2 * s) * x)) (Real.exp (-(2 * s) * y))
        * (m * Real.exp (-m * x)) * (m * Real.exp (-m * y))) := by
  have hlt : ∀ {v : ℝ}, 0 < v → Real.exp (-(2 * s) * v) < 1 := fun {v} hv ↦ by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos hs hv]
  have hx₀ := (Real.exp_pos (-(2 * s) * x)).le
  have hy₀ := (Real.exp_pos (-(2 * s) * y)).le
  have hx₁ := hlt hx
  have hy₁ := hlt hy
  unfold flankTerm untaggedByFlanks
  generalize Real.exp (-(2 * s) * x) = A at hx₀ hx₁ ⊢
  generalize Real.exp (-(2 * s) * y) = B at hy₀ hy₁ ⊢
  generalize m * Real.exp (-m * x) = p
  generalize m * Real.exp (-m * y) = q
  have hAB : A * B < 1 := by nlinarith
  have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg hx₀ hy₀) hAB).mul_left
    ((1 - A) * (1 - B) * (p * q))
  convert hgeom using 1
  · funext n
    rw [mul_pow]
    ring
  · rw [div_eq_mul_inv]
    ring

/-- **The race, solved.**  Same-branch mutations at rate `m = μ ℓ` per unit distance and
recombination `s = r t` per unit distance since the variant arose leave, on average over the
positions of the nearest tags, the share `expectedUntagged (m / (2 s))` untagged. -/
theorem integral_untagged_eq (hm : 0 < m) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        untaggedByFlanks (Real.exp (-(2 * s) * x)) (Real.exp (-(2 * s) * y))
          * (m * Real.exp (-m * x)) * (m * Real.exp (-m * y))
      = expectedUntagged (m / (2 * s)) := by
  have hk : 0 < m / (2 * s) := div_pos hm (by positivity)
  have hnorm : ∀ n, ∫ y in Ioi (0 : ℝ), ‖flankTerm m s n y‖ = raceWeight (m / (2 * s)) n := by
    intro n
    rw [← integral_flankTerm hm hs n]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      Real.norm_of_nonneg (flankTerm_nonneg hm hs n hy)
  have hinner : ∀ x ∈ Ioi (0 : ℝ), (∫ y in Ioi (0 : ℝ),
        untaggedByFlanks (Real.exp (-(2 * s) * x)) (Real.exp (-(2 * s) * y))
          * (m * Real.exp (-m * x)) * (m * Real.exp (-m * y)))
      = ∑' n, flankTerm m s n x * raceWeight (m / (2 * s)) n := by
    intro x hx
    have hterm : Summable fun n ↦ flankTerm m s n x := by
      have hgeom := (hasSum_untaggedByFlanks (m := m) hs hx hx).summable
      have hlt : Real.exp (-(2 * s) * x) < 1 := by
        rw [Real.exp_lt_one_iff]
        nlinarith [mul_pos hs (mem_Ioi.mp hx)]
      exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
        (1 - Real.exp (-(2 * s) * x))).mul_right (m * Real.exp (-m * x))
    have hsummable : Summable fun n ↦
        ∫ y in Ioi (0 : ℝ), ‖flankTerm m s n x * flankTerm m s n y‖ := by
      simp_rw [norm_mul, integral_const_mul, hnorm]
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (norm_nonneg _) (raceWeight_nonneg hk n)) (fun n ↦ ?_)
        (hterm.norm.mul_right (raceWeight (m / (2 * s)) 0))
      exact mul_le_mul_of_nonneg_left (raceWeight_le_zero hk n) (norm_nonneg _)
    have hexchange := integral_tsum_of_summable_integral_norm
      (fun n ↦ (flankTerm_integrableOn hm hs n).integrable.const_mul (flankTerm m s n x))
      hsummable
    calc (∫ y in Ioi (0 : ℝ),
          untaggedByFlanks (Real.exp (-(2 * s) * x)) (Real.exp (-(2 * s) * y))
            * (m * Real.exp (-m * x)) * (m * Real.exp (-m * y)))
        = ∫ y in Ioi (0 : ℝ), ∑' n, flankTerm m s n x * flankTerm m s n y :=
          setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
            (hasSum_untaggedByFlanks hs hx hy).tsum_eq.symm
      _ = ∑' n, flankTerm m s n x * raceWeight (m / (2 * s)) n := by
          rw [← hexchange]
          simp_rw [integral_const_mul, integral_flankTerm hm hs]
  have hsummable : Summable fun n ↦
      ∫ x in Ioi (0 : ℝ), ‖flankTerm m s n x * raceWeight (m / (2 * s)) n‖ := by
    have hsquare := summable_raceWeight_sq hk
    refine hsquare.congr fun n ↦ ?_
    simp_rw [norm_mul, integral_mul_const, hnorm, Real.norm_of_nonneg (raceWeight_nonneg hk n)]
    exact pow_two _
  have hexchange := integral_tsum_of_summable_integral_norm
    (fun n ↦ (flankTerm_integrableOn hm hs n).integrable.mul_const (raceWeight (m / (2 * s)) n))
    hsummable
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, ← hexchange]
  simp_rw [integral_mul_const, integral_flankTerm hm hs]
  exact tsum_congr fun n ↦ (pow_two _).symm

end

end Descent.Portability.FlankingTags
