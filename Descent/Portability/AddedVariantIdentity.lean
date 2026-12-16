/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Core.Ratios
import Mathlib.MeasureTheory.Integral.Bochner.Basic

assert_below Descent.Decision Descent.Program

/-!
# Telling a causal variant from its tags

`AddedVariantGain` and `AddedVariantEffect` read the data linearly.  When effects are sparse
the data must also say **which** of several associated variants is the causal one.  A typed
causal variant brings its untagged part into the score only with the posterior weight it
receives against its own tags.

`κ` is a finite set of candidates, `prior k` the prior probability that `k` is the causal one
and `density k` the law of the data in that case.

* `mean_posteriorWeight_ge_prior`: when `j` is causal, the average posterior weight on `j` is
  at least its prior weight, whatever the disequilibrium and the strength of the signal.
* `posteriorWeight_eq_share_of_copies`: candidates that the data cannot tell apart split the
  weight in proportion to their priors, for every data set.

Applied to a causal variant and its equally likely perfect tags, `m` of them, the average
weight is therefore never below `1 / (m + 1)`, and equal to it when nothing tells them apart.
As tagging becomes perfect the recovered share of a sparse effect levels off there: it neither
vanishes, as it does with neighbours of free effects, nor stays at the value of a variant
without tags.

That the expected posterior probability of the truth is no smaller than its prior probability
is known: it follows from Theorem 3 of Good (1965, A List of Properties of Bayes-Turing
Factors), and Francetich and Kreps (2014, Bayesian Inference Does Not Lead You Astray... On
Average) state and prove it for finitely many outcomes.  The proof here, for densities, is
the pointwise inequality `f² / g ≥ 2 f - g`.

## Empirical status

None. The bodies are Bayes' rule and one integral inequality.
-/

namespace Descent.Portability.AddedVariantIdentity

open MeasureTheory

noncomputable section

variable {κ : Type*} [Fintype κ] {X : Type*}

/-- Marginal density of the data over all candidates. -/
def mixture (prior : κ → ℝ) (density : κ → X → ℝ) (x : X) : ℝ := ∑ k, prior k * density k x

/-- Posterior probability that candidate `j` is the causal one. -/
def posteriorWeight (prior : κ → ℝ) (density : κ → X → ℝ) (j : κ) (x : X) : ℝ :=
  prior j * density j x / mixture prior density x

variable {prior : κ → ℝ} {density : κ → X → ℝ}

/-- The posterior weight is the candidate's share of the evidence against all others. -/
theorem posteriorWeight_eq_share (prior : κ → ℝ) (density : κ → X → ℝ) (j : κ) (x : X) :
    posteriorWeight prior density j x
      = Core.share (prior j * density j x)
          (mixture prior density x - prior j * density j x) := by
  unfold posteriorWeight Core.share
  rw [add_sub_cancel]

theorem mixture_ge (hprior : ∀ k, 0 ≤ prior k) (hdensity : ∀ k x, 0 ≤ density k x) (j : κ)
    (x : X) : prior j * density j x ≤ mixture prior density x :=
  Finset.single_le_sum (f := fun k ↦ prior k * density k x)
    (fun k _ ↦ mul_nonneg (hprior k) (hdensity k x)) (Finset.mem_univ j)

/-- A posterior weight is a probability. -/
theorem posteriorWeight_mem_Icc (hprior : ∀ k, 0 ≤ prior k) (hdensity : ∀ k x, 0 ≤ density k x)
    (j : κ) (x : X) : posteriorWeight prior density j x ∈ Set.Icc (0 : ℝ) 1 := by
  have hterm := mul_nonneg (hprior j) (hdensity j x)
  have hle := mixture_ge hprior hdensity j x
  exact ⟨div_nonneg hterm (hterm.trans hle), div_le_one_of_le₀ hle (hterm.trans hle)⟩

/-- Pointwise core: weight times density is at least the prior times `2 f - g`. -/
theorem posteriorWeight_mul_ge (hprior : ∀ k, 0 ≤ prior k)
    (hdensity : ∀ k x, 0 ≤ density k x) {j : κ} (hj : 0 < prior j) (x : X) :
    prior j * (2 * density j x - mixture prior density x)
      ≤ posteriorWeight prior density j x * density j x := by
  have hf := hdensity j x
  have hle := mixture_ge hprior hdensity j x
  unfold posteriorWeight
  generalize mixture prior density x = g at hle ⊢
  generalize density j x = f at hf hle ⊢
  have hterm := mul_nonneg hj.le hf
  rcases (hterm.trans hle).eq_or_lt with hzero | hpos
  · have hf0 : f = 0 := by
      have hprod : prior j * f = 0 := le_antisymm (by rw [hzero]; exact hle) hterm
      exact (mul_eq_zero.mp hprod).resolve_left hj.ne'
    rw [hf0, ← hzero]
    simp
  · rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [mul_nonneg hj.le (sq_nonneg (f - g))]

/-- **Perfect copies split the weight by their priors.**  If every candidate gives the data
the same density at `x`, the posterior weights are the prior weights. -/
theorem posteriorWeight_eq_share_of_copies (hsum : ∑ k, prior k = 1) {j : κ} {x : X}
    (hcopies : ∀ k, density k x = density j x) (hpos : density j x ≠ 0) :
    posteriorWeight prior density j x = prior j := by
  have hmix : mixture prior density x = density j x :=
    calc ∑ k, prior k * density k x = ∑ k, prior k * density j x :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hcopies k]
      _ = density j x := by rw [← Finset.sum_mul, hsum, one_mul]
  unfold posteriorWeight
  rw [hmix, mul_div_assoc, div_self hpos, mul_one]

variable [MeasurableSpace X] {ν : Measure X}

/-- **The causal variant keeps at least its prior weight.**  When `j` is the causal
candidate, the average over data sets of its posterior weight is at least its prior weight. -/
theorem mean_posteriorWeight_ge_prior (hprior : ∀ k, 0 ≤ prior k) (hsum : ∑ k, prior k = 1)
    (hdensity : ∀ k x, 0 ≤ density k x) (hint : ∀ k, Integrable (density k) ν)
    (hone : ∀ k, ∫ x, density k x ∂ν = 1) (j : κ) :
    prior j ≤ ∫ x, posteriorWeight prior density j x * density j x ∂ν := by
  rcases (hprior j).eq_or_lt with hzero | hj
  · rw [← hzero]
    exact integral_nonneg fun x ↦
      mul_nonneg (posteriorWeight_mem_Icc hprior hdensity j x).1 (hdensity j x)
  have hterm : ∀ k ∈ Finset.univ, Integrable (fun x ↦ prior k * density k x) ν := fun k _ ↦
    (hint k).const_mul _
  have hmix : Integrable (mixture prior density) ν := integrable_finset_sum _ hterm
  have hmix_one : ∫ x, mixture prior density x ∂ν = 1 := by
    unfold mixture
    rw [integral_finset_sum _ hterm]
    simp only [integral_const_mul, hone, mul_one, hsum]
  have hmeas : AEStronglyMeasurable
      (fun x ↦ posteriorWeight prior density j x * density j x) ν := by
    have hnum : AEMeasurable (fun x ↦ prior j * density j x) ν :=
      ((hint j).const_mul _).aestronglyMeasurable.aemeasurable
    exact ((hnum.div hmix.aestronglyMeasurable.aemeasurable).mul
      (hint j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hweighted : Integrable (fun x ↦ posteriorWeight prior density j x * density j x) ν := by
    refine (hint j).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨hnonneg, hle⟩ := posteriorWeight_mem_Icc hprior hdensity j x
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg (hdensity j x))]
    exact mul_le_of_le_one_left (hdensity j x) hle
  have hlower : ∫ x, prior j * (2 * density j x - mixture prior density x) ∂ν = prior j := by
    rw [integral_const_mul, integral_sub ((hint j).const_mul 2) hmix, integral_const_mul,
      hone, hmix_one]
    ring
  calc prior j = ∫ x, prior j * (2 * density j x - mixture prior density x) ∂ν := hlower.symm
    _ ≤ ∫ x, posteriorWeight prior density j x * density j x ∂ν :=
        integral_mono ((((hint j).const_mul 2).sub hmix).const_mul _) hweighted fun x ↦
          posteriorWeight_mul_ge hprior hdensity hj x

end

end Descent.Portability.AddedVariantIdentity
