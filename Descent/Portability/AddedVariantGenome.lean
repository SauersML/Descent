/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Portability.AddedVariantGain

assert_below Descent.Decision Descent.Program

/-!
# What a class of causal variants adds over a whole genome

`AddedVariantGain` treats one added variant in one region.  Here a class of variants -- all
structural variants that may matter for a trait, say -- is typed, one in each of `J` unlinked
regions with arbitrary neighbours.  The gains add up, and three numbers bound the total from
both sides:

* `V = ∑ⱼ hⱼ (1 - R²ⱼ)`, the part of the class's variance that typed neighbours do not tag
  (`untaggedVariance`);
* the number `|J|` of variants in the class;
* `τ = σ² / n`, the residual variance per person.

`genome_gain_mem_Icc`: `V² / (V + |J| τ) ≤ total gain ≤ V`.

The distribution of `R²` within the class and the effects of all neighbours drop out.  The
ceiling is reached with many people.  The floor is the ceiling times `V / (V + |J| τ)`, which
is near one as soon as the average untagged variance of a variant in the class exceeds the
residual variance per person.

`hⱼ` is the variance of the effect of variant `j` before the data are seen.  If it is not
known which variants are causal, `hⱼ` is the mean over causal and other variants and `|J|`
counts all of them.  The floor is then low for a sparse trait: these are linear scores, and
a score that picks out the causal variants does better.

`genome_gain_ge_sub` reads the floor as a difference: neighbours can cost the class at most
`|J| τ`, that is, one person's share of the residual variance for every variant in it.

`untaggedVariance_eq` writes `V` as the class's share of the variance times one minus its
variance-weighted mean `R²`.  The weights matter: a rare variant that is badly tagged counts
only as much as the trait's variance it carries.

`limit_gain_linked` is the ceiling without the assumption of unlinked regions: for
uncorrelated effects, linkage disequilibrium among the added variants themselves does not
change it.

## Empirical status

None. The bodies are linear algebra on supplied moments and an elementary inequality.
-/

namespace Descent.Portability.AddedVariantGenome

open Matrix AddedVariantGain Foundations

noncomputable section

/-! ### One region, read through its untagged variance -/

section Region

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} {τ h : ℝ} {u w : ι → ℝ}

/-- A typed variant adds at most its untagged variance. -/
theorem addedVariantGain_le_untagged (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    addedVariantGain B τ h u w ≤ h * (w ⬝ᵥ w) := by
  have hS : 0 ≤ h / τ := div_nonneg hh hτ.le
  have hp : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hr : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  refine (addedVariantGain_mem_Icc hB hτ hh hw huw).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ hh
  generalize h / τ = S at hS ⊢
  generalize u ⬝ᵥ u = r at hr ⊢
  generalize w ⬝ᵥ w = p at hp ⊢
  have he₁ : 0 < 1 + S * r := by positivity
  have he₂ : 0 < 1 + S * (r + p) := by positivity
  have hmono : r / (1 + S * r) ≤ (r + p) / (1 + S * (r + p)) := by
    rw [div_le_div_iff₀ he₁ he₂]
    nlinarith
  rw [mul_saturation_eq he₁.ne', mul_saturation_eq he₂.ne']
  linarith

/-- A typed variant adds at least `v² / (v + τ)`, with `v` its untagged variance. -/
theorem addedVariantGain_ge_untagged (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    (h * (w ⬝ᵥ w)) ^ 2 / (h * (w ⬝ᵥ w) + τ) ≤ addedVariantGain B τ h u w := by
  refine le_of_eq_of_le ?_ (addedVariantGain_mem_Icc hB hτ hh hw huw).1
  generalize w ⬝ᵥ w = p
  have hsat : Core.saturation (h / τ * p) = h * p / (h * p + τ) := by
    have hsplit : 1 + h / τ * p = (h * p + τ) / τ := by
      rw [add_div, div_self hτ.ne', div_mul_eq_mul_div, add_comm]
    unfold Core.saturation
    rw [hsplit, div_mul_eq_mul_div, div_div_div_cancel_right₀ hτ.ne']
  rw [hsat]
  ring

end Region

/-! ### The whole genome -/

section Genome

variable {J : Type*} [Fintype J] {ι : J → Type*} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)]

/-- The variance of a class of added variants that its typed neighbours leave untagged. -/
def untaggedVariance (h : J → ℝ) (w : ∀ j, ι j → ℝ) : ℝ := ∑ j, h j * (w j ⬝ᵥ w j)

/-- **The gain of a class of variants over a genome.**  For one typed variant in each of
`J` unlinked regions, whatever the neighbours and however unequal the tagging,
`V² / (V + |J| τ) ≤ ∑ⱼ gainⱼ ≤ V` with `V` the untagged variance of the class. -/
theorem genome_gain_mem_Icc (B : ∀ j, Matrix (ι j) (ι j) ℝ) {τ : ℝ} {h : J → ℝ}
    (u w : ∀ j, ι j → ℝ) (hB : ∀ j, (B j).PosSemidef) (hτ : 0 < τ) (hh : ∀ j, 0 ≤ h j)
    (hw : ∀ j, B j *ᵥ w j = 0) (huw : ∀ j, u j ⬝ᵥ w j = 0) :
    ∑ j, addedVariantGain (B j) τ (h j) (u j) (w j) ∈ Set.Icc
      (untaggedVariance h w ^ 2 / (untaggedVariance h w + Fintype.card J * τ))
      (untaggedVariance h w) := by
  have hv : ∀ j, 0 ≤ h j * (w j ⬝ᵥ w j) := fun j ↦
    mul_nonneg (hh j) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  constructor
  · have hsplit : untaggedVariance h w + Fintype.card J * τ
        = ∑ j, (h j * (w j ⬝ᵥ w j) + τ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    rw [hsplit]
    calc untaggedVariance h w ^ 2 / ∑ j, (h j * (w j ⬝ᵥ w j) + τ)
        ≤ ∑ j, (h j * (w j ⬝ᵥ w j)) ^ 2 / (h j * (w j ⬝ᵥ w j) + τ) :=
          Finset.sq_sum_div_le_sum_sq_div _ _ fun j _ ↦ by linarith [hv j]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦
          addedVariantGain_ge_untagged (hB j) hτ (hh j) (hw j) (huw j)
  · exact Finset.sum_le_sum fun j _ ↦
      addedVariantGain_le_untagged (hB j) hτ (hh j) (hw j) (huw j)

/-- **What neighbours can cost.**  The total gain falls short of the untagged variance of the
class by at most the residual variance per person for every variant in it. -/
theorem genome_gain_ge_sub (B : ∀ j, Matrix (ι j) (ι j) ℝ) {τ : ℝ} {h : J → ℝ}
    (u w : ∀ j, ι j → ℝ) (hB : ∀ j, (B j).PosSemidef) (hτ : 0 < τ) (hh : ∀ j, 0 ≤ h j)
    (hw : ∀ j, B j *ᵥ w j = 0) (huw : ∀ j, u j ⬝ᵥ w j = 0) :
    untaggedVariance h w - Fintype.card J * τ
      ≤ ∑ j, addedVariantGain (B j) τ (h j) (u j) (w j) := by
  refine le_trans ?_ (genome_gain_mem_Icc B u w hB hτ hh hw huw).1
  have hV : 0 ≤ untaggedVariance h w := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hh j) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hc : 0 ≤ (Fintype.card J : ℝ) * τ := by positivity
  generalize untaggedVariance h w = V at hV ⊢
  generalize (Fintype.card J : ℝ) * τ = c at hc ⊢
  rcases (add_nonneg hV hc).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    linarith
  · rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg c]

end Genome

section Limit

variable {J : Type*} [Fintype J]

/-- The untagged variance of a class is its variance times one minus its variance-weighted
mean tagging `R²`. -/
theorem untaggedVariance_eq (h r2 : J → ℝ) (hpos : ∑ j, h j ≠ 0) :
    ∑ j, h j * (1 - r2 j) = (∑ j, h j) * (1 - (∑ j, h j * r2 j) / ∑ j, h j) := by
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The ceiling with linked variants.**  `D` is the second-moment matrix of what typed
neighbours leave of each added variant.  Averaged over uncorrelated effects with variances
`h`, the variance they leave out of the score is `∑ⱼ hⱼ Dⱼⱼ`: disequilibrium among the added
variants drops out. -/
theorem limit_gain_linked {Θ : Type*} [DecidableEq J] (E : ExpFunctional Θ) (a : Θ → J → ℝ)
    (h : J → ℝ) (D : Matrix J J ℝ)
    (ha : ∀ i j, E (fun θ ↦ a θ i * a θ j) = if i = j then h i else 0) :
    E (fun θ ↦ a θ ⬝ᵥ (D *ᵥ a θ)) = ∑ j, h j * D j j := by
  have hexpand : (fun θ ↦ a θ ⬝ᵥ (D *ᵥ a θ))
      = ∑ i, ∑ j, D i j • (fun θ ↦ a θ i * a θ j) := by
    funext θ
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, ExpFunctional.eval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ExpFunctional.eval_sum]
  simp only [E.smul_eval, ha, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

end Limit

end

end Descent.Portability.AddedVariantGenome
