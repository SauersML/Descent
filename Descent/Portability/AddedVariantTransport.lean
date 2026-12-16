/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Portability.AddedVariantGain
import Descent.Portability.TransportCoordinates
import Descent.PopGen.LDDecayTheory

assert_below Descent.Decision Descent.Program

/-!
# What a typed causal variant adds in another population

A score is trained in a source population and read in a target population whose allele
frequencies and linkage disequilibrium differ; the causal effects are the same.  A causal
variant that is typed keeps its effect.  Its tags keep theirs only as far as the target's
linkage disequilibrium agrees with the source's.

* `best_weights_every_genotype`: the best linear weights of the source are best for **every**
  genotype vector, hence for every target population at once, whatever its frequencies and
  disequilibrium.  Leaving a causal variant out can therefore never help a target population
  on average over effects and training noise, and `typedOnly_loss_every_genotype` is the
  exact price for one genotype.
* `tag_error_target`: with many people, a unit effect read through the source's tagging
  weights `ρ` misses the variant in the target by its untagged variance **there** plus the
  mismatch `(ρ - ρ_T)ᵀ Σ_T (ρ - ρ_T)`.  A typed variant misses it by nothing, so that sum is
  the gain, and it is at least the untagged part in the target (`gain_target_ge_untagged`).
* `target_error_split`: with any number of people, the error of a score in the target is the
  variant's untagged variance there times the squared error of its own effect, plus the
  error of the effects that the tags carry there.  With
  `AddedVariantEffect.typed_gain_ge_untagged_recovered` a typed variant therefore gains at
  least the recovered share of its effect times its untagged variance in the target.
* `gain_share_target_ge_home`: with many people, if tags predict the variant no better in the
  target than in the source, the gain is at least as large a share of the variant's variance
  there as at home.  `single_tag_gain_gt_iff` is the exact condition for one tag: unequal
  frequencies only widen it, and it fails when the tag is the better one in the target.
* `single_tag_error`: for one standardised tag with correlation `ρ` in the source and `ρ_T`
  in the target the sum is `1 - ρ_T² + (ρ - ρ_T)²`.
* `tag_harms_after_halving`: after `t` further generations of recombination the tag's
  disequilibrium is multiplied by `(1 - c) ^ t`; once that factor is below one half, reading
  the variant through its tag is worse than leaving the variant out.
* `learnedGain_ratio`: the effect is learned once, at home.  Whatever weight the score has given
  the variant, by whatever method, its gains in two populations are in the ratio of the
  variances that the home weights of the tags leave untagged there, provided the joint weight
  of the tags is known.  So the gain in the target is the gain at home times that ratio, and
  a variant for which nothing was learned gains nothing anywhere (`learnedGain_zero`).
* `absent_variant_error`: where the variant is absent, its tags still add noise
  `ρᵀ Σ_T ρ`; the typed variant adds none.

The causal effect is the same in both populations throughout.  If effects differ, typed
variants and tags lose alike from that and the statements here do not cover it.

## Empirical status

None. The bodies are moment identities.
-/

namespace Descent.Portability.AddedVariantTransport

open Matrix Foundations AddedVariantGain

noncomputable section

/-! ### Every genotype at once -/

section EveryGenotype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ} {τ : ℝ}

/-- **The source's best weights are best for every genotype.**  For a person with genotype
vector `x`, of whatever ancestry, the expected squared error of the predicted genetic value
is `x ⬝ C x` with `C` the error covariance of the score, and no linear score has a smaller
one than `1 - (1 + K / τ)⁻¹`. -/
theorem best_weights_every_genotype (hK : K.PosSemidef) (hτ : 0 < τ) (W : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (scoreErrorCovariance K τ (1 - unlearned K τ) *ᵥ x)
      ≤ x ⬝ᵥ (scoreErrorCovariance K τ W *ᵥ x) := by
  have hdata : (K + τ • (1 : Matrix ι ι ℝ)).PosSemidef :=
    hK.add (PosSemidef.one.smul hτ.le)
  have hexcess := (hdata.mul_mul_conjTranspose_same (W - (1 - unlearned K τ))).2 x
  rw [conjTranspose_eq_transpose_of_trivial, star_trivial] at hexcess
  rw [scoreErrorCovariance_eq hK hτ W, scoreErrorCovariance_eq hK hτ (1 - unlearned K τ),
    sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_mulVec, dotProduct_add]
  linarith

/-- **The price of other weights, for one genotype.**  With `N` the distance of the weights
from the best ones, a person with genotype vector `x` pays `x ⬝ N (K + τ) Nᵀ x` more. -/
theorem typedOnly_loss_every_genotype (hK : K.PosSemidef) (hτ : 0 < τ) (W : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (scoreErrorCovariance K τ W *ᵥ x)
        - x ⬝ᵥ (scoreErrorCovariance K τ (1 - unlearned K τ) *ᵥ x)
      = x ⬝ᵥ (((W - (1 - unlearned K τ)) * (K + τ • (1 : Matrix ι ι ℝ))
          * (W - (1 - unlearned K τ))ᵀ) *ᵥ x) := by
  rw [scoreErrorCovariance_eq hK hτ W, scoreErrorCovariance_eq hK hτ (1 - unlearned K τ),
    sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_mulVec, dotProduct_add]
  ring

end EveryGenotype

/-! ### Many people: tags against the variant itself -/

section Tags

variable {Ω J : Type*} [Fintype J] [DecidableEq J]

/-- The variance of a variant `z` that the best linear combination `ρ_T` of the tags `X`
leaves untagged in the population `E`. -/
def untaggedIn (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (ρT : J → ℝ) : ℝ :=
  expMse E z (linScore ρT X)

/-- **The gain in a target population.**  `ρ` are the tagging weights of the source and
`ρ_T` those of the target, the solution of the target's normal equations. -/
theorem tag_error_target (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (ρ ρT : J → ℝ)
    (hT : (secondMomentMatrix E X).mulVec ρT = TransportCoordinates.crossMomentVector E X z) :
    expMse E z (linScore ρ X) = untaggedIn E X z ρT
      + dot (fun j ↦ ρ j - ρT j)
          ((secondMomentMatrix E X).mulVec (fun j ↦ ρ j - ρT j)) :=
  TransportCoordinates.training_risk_decomposition E X z ρT ρ hT

/-- A typed variant gains at least its untagged variance in the target population. -/
theorem gain_target_ge_untagged (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ)
    (ρ ρT : J → ℝ)
    (hT : (secondMomentMatrix E X).mulVec ρT = TransportCoordinates.crossMomentVector E X z) :
    untaggedIn E X z ρT ≤ expMse E z (linScore ρ X) := by
  rw [tag_error_target E X z ρ ρT hT, ← secondMoment_quadratic_form]
  have hnonneg : 0 ≤ E (fun ω ↦ dot (fun j ↦ ρ j - ρT j) (X ω) ^ 2) :=
    E.nonneg_eval _ fun ω ↦ sq_nonneg _
  linarith

/-- **The larger share is in the target.**  If tags predict the variant no better in the
target `E_T` than in the source `E_S`, then typing it gains at least as large a share of its
variance in the target (`V_T`) as in the source (`V_S`). -/
theorem gain_share_target_ge_home (E_S E_T : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ)
    (ρ ρT : J → ℝ) {V_S V_T : ℝ} (hV : 0 < V_T)
    (hT : (secondMomentMatrix E_T X).mulVec ρT
      = TransportCoordinates.crossMomentVector E_T X z)
    (htag : untaggedIn E_S X z ρ / V_S ≤ untaggedIn E_T X z ρT / V_T) :
    untaggedIn E_S X z ρ / V_S ≤ expMse E_T z (linScore ρ X) / V_T :=
  htag.trans (div_le_div_of_nonneg_right (gain_target_ge_untagged E_T X z ρ ρT hT) hV.le)

/-- **The error of a score in the target, split at the variant.**  A score that misses the
effects of the tags by `e` and the effect of the variant by `d` has mean squared error
`d² U + (e + d ρ_T)ᵀ Σ_T (e + d ρ_T)`, with `U` the variant's untagged variance and `ρ_T` its
tagging weights in the target.  A score without the variant has `d` equal to the effect. -/
theorem target_error_split (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (ρT : J → ℝ)
    (hT : (secondMomentMatrix E X).mulVec ρT = TransportCoordinates.crossMomentVector E X z)
    (e : J → ℝ) (d : ℝ) :
    E (fun ω ↦ (dot e (X ω) + d * z ω) ^ 2) = d ^ 2 * untaggedIn E X z ρT
      + dot (fun j ↦ e j + d * ρT j)
          ((secondMomentMatrix E X).mulVec (fun j ↦ e j + d * ρT j)) := by
  have hscaled : (secondMomentMatrix E X).mulVec (fun j ↦ d * ρT j)
      = TransportCoordinates.crossMomentVector E X (fun ω ↦ d * z ω) := by
    change (secondMomentMatrix E X).mulVec (d • ρT) = _
    rw [mulVec_smul, hT]
    funext i
    change d * E (fun ω ↦ X ω i * z ω) = E (fun ω ↦ X ω i * (d * z ω))
    rw [← E.smul_eval]
    refine congrArg E (funext fun ω ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hdecomp := TransportCoordinates.training_risk_decomposition E X (fun ω ↦ d * z ω)
    (fun j ↦ d * ρT j) (fun j ↦ -e j) hscaled
  have hscore : E (fun ω ↦ (dot e (X ω) + d * z ω) ^ 2)
      = expMse E (fun ω ↦ d * z ω) (linScore (fun j ↦ -e j) X) := by
    unfold expMse linScore
    refine congrArg E (funext fun ω ↦ ?_)
    have hneg : dot (fun j ↦ -e j) (X ω) = -dot e (X ω) := by
      simp only [dot, Core.innerSum, neg_mul, Finset.sum_neg_distrib]
    rw [hneg]
    ring
  have huntagged : expMse E (fun ω ↦ d * z ω) (linScore (fun j ↦ d * ρT j) X)
      = d ^ 2 * untaggedIn E X z ρT := by
    unfold untaggedIn expMse linScore
    rw [← E.smul_eval]
    refine congrArg E (funext fun ω ↦ ?_)
    have hscale : dot (fun j ↦ d * ρT j) (X ω) = d * dot ρT (X ω) := by
      simp only [dot, Core.innerSum, mul_assoc, Finset.mul_sum]
    rw [hscale]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hquad : dot (fun j ↦ -e j - d * ρT j)
        ((secondMomentMatrix E X).mulVec (fun j ↦ -e j - d * ρT j))
      = dot (fun j ↦ e j + d * ρT j)
        ((secondMomentMatrix E X).mulVec (fun j ↦ e j + d * ρT j)) := by
    rw [← secondMoment_quadratic_form, ← secondMoment_quadratic_form]
    refine congrArg E (funext fun ω ↦ ?_)
    have hneg : dot (fun j ↦ -e j - d * ρT j) (X ω) = -dot (fun j ↦ e j + d * ρT j) (X ω) := by
      simp only [dot, Core.innerSum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hneg, neg_sq]
  rw [hscore, hdecomp, huntagged, hquad]

/-- Where the variant is absent its tags still predict it, and add their own variance as
noise. -/
theorem absent_variant_error (E : ExpFunctional Ω) (X : Ω → J → ℝ) (ρ : J → ℝ) :
    expMse E (fun _ ↦ 0) (linScore ρ X)
      = dot ρ ((secondMomentMatrix E X).mulVec ρ) := by
  rw [← secondMoment_quadratic_form]
  unfold expMse linScore
  exact congrArg E (funext fun ω ↦ by ring)

/-- **One tag.**  A standardised variant read through a standardised tag with the source's
correlation `ρ` where the target's is `ρ_T`. -/
theorem single_tag_error (E : ExpFunctional Ω) (z x : Ω → ℝ) (ρ ρT : ℝ)
    (hz : E (fun ω ↦ z ω ^ 2) = 1) (hx : E (fun ω ↦ x ω ^ 2) = 1)
    (hzx : E (fun ω ↦ z ω * x ω) = ρT) :
    E (fun ω ↦ (z ω - ρ * x ω) ^ 2) = 1 - ρT ^ 2 + (ρ - ρT) ^ 2 := by
  have hsplit : (fun ω ↦ (z ω - ρ * x ω) ^ 2)
      = (fun ω ↦ z ω ^ 2) + (-(2 * ρ)) • (fun ω ↦ z ω * x ω)
        + (ρ ^ 2) • (fun ω ↦ x ω ^ 2) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, E.add_eval, E.add_eval, E.smul_eval, E.smul_eval, hz, hx, hzx]
  ring

/-- **Where one tag loses more: at home or in the target.**  `κ` is the ratio, source over
target, of the variant's standard deviation measured in those of the tag, so a tag that
predicts the variant with standardised weight `ρ` at home does so with weight `κ ρ` in the
target.  Typing the variant gains a larger share of its variance in the target than at home
exactly when `ρ_T < ρ (1 + κ²) / (2 κ)`. -/
theorem single_tag_gain_gt_iff {ρ ρT κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    1 - ρ ^ 2 < 1 - ρT ^ 2 + (κ * ρ - ρT) ^ 2 ↔ ρT < ρ * (1 + κ ^ 2) / (2 * κ) := by
  rw [lt_div_iff₀ (by positivity)]
  have hdiff : 1 - ρT ^ 2 + (κ * ρ - ρT) ^ 2 - (1 - ρ ^ 2)
      = ρ * (ρ * (1 + κ ^ 2) - ρT * (2 * κ)) := by ring
  constructor
  · intro hlt
    have hpos : 0 < ρ * (ρ * (1 + κ ^ 2) - ρT * (2 * κ)) := by linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hρ).mp hpos)
  · intro hlt
    have hpos := mul_pos hρ (sub_pos.mpr hlt)
    linarith

/-- A tag that is weaker in the target loses more there, whatever the frequencies. -/
theorem single_tag_gain_gt_of_weaker {ρ ρT κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hlt : ρT < ρ) :
    1 - ρ ^ 2 < 1 - ρT ^ 2 + (κ * ρ - ρT) ^ 2 := by
  refine (single_tag_gain_gt_iff hρ hκ).mpr (hlt.trans_le ?_)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hρ.le (sq_nonneg (κ - 1))]

/-- **When a tag starts to do harm.**  After `t` further generations the correlation of the
tag has fallen from `ρ` to `(1 - c) ^ t ρ`.  Reading the variant through the tag is then worse
than predicting nothing exactly when the disequilibrium has fallen below one half of what it
was in training. -/
theorem tag_harms_after_halving {ρ c : ℝ} (hρ : ρ ≠ 0) (t : ℕ) :
    1 < 1 - PopGen.ldRecurrence c ρ t ^ 2 + (ρ - PopGen.ldRecurrence c ρ t) ^ 2
      ↔ (1 - c) ^ t < 1 / 2 := by
  have hsq : 0 < ρ ^ 2 := by positivity
  rw [PopGen.ld_decay_closed_form]
  constructor
  · intro hlt
    nlinarith
  · intro hlt
    nlinarith

end Tags

/-! ### What was learned at home is worth more or less elsewhere -/

section Learned

variable {Ω J : Type*} [Fintype J]

/-- **The error left by a learned effect.**  The genetic value is `γ · X + b z`.  At home the
tags carry the joint weight `γ + b ρ`, with `ρ` their weights for the variant.  A score that
gives the variant the weight `b'` and leaves the tags the rest, `γ + (b - b') ρ`, misses in any
population `(b - b')²` times the variance that the home weights leave untagged there. -/
theorem learned_effect_error (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (γ ρ : J → ℝ)
    (b b' : ℝ) :
    E (fun ω ↦ (dot γ (X ω) + b * z ω
        - (dot (fun j ↦ γ j + (b - b') * ρ j) (X ω) + b' * z ω)) ^ 2)
      = (b - b') ^ 2 * expMse E z (linScore ρ X) := by
  unfold expMse linScore
  rw [← E.smul_eval]
  refine congrArg E (funext fun ω ↦ ?_)
  have hsplit : dot (fun j ↦ γ j + (b - b') * ρ j) (X ω)
      = dot γ (X ω) + (b - b') * dot ρ (X ω) := by
    simp only [dot, Core.innerSum, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hsplit]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- What typing the variant gains in the population `E` when the score has learned the weight
`b'` for it: the error of the score without the variant less the error of the score with it. -/
def learnedGain (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (γ ρ : J → ℝ)
    (b b' : ℝ) : ℝ :=
  E (fun ω ↦ (dot γ (X ω) + b * z ω
      - (dot (fun j ↦ γ j + (b - 0) * ρ j) (X ω) + 0 * z ω)) ^ 2)
    - E (fun ω ↦ (dot γ (X ω) + b * z ω
      - (dot (fun j ↦ γ j + (b - b') * ρ j) (X ω) + b' * z ω)) ^ 2)

/-- The gain is a number of the training alone times the variance that the home weights leave
untagged where the score is used. -/
theorem learnedGain_eq (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (γ ρ : J → ℝ)
    (b b' : ℝ) :
    learnedGain E X z γ ρ b b'
      = (b ^ 2 - (b - b') ^ 2) * expMse E z (linScore ρ X) := by
  unfold learnedGain
  rw [learned_effect_error, learned_effect_error]
  ring

/-- **Gains stand in the ratio of the untagged variances.**  Whatever weight the score has
learned for the variant, its gains in two populations are in the ratio of the variances that
the home weights of the tags leave untagged in them. -/
theorem learnedGain_ratio (E_S E_T : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ)
    (γ ρ : J → ℝ) (b b' : ℝ) :
    learnedGain E_T X z γ ρ b b' * expMse E_S z (linScore ρ X)
      = learnedGain E_S X z γ ρ b b' * expMse E_T z (linScore ρ X) := by
  rw [learnedGain_eq, learnedGain_eq]
  ring

/-- A variant for which nothing was learned gains nothing anywhere. -/
theorem learnedGain_zero (E : ExpFunctional Ω) (X : Ω → J → ℝ) (z : Ω → ℝ) (γ ρ : J → ℝ)
    (b : ℝ) : learnedGain E X z γ ρ b 0 = 0 := by
  rw [learnedGain_eq]
  ring

end Learned

end

end Descent.Portability.AddedVariantTransport
