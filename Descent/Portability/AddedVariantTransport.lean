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
* `single_tag_error`: for one standardised tag with correlation `ρ` in the source and `ρ_T`
  in the target the sum is `1 - ρ_T² + (ρ - ρ_T)²`.
* `tag_harms_after_halving`: after `t` further generations of recombination the tag's
  disequilibrium is multiplied by `(1 - c) ^ t`; once that factor is below one half, reading
  the variant through its tag is worse than leaving the variant out.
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

end

end Descent.Portability.AddedVariantTransport
