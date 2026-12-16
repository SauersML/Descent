/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Descent.Portability.AddedVariantGain
import Descent.Portability.NestedInformationGain
import Descent.Portability.TransportCoordinates

assert_below Descent.Decision Descent.Program

/-!
# How much of an added variant's effect is learned, and a floor for every effect law

`AddedVariantGain` compares two least mean squared errors.  This module supplies what that
comparison rests on and what it leaves open for effects that are not Gaussian.

* `genetic_value_moments` and `expected_score_error` derive the risk used there from the
  second moments of effects and noise: `g = b + a z`, `y = g + ε`.
* `effect_risk_law`: the best linear read of the added variant's own effect `a` recovers the
  share `L(S q)` of its variance, with `L x = x / (1 + x)`, `S = h / τ` and
  `q = z ⬝ (1 + B / τ)⁻¹ z`.  Every other linear read pays a positive quadratic form more.
* `recoveredShare_mem_Icc`: `L(S (1 - R²)) ≤ L(S q) ≤ L(S)` for a variant of unit variance.
  `1 - q` is how well the neighbours predict the variant when each counts only as much as
  its own effect is large, so the lower end is that of neighbours with free effects and the
  upper end that of neighbours without effects.
* `typed_gain_ge_untagged_recovered`: for **every** joint law of effects and noise with these
  second moments, sparse laws included, the posterior-mean score with the variant beats the
  posterior-mean score without it by at least `p h L(S q)`, where `p` is the untagged part
  `1 - R²` of the variant.  `p` may be the untagged variance in **another** population than
  the one the effects were learned in: `AddedVariantTransport.target_error_split` gives the
  coefficients `c` for which the two scores' errors there have the form used here.

In the limit of many people the gain is `h (1 - R²)`, the part of the variant's variance that
imperfect linkage disequilibrium hides from its neighbours; de los Campos et al. (2013),
PLoS Genetics 9:e1003608, discuss that limit for a whole genome.

## Empirical status

None. The bodies are moment identities and conditional-mean Pythagoras.
-/

namespace Descent.Portability.AddedVariantEffect

open Matrix MeasureTheory Foundations AddedVariantGain

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {B : Matrix ι ι ℝ} {τ h : ℝ}

/-! ### The moments behind the risk -/

section Moments

variable {Ω : Type*}

omit [Fintype ι] [DecidableEq ι] in
/-- **Second moments of the genetic value.**  Neighbour part `b` with covariance `B`, an
uncorrelated effect `a` of variance `h` on the variant `z`: the genetic value `b + a z` has
covariance `withVariant B h z`. -/
theorem genetic_value_moments (E : ExpFunctional Ω) (b : Ω → ι → ℝ) (a : Ω → ℝ) (z : ι → ℝ)
    (hb : ∀ i j, E (fun ω ↦ b ω i * b ω j) = B i j) (ha : E (fun ω ↦ a ω ^ 2) = h)
    (hab : ∀ i, E (fun ω ↦ a ω * b ω i) = 0) (i j : ι) :
    E (fun ω ↦ (b ω i + a ω * z i) * (b ω j + a ω * z j)) = withVariant B h z i j := by
  have hsplit : (fun ω ↦ (b ω i + a ω * z i) * (b ω j + a ω * z j))
      = (fun ω ↦ b ω i * b ω j) + (z j) • (fun ω ↦ a ω * b ω i)
        + (z i) • (fun ω ↦ a ω * b ω j) + (z i * z j) • (fun ω ↦ a ω ^ 2) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, E.add_eval, E.add_eval, E.add_eval, E.smul_eval, E.smul_eval, E.smul_eval, hb,
    hab, hab, ha]
  simp only [withVariant, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

/-- **`scoreRisk` is an expected squared error.**  With `g` of covariance `K`, noise `ε` of
covariance `τ · 1` and no correlation between them, the linear score `W (g + ε)` misses `g`
by `scoreRisk K τ W` in mean square. -/
theorem expected_score_error (E : ExpFunctional Ω) (g ε : Ω → ι → ℝ) {K : Matrix ι ι ℝ}
    (hg : ∀ i j, E (fun ω ↦ g ω i * g ω j) = K i j)
    (hgε : ∀ i j, E (fun ω ↦ g ω i * ε ω j) = 0)
    (hε : ∀ i j, E (fun ω ↦ ε ω i * ε ω j) = (τ • (1 : Matrix ι ι ℝ)) i j)
    (W : Matrix ι ι ℝ) :
    E (fun ω ↦ ∑ i, (g ω i - (W *ᵥ (g ω + ε ω)) i) ^ 2) = scoreRisk K τ W := by
  have hmoment : secondMomentMatrix E (fun ω ↦ Sum.elim (g ω) (ε ω))
      = fromBlocks K 0 0 (τ • (1 : Matrix ι ι ℝ)) := by
    ext (i | i) (j | j)
    · exact hg i j
    · exact hgε i j
    · have hswap : (fun ω ↦ ε ω i * g ω j) = fun ω ↦ g ω j * ε ω i := by
        funext ω
        ring
      change E (fun ω ↦ ε ω i * g ω j) = 0
      rw [hswap, hgε j i]
    · exact hε i j
  have hrow : ∀ i, E (fun ω ↦ (g ω i - (W *ᵥ (g ω + ε ω)) i) ^ 2)
      = ((1 - W) * K * (1 - W)ᵀ : Matrix ι ι ℝ) i i + τ * (W * Wᵀ) i i := by
    intro i
    have hread : (fun ω ↦ (g ω i - (W *ᵥ (g ω + ε ω)) i) ^ 2)
        = fun ω ↦ dot (Sum.elim ((1 - W) i) (-W i)) (Sum.elim (g ω) (ε ω)) ^ 2 := by
      funext ω
      congr 1
      simp only [dot, Core.innerSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        mulVec, dotProduct, Pi.add_apply, Pi.neg_apply, Matrix.sub_apply, Matrix.one_apply,
        sub_mul, mul_add, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    have hleft : ((1 - W) * K * (1 - W)ᵀ : Matrix ι ι ℝ) i i = (1 - W) i ⬝ᵥ (K *ᵥ (1 - W) i) := by
      rw [Matrix.mul_assoc]
      rfl
    have hright : (W * Wᵀ) i i = W i ⬝ᵥ W i := rfl
    rw [hread, secondMoment_quadratic_form, hmoment, fromBlocks_mulVec, hleft, hright]
    have hinl : (Sum.elim ((1 - W) i) (-W i)) ∘ Sum.inl = (1 - W) i := rfl
    have hinr : (Sum.elim ((1 - W) i) (-W i)) ∘ Sum.inr = -W i := rfl
    rw [hinl, hinr, zero_mulVec, zero_mulVec, add_zero, zero_add, smul_mulVec, one_mulVec]
    simp only [dot, Core.innerSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : (fun ω ↦ ∑ i, (g ω i - (W *ᵥ (g ω + ε ω)) i) ^ 2)
      = ∑ i, fun ω ↦ (g ω i - (W *ᵥ (g ω + ε ω)) i) ^ 2 := by
    funext ω
    simp
  rw [hsum, ExpFunctional.eval_sum]
  simp only [hrow, scoreRisk, scoreErrorCovariance, trace, diag_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]

end Moments

/-! ### The share of the effect that is learned -/

/-- The evidence that reaches the added variant's own effect: `q = z ⬝ (1 + B / τ)⁻¹ z`.  For
a variant of unit variance, `1 - q` is how well the neighbours predict it when each counts
only as much as its own effect is large. -/
def freeVariance (B : Matrix ι ι ℝ) (τ : ℝ) (z : ι → ℝ) : ℝ := z ⬝ᵥ (unlearned B τ *ᵥ z)

/-- The share of the added variant's effect variance that the best linear read recovers. -/
def recoveredShare (B : Matrix ι ι ℝ) (τ h : ℝ) (z : ι → ℝ) : ℝ :=
  Core.saturation (h / τ * freeVariance B τ z)

/-- Weights of the best linear read of the added variant's effect. -/
def effectWeights (B : Matrix ι ι ℝ) (τ h : ℝ) (z : ι → ℝ) : ι → ℝ :=
  (h / τ / (1 + h / τ * freeVariance B τ z)) • (unlearned B τ *ᵥ z)

/-- The weights solve the normal equations of regressing the effect on the data. -/
theorem effectWeights_normal_equations (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h)
    (z : ι → ℝ) :
    (withVariant B h z + τ • (1 : Matrix ι ι ℝ)) *ᵥ effectWeights B τ h z = h • z := by
  have hq : 0 ≤ freeVariance B τ z := dot_unlearned_nonneg hB hτ z
  have hden : 1 + h / τ * freeVariance B τ z ≠ 0 := by positivity
  have hMU : (1 + τ⁻¹ • B) * unlearned B τ = 1 :=
    mul_nonsing_inv _ (isUnit_det_one_add_smul hB hτ)
  have hBv : B *ᵥ (unlearned B τ *ᵥ z) + τ • (unlearned B τ *ᵥ z) = τ • z := by
    have hcancel : (1 + τ⁻¹ • B) *ᵥ (unlearned B τ *ᵥ z) = z := by
      rw [mulVec_mulVec, hMU, one_mulVec]
    have hscaled := congrArg (fun x ↦ τ • x) hcancel
    simp only [add_mulVec, one_mulVec, smul_mulVec, smul_add, smul_smul,
      mul_inv_cancel₀ hτ.ne', one_smul] at hscaled
    rw [add_comm]
    exact hscaled
  have hrank : vecMulVec z z *ᵥ (unlearned B τ *ᵥ z) = freeVariance B τ z • z := by
    rw [vecMulVec_mulVec]
    funext i
    simp [freeVariance, mul_comm]
  have hread : (withVariant B h z + τ • (1 : Matrix ι ι ℝ)) *ᵥ (unlearned B τ *ᵥ z)
      = (τ + h * freeVariance B τ z) • z := by
    calc (withVariant B h z + τ • (1 : Matrix ι ι ℝ)) *ᵥ (unlearned B τ *ᵥ z)
        = (B *ᵥ (unlearned B τ *ᵥ z) + τ • (unlearned B τ *ᵥ z))
            + h • (vecMulVec z z *ᵥ (unlearned B τ *ᵥ z)) := by
          unfold withVariant
          rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
          abel
      _ = (τ + h * freeVariance B τ z) • z := by
          rw [hBv, hrank, smul_smul, add_smul]
  unfold effectWeights
  rw [mulVec_smul, hread, smul_smul]
  congr 1
  have hτ' := hτ.ne'
  field_simp at hden ⊢

/-- What the best linear read of the effect removes from its variance. -/
theorem effectWeights_dot (z : ι → ℝ) :
    effectWeights B τ h z ⬝ᵥ (h • z) = h * recoveredShare B τ h z := by
  unfold effectWeights recoveredShare Core.saturation
  rw [smul_dotProduct, dotProduct_smul, dotProduct_comm, smul_eq_mul, smul_eq_mul]
  change h / τ / (1 + h / τ * freeVariance B τ z) * (h * freeVariance B τ z) = _
  ring

/-- **The recovered effect.**  For data `y` whose second moments are those of
`b + a z + ε`, a linear read `ℓ` of `y` misses the effect `a` by `h (1 - L(S q))` in mean
square, plus a quadratic form in its distance from `effectWeights`. -/
theorem effect_risk_law {Ω : Type*} (E : ExpFunctional Ω) (a : Ω → ℝ) (y : Ω → ι → ℝ)
    (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) (z : ι → ℝ)
    (ha : E (fun ω ↦ a ω ^ 2) = h) (hay : ∀ i, E (fun ω ↦ y ω i * a ω) = h * z i)
    (hy : secondMomentMatrix E y = withVariant B h z + τ • (1 : Matrix ι ι ℝ)) (ℓ : ι → ℝ) :
    expMse E a (linScore ℓ y) = h * (1 - recoveredShare B τ h z)
      + dot (fun i ↦ ℓ i - effectWeights B τ h z i)
          ((secondMomentMatrix E y).mulVec (fun i ↦ ℓ i - effectWeights B τ h z i)) := by
  have hcross : TransportCoordinates.crossMomentVector E y a = h • z := by
    funext i
    exact hay i
  have hstar : (secondMomentMatrix E y).mulVec (effectWeights B τ h z)
      = TransportCoordinates.crossMomentVector E y a := by
    rw [hy, hcross, effectWeights_normal_equations hB hτ hh z]
  have hvalue : dot (effectWeights B τ h z) (h • z) = h * recoveredShare B τ h z :=
    effectWeights_dot z
  rw [TransportCoordinates.excess_risk_law E y a (effectWeights B τ h z) ℓ hstar, hcross,
    hvalue]
  unfold TransportCoordinates.outcomeSecondMoment
  rw [ha]
  ring

/-- Saturation is increasing on nonnegative arguments. -/
theorem saturation_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Core.saturation x ≤ Core.saturation y := by
  unfold Core.saturation
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `freeVariance` splits into the tagged and the untagged part of the variant. -/
theorem freeVariance_add (hB : B.PosSemidef) (hτ : 0 < τ) {u w : ι → ℝ} (hw : B *ᵥ w = 0)
    (huw : u ⬝ᵥ w = 0) :
    freeVariance B τ (u + w) = u ⬝ᵥ (unlearned B τ *ᵥ u) + w ⬝ᵥ w := by
  have hfix := unlearned_mulVec_of_null hB hτ hw
  have hcross : w ⬝ᵥ (unlearned B τ *ᵥ u) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, unlearned_transpose hB hτ, hfix,
      dotProduct_comm, huw]
  unfold freeVariance
  rw [mulVec_add, hfix, dotProduct_add, add_dotProduct, add_dotProduct, hcross, huw]
  ring

/-- **The recovered share lies between the two extreme neighbourhoods.** -/
theorem recoveredShare_mem_Icc (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h) {u w : ι → ℝ}
    (hw : B *ᵥ w = 0) (huw : u ⬝ᵥ w = 0) :
    recoveredShare B τ h (u + w) ∈ Set.Icc
      (Core.saturation (h / τ * (w ⬝ᵥ w)))
      (Core.saturation (h / τ * (u ⬝ᵥ u + w ⬝ᵥ w))) := by
  have hS : 0 ≤ h / τ := div_nonneg hh hτ.le
  have hp : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hα := dot_unlearned_nonneg hB hτ u
  have hαr := (spectral_numbers_le hB hτ u).2
  unfold recoveredShare
  rw [freeVariance_add hB hτ hw huw]
  constructor
  · exact saturation_mono (mul_nonneg hS hp) (mul_le_mul_of_nonneg_left (by linarith) hS)
  · exact saturation_mono (mul_nonneg hS (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hS)

/-! ### A floor for every effect law -/

section EveryLaw

variable {Ω κ : Type*} [Fintype κ] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **More data on typed variants, and a read of the added one.**  `c` holds the
coefficients along the typed directions and `a` the effect of the added variant, whose
untagged part has variance `p`.  Without the variant the data are `m₁` and nothing is
predicted along the untagged part; with it they are `m₂ ⊇ m₁`.  Any square-integrable read
`L` of the richer data then bounds the gain of the posterior-mean score from below. -/
theorem typed_gain_ge {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    {c : κ → Ω → ℝ} {a L : Ω → ℝ} (hc : ∀ i, MemLp (c i) 2 μ) (ha : MemLp a 2 μ)
    (hL : MemLp L 2 μ) (hLm : StronglyMeasurable[m₂] L) {p : ℝ} (hp : 0 ≤ p) :
    p * ((∫ ω, a ω ^ 2 ∂μ) - ∫ ω, (a ω - L ω) ^ 2 ∂μ)
      ≤ ((∑ i, ∫ ω, (c i ω - (μ[c i | m₁]) ω) ^ 2 ∂μ) + p * ∫ ω, a ω ^ 2 ∂μ)
        - ((∑ i, ∫ ω, (c i ω - (μ[c i | m₂]) ω) ^ 2 ∂μ)
          + p * ∫ ω, (a ω - (μ[a | m₂]) ω) ^ 2 ∂μ) := by
  have htyped : ∑ i, ∫ ω, (c i ω - (μ[c i | m₂]) ω) ^ 2 ∂μ
      ≤ ∑ i, ∫ ω, (c i ω - (μ[c i | m₁]) ω) ^ 2 ∂μ :=
    Finset.sum_le_sum fun i _ ↦
      NestedInformationGain.nested_information_gain_nonneg h₁₂ h₂ (hc i)
  have hread : ∫ ω, (a ω - (μ[a | m₂]) ω) ^ 2 ∂μ ≤ ∫ ω, (a ω - L ω) ^ 2 ∂μ := by
    rw [NestedInformationGain.fitted_risk_decomposition h₂ ha hL hLm]
    have hnonneg : 0 ≤ ∫ ω, ((μ[a | m₂]) ω - L ω) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hread hp]

/-- Mean squared error of a linear read, from second moments. -/
theorem integral_sq_sub_linear {a : Ω → ℝ} {y : ι → Ω → ℝ} (ha : MemLp a 2 μ)
    (hy : ∀ i, MemLp (y i) 2 μ) (ℓ : ι → ℝ) :
    ∫ ω, (a ω - ∑ i, ℓ i * y i ω) ^ 2 ∂μ
      = (∫ ω, a ω ^ 2 ∂μ) - 2 * ∑ i, ℓ i * ∫ ω, y i ω * a ω ∂μ
        + ∑ i, ∑ j, ℓ i * (ℓ j * ∫ ω, y i ω * y j ω ∂μ) := by
  have hya : ∀ i, Integrable (fun ω ↦ y i ω * a ω) μ := fun i ↦ (hy i).integrable_mul ha
  have hyy : ∀ i j, Integrable (fun ω ↦ y i ω * y j ω) μ := fun i j ↦
    (hy i).integrable_mul (hy j)
  have hexpand : ∀ ω, (a ω - ∑ i, ℓ i * y i ω) ^ 2
      = a ω ^ 2 - 2 * ∑ i, ℓ i * (y i ω * a ω)
        + ∑ i, ∑ j, ℓ i * (ℓ j * (y i ω * y j ω)) := by
    intro ω
    have hcross : ∑ i, ℓ i * (y i ω * a ω) = (∑ i, ℓ i * y i ω) * a ω := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsquare : ∑ i, ∑ j, ℓ i * (ℓ j * (y i ω * y j ω)) = (∑ i, ℓ i * y i ω) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcross, hsquare]
    ring
  have hint₁ : Integrable (fun ω ↦ 2 * ∑ i, ℓ i * (y i ω * a ω)) μ :=
    (integrable_finset_sum _ fun i _ ↦ (hya i).const_mul _).const_mul _
  have hint₂ : Integrable (fun ω ↦ ∑ i, ∑ j, ℓ i * (ℓ j * (y i ω * y j ω))) μ :=
    integrable_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦
      ((hyy i j).const_mul _).const_mul _
  have hint₀ : Integrable (fun ω ↦ a ω ^ 2 - 2 * ∑ i, ℓ i * (y i ω * a ω)) μ :=
    ha.integrable_sq.sub hint₁
  simp_rw [hexpand]
  rw [integral_add hint₀ hint₂, integral_sub ha.integrable_sq hint₁,
    integral_const_mul, integral_finset_sum _ fun i _ ↦ (hya i).const_mul (ℓ i),
    integral_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦
      ((hyy i j).const_mul (ℓ j)).const_mul (ℓ i)]
  simp only [integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum _ fun j _ ↦ ((hyy i j).const_mul (ℓ j)).const_mul (ℓ i)]
  simp only [integral_const_mul]

/-- **A floor for every effect law.**  Let effects and noise have any joint law with the
second moments of `b + a z + ε`.  Then typing the variant improves the posterior-mean score
by at least the untagged part `p` of the variant, times the effect variance `h`, times the
share `L(S q)` that a linear read of the data recovers.  `h` and `B` are second moments of
the law itself: for effects that are often zero they average over the zeros. -/
theorem typed_gain_ge_untagged_recovered {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ ≤ m₂)
    (h₂ : m₂ ≤ m₀) {c : κ → Ω → ℝ} {a : Ω → ℝ} {y : ι → Ω → ℝ}
    (hc : ∀ i, MemLp (c i) 2 μ) (ha : MemLp a 2 μ) (hy : ∀ i, MemLp (y i) 2 μ)
    (hym : ∀ i, StronglyMeasurable[m₂] (y i)) (hB : B.PosSemidef) (hτ : 0 < τ) (hh : 0 ≤ h)
    (z : ι → ℝ) (haa : ∫ ω, a ω ^ 2 ∂μ = h) (hya : ∀ i, ∫ ω, y i ω * a ω ∂μ = h * z i)
    (hyy : ∀ i j, ∫ ω, y i ω * y j ω ∂μ
      = (withVariant B h z + τ • (1 : Matrix ι ι ℝ)) i j) {p : ℝ} (hp : 0 ≤ p) :
    p * (h * recoveredShare B τ h z)
      ≤ ((∑ i, ∫ ω, (c i ω - (μ[c i | m₁]) ω) ^ 2 ∂μ) + p * ∫ ω, a ω ^ 2 ∂μ)
        - ((∑ i, ∫ ω, (c i ω - (μ[c i | m₂]) ω) ^ 2 ∂μ)
          + p * ∫ ω, (a ω - (μ[a | m₂]) ω) ^ 2 ∂μ) := by
  set ℓ := effectWeights B τ h z with hℓ
  have hL : MemLp (fun ω ↦ ∑ i, ℓ i * y i ω) 2 μ :=
    memLp_finset_sum _ fun i _ ↦ (hy i).const_mul (ℓ i)
  have hLm : StronglyMeasurable[m₂] (fun ω ↦ ∑ i, ℓ i * y i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hym i).const_mul (ℓ i)
  have hnormal := effectWeights_normal_equations hB hτ hh z
  have hvalue : ∑ i, ℓ i * (h * z i) = h * recoveredShare B τ h z := effectWeights_dot z
  have hquad : ∑ i, ∑ j, ℓ i * (ℓ j * (withVariant B h z + τ • (1 : Matrix ι ι ℝ)) i j)
      = h * recoveredShare B τ h z := by
    rw [← hvalue]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow := congrFun hnormal i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hℓ]; ring
  have hmse : ∫ ω, (a ω - ∑ i, ℓ i * y i ω) ^ 2 ∂μ = h - h * recoveredShare B τ h z := by
    rw [integral_sq_sub_linear ha hy ℓ, haa]
    simp only [hya, hyy]
    rw [hvalue, hquad]
    ring
  have hgain := typed_gain_ge h₁₂ h₂ hc ha hL hLm hp
  rw [hmse, haa] at hgain
  rw [haa]
  calc p * (h * recoveredShare B τ h z)
      = p * (h - (h - h * recoveredShare B τ h z)) := by ring
    _ ≤ _ := hgain

end EveryLaw

end

end Descent.Portability.AddedVariantEffect
