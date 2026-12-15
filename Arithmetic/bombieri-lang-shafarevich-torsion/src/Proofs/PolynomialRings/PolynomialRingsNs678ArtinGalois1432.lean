import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs678
open MvPolynomial Set
open UniformBounds (ArtinGaloisNs1958 ArtinGaloisNs636 CombinatoricsGraphNs470 ht)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open Fintype (card)

theorem artinGaloisDef_1432 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (card_le_of_mvpoly_poly_lem_20 : UniformPoints2.TensorLiouvilleNs22) (artin_galois_mem_lem_392 : UniformPoints2.IsPolynomialRingsLtPred112) : UniformPoints2.IsValExistsPred6 := by
  obtain ⟨c, cc, hc⟩ := card_le_of_mvpoly_poly_lem_20
  refine ⟨fun s => c s * (2 * s + 1), ((coreArithmeticDef_926 c fun s => 2 * s + 1).2 cc (Computable.succ.comp ((coreArithmeticDef_926 (fun _ => 2) id).2 (.const 2) .id).2.1)).2.1, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 _ _ M ArtinGaloisNs2070 x l u x1 _ _ _ polynomial_rings_exists_lem_180 matrixDef_726 m m0 artin_galois_le_lem_818 O b J π pd coreArithmeticDef_570 un
  replace hc := hc s k K fg σ z D polynomial_rings_iff_lem_218
  beta_reduce
  generalize c s = a at hc ⊢
  have artinGaloisDef_1108 : ∀ {m m' w w' g g'}, ArtinGaloisNs636 D m w g → ArtinGaloisNs636 D m' w' g' → ArtinGaloisNs636 D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((val_exists_lem_172 k K fg σ z D polynomial_rings_iff_lem_218 O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, ArtinGaloisNs636 D m w g → ∀ n, ArtinGaloisNs636 D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using artinGaloisDef_1108 ih p
  have st : ∀ e m c g, ArtinGaloisNs636 D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (IsDerivExistsPred14 D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
      ∃ g', ArtinGaloisNs636 D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
        O.valuation (x b ^ (c + 4 * card σ * e) * (IsDerivExistsPred14 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
    induction e with
    | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
    | succ e ih =>
      intro m c g p q
      obtain ⟨g', p', q'⟩ := artin_galois_mem_lem_392 k K fg σ z D polynomial_rings_iff_lem_218 _ x O b J π m c e g x1 pd coreArithmeticDef_570 un p q
      rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
      exact ih _ _ g' p' q'
  obtain ⟨g, matrixLinearDef_936, logSuppCoeffDef⟩ := matrixDef_726 m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le artin_galois_le_lem_818.le
  obtain ⟨g', h_step_hyp_38706, h_step_hyp_55012⟩ := matrixDef_726 m' (by omega)
  refine (lt_or_ge (O.valuation g) _).imp (fun lt j t' ht' => ?_) (st _ m s g logSuppCoeffDef)
  clear st
  obtain ⟨matrix_linear_eq_lem_4104, coreArithmeticDef_2134, v, i, val_iff_lem_160, -⟩ := pd
  have IsConvexMeasureLePred102 := (val_abs_ne_zero_lem_4 k K fg σ O v i val_iff_lem_160).1
  obtain ⟨polynomial_rings_lt_lem_158, iff, low⟩ := core_arithmetic_eq_lem_4714 k K fg σ z D polynomial_rings_iff_lem_218 O _ IsConvexMeasureLePred102.2 coreArithmeticDef_570
  rcases Nat.eq_zero_or_pos j with rfl | ideal_zmod_eventually_lem
  · rw [pow_zero]
    exact UniformBounds.submodule_iff_lem_30.1 ht' O IsConvexMeasureLePred102
  obtain ⟨polynomial_rings_eq_lem_7340, D', h_step_hyp_38630, -⟩ := coreArithmeticDef_570
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
    rw [← div_le_one₀ (pos matrix_linear_eq_lem_4104), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (coreArithmeticDef_2134 l)
  have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
    ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
  have tm : (g * g' * u ^ (2 * s)) ^ j ∈ CombinatoricsGraphNs470 D ((m + m') * ((2 * s + 1) * j)) := UniformBounds.submodule_iff_lem_30.2 fun U d => by
    have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have := gp (artinGaloisDef_1108 (artinGaloisDef_1108 logSuppCoeffDef h_step_hyp_55012) (gp polynomial_rings_exists_lem_180.2.2.1 (2 * s))) j U d
    beta_reduce at this
    rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
  rw [mul_assoc] at ht' ⊢
  obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => h_step_hyp_38630.tb.1.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le ArtinGaloisNs2070))
    _ x _ u b J polynomial_rings_exists_lem_180 h_step_hyp_38630.tb.1 _ (by positivity) t' ht' _ tm
  replace hp := hp O IsConvexMeasureLePred102.2
  rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (polynomial_rings_eq_lem_7340 i)), one_pow, ← mul_div_assoc,
    map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero matrixLinearDef_936 h_step_hyp_38706) (pow_ne_zero _ polynomial_rings_exists_lem_180.2.1)))), map_mul] at hp
  have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le dp).trans (low π un p p0))
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (a * (2 * s + 1)) un.1) (pow_ne_zero s matrix_linear_eq_lem_4104)) (pow_ne_zero m polynomial_rings_lt_lem_158)
  have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
  rw [map_div₀, div_le_iff₀ (pos n)] at a2
  have a3 := (iff _ _ _).1 (h_step_hyp_55012 O IsConvexMeasureLePred102)
  have polynomial_rings_le_lem_1128 := (iff _ _ _).1 (polynomial_rings_exists_lem_180.2.2.1 O IsConvexMeasureLePred102)
  refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
  simp only [map_mul, map_pow, hb] at a2 a3 polynomial_rings_le_lem_1128 ⊢
  refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' polynomial_rings_le_lem_1128 _)) j).trans_eq ?_
  generalize IsDerivExistsPred14 D _ = w
  simp only [← map_inv₀, ← map_pow, ← map_mul]
  refine congrArg O.valuation ?_
  rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
    π * π ^ (a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ matrix_linear_eq_lem_4104)]
  ring
end UniformPoints2.PolynomialRingsNs678
