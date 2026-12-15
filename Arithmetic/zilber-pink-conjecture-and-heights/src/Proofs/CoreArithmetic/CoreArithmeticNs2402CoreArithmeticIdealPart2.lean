import Proofs.CoreArithmetic.CoreArithmeticNs2402Low
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealCoprimeExists
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticNs266
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ val_fld_2232 Γ c c' s : CoreArithmeticNs1920 n A}
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N : ℕ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {A : Type} [CommRing A]
namespace CoreArithmeticNs266
open PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402.CoreArithmeticNs3888
variable (J : CoreArithmeticNs266 e) {a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem core_arithmetic_prop_of_ideal_lem_4 (P : MatrixLinearNs1720 p A) {x x' x₂ Γ Y} (h : IsMatrixLinearExistsPred478 a a' N κ j x x' Γ) (t : IsIdealEqPred28 a' (Ideal.span {(p : A)}) x' x₂ Y) :
    IsMatrixLinearExistsPred478 a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := matrixDerivCoeffDef_2 (witt_subspace_eq_lem_3536 (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.core_arithmetic_exists_lem_932 ha' (J.matrix_eq_lem_36 P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.matrix_linear_eq_lem_12324 ha' (J.matrix_eq_lem_36 P) (u (.id _)).1 (J.matrix_linear_eq_of_ideal_lem_24 ha' (J.matrix_eq_lem_36 P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem core_arithmetic_prop_of_ideal_coprime_lem (ok : IsInjAbsLePred4 e) (c : L.Coprime p) (m : κ ∈ matrix_linear_exists_lem_1216 D p 3) {φ : A →+* A} (t : ConvexMeasureDynNs e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G)) (u' : IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G')) (b : MatrixLinearNs1196 e a φ x G)
    (F' : IsIdealExistsPred74 a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : IsIdealEqPred28 a (Ideal.span {(p : A)}) x x₂ Y)
    (h : IsMatrixLinearExistsPred478 a a' N κ j x x' (k'⁻¹ * abelianHeightsDef_598 φ G Γ N)) : IsMatrixLinearExistsPred478 a a' N κ j x₂ x' (k'⁻¹ * abelianHeightsDef_598 φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l₀
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := J.core_arithmetic_dvd_lem_104 ha (J.matrix_eq_lem_36 t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.tac_step_4 t.1).matrix_linear_exists_of_ideal_lem_2 t.1.1 (matrix_linear_eq_lem_128 t.1) core_arithmetic_le_lem_1694 fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨h_ne_hyp_174, φ', l', f1, f2⟩ := (J.core_arithmetic_eq_lem_3080 p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : IsSaturated p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, h_le_hyp_10052, h_step_hyp_37922, -, s₁, matrix_linear_eq_lem_4104, linear_recurrence_eq_lem_228, mvpoly_poly_eq_lem_1986⟩ := PrimeStruct126 J.tendsto_eq_lem_400 J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (h_ne_hyp_174.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 h_ne_hyp_174 st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, h_step_hyp_7086, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun h_step_hyp_37922 _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun matrix_linear_eq_lem_4104 _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun matrix_linear_eq_lem_4104 Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun mvpoly_poly_eq_lem_1986 _).trans (by simp),
    (DFunLike.congr_fun mvpoly_poly_eq_lem_1986 _).trans (by simp)⟩
  have E := J.tac_step_4 PB
  have polynomialRingsDef_984 := prime_eq_lem_208 s₁ (core_arithmetic_eq_of_ideal_lem_6 t.2.2.2 J.W.hp.1.ne_zero)
  have zmodZmodDef_114 := (LinearRecurrenceNs128.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : MatrixLinearNs1452.ArtinGaloisFramesNs _)}) z ι).smul s
  obtain ⟨K, h_mvpoly_poly_hyp_122, abelianHeightsDef_568, schemesCurvesDef_850⟩ : ∃ K : CoreArithmeticNs1920 _ B, IsArtinGaloisNeZeroPred6 e.H ⊤ K ∧ (∃ V, IsArtinGaloisNeZeroPred6 e.H ⊤ V ∧ coeffDef_30 p e.H e.μ B * V = K * coeffDef_30 p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.linear_recurrence_eq_lem_116 (zmodZmodDef_114.smul p), ⟨_, E.linear_recurrence_eq_lem_116 zmodZmodDef_114, E.matrix_linear_eq_lem_830 zmodZmodDef_114⟩,
    fun τ q => (E.linear_recurrence_eq_lem_504 τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := ideal_prime_surj_exists_lem pr h_step_hyp_7086
  have cm : ConvexMeasureCellNs6 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 h_mvpoly_poly_hyp_122 ψ))).symm
  have wn : coreArithmeticDef_382 p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := abelianHeightsDef_568
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, linear_recurrence_eq_lem_474] at d
    exact ⟨_, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 v ψ)) (linear_recurrence_eq_lem_954 g1 h_mvpoly_poly_hyp_122), (polynomial_rings_prop_lem_392 h_mvpoly_poly_hyp_122 ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, coreArithmeticDef_1746, q⟩, -⟩ := J.W.move o PB h_le_hyp_10052 polynomialRingsDef_984 (matrix_linear_eq_lem_7702 b ι h_step_hyp_7086) wn (linear_recurrence_eq_lem_872 h_mvpoly_poly_hyp_122) (matrix_eq_lem_2070 cm (det_eq_of_matrix_lem_126 h_mvpoly_poly_hyp_122))
  have witt_subspace_eq_lem_336 : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 h_mvpoly_poly_hyp_122)]
  have core_arithmetic_exists_lem_182 : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 witt_subspace_eq_lem_336)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, IsIdealEqPred28 a (Ideal.span {(p : A)}) x x₃ Y₃ → CoreArithmeticNs3732 e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * abelianHeightsDef_598 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * abelianHeightsDef_598 φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := witt_subspace_eq_of_ideal_lem_12 coreArithmeticDef_1746 τ (computable_le_lem_16 τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.core_arithmetic_eq_of_ideal_lem_4 o (J.matrix_eq_lem_36 t.1) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 h_mvpoly_poly_hyp_122 τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← core_arithmetic_exists_lem_182]; exact IsCoreArithmeticEqPred1214 (det_eq_lem F.2.1 (det_eq_of_matrix_lem_126 F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [ideal_matrix_ne_zero_lem_2 cm, ← core_arithmetic_eq_lem_22916 h_step_hyp_7086, ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 (matrix_linear_iff_lem_1092.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv witt_subspace_eq_lem_336,
      Matrix.map_mul, sum_iff_lem_76 (isUnit_det_of_left_inverse witt_subspace_eq_lem_336)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.core_arithmetic_exists_lem_932 ha (J.matrix_eq_lem_36 t.1) (witt_subspace_eq_lem_886 (x := x))
  obtain rfl : Y₀ = 1 := (J.core_arithmetic_dvd_lem_104 ha (J.matrix_eq_lem_36 t.1) witt_subspace_eq_lem_886 y₀).1.1.1.mul_eq_left.1
    (J.matrix_linear_eq_lem_12324 ha (J.matrix_eq_lem_36 t.1) witt_subspace_eq_lem_886 (J.matrix_linear_eq_of_ideal_lem_24 ha (J.matrix_eq_lem_36 t.1) witt_subspace_eq_lem_886 y₀ witt_subspace_eq_lem_886 y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := key _ c2 x 1 y₀ (by
    rw [schemesCurvesDef_850 _ c2, s0, zero_smul, smul_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem, mul_one]; exact matrix_linear_iff_of_matrix_lem_60.2 (linear_recurrence_eq_lem_772 (nat_deg_exists_lem_2 e.μ).zero_mem _))
  obtain ⟨matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136⟩ := key _ c1 x₂ Y y (by rwa [schemesCurvesDef_850 _ c1, s1, one_smul])
  have := core_arithmetic_prop_lem_1564 (J.sumDef_32 (N := N) ok c ha ha' m t (i := ι.comp j) PB h_le_hyp_10052 s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 linear_recurrence_eq_lem_228
    ⟨⟨wn, pB.wn.2⟩, schemes_curves_eq_lem_1120 pB.up (core_arithmetic_eq_lem_7518 h_mvpoly_poly_hyp_122), matrix_det_eq_zero_lem_2 cm pB.polynomialRingsDef_124⟩ (E.convex_measure_prop_lem_1812 PB h_le_hyp_10052 polynomialRingsDef_984 wn pB.wn.1 cm (det_eq_of_matrix_lem_126 h_mvpoly_poly_hyp_122) (mvpoly_poly_coeff_eq_lem_106 u ι)) (mvpoly_poly_coeff_eq_lem_106 u' ι) ⟨φ₀, l₀, F⟩
    (matrix_abs_eq_lem_36 h_step_hyp_7086 N G' ▸ matrix_linear_prop_lem_2404 F' ι h_step_hyp_7086) (by rwa [r1, r2, matrix_linear_le_lem_238, inv_one, mul_one])) β₁
  rwa [matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem ideal_exists_lem_30 (r : PolynomialRingsNs1660 e.toLoc) {G U f k c} (F : IsIdealExistsPred74 a r.φ₁ G f k) (w : coreArithmeticDef_382 p e.H e.μ ⊤ U) (u : IsArtinGaloisNeZeroPred6 e.H ⊤ c) (h : ConvexMeasureCellNs6 r.φ₁ U G c) :
    ∃ f' k' Y, IsIdealExistsPred74 a r.φ₁ U f' k' ∧ IsIdealEqPred28 a (Ideal.span {(p : MatrixLinearNs1250 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, linear_recurrence_eq_lem_486, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l₀) J.pS (J.inj_eq_lem_382 r) (prime_eq_lem_208 r.core_arithmetic_dvd_lem_44.2.2.2 (ideal_prime_eq_lem_50 r.core_arithmetic_dvd_lem_44.2.2.1)) b w (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 u) linear_recurrence_eq_lem_486)
    (matrix_det_eq_zero_lem_2 q (matrix_eq_lem_2070 h (det_eq_of_matrix_lem_126 u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, ideal_le_lem_14 t, by rw [d, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 u)]⟩
end CoreArithmeticNs266
set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_16018 (J : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) CoreArithmeticNs266) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (core_arithmetic_eq_lem_20988 : IsIdealCoprimeExistsPred8) : IsCoreArithmeticExistsPred334 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2820.up ( (J.core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_1400 core_arithmetic_eq_lem_20988)).mono fun {_ _ p _} e ⟨J, core_arithmetic_eq_lem_1400, core_arithmetic_eq_lem_20988⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, matrixLinearDef_1582⟩ P Q P' Q' h₂ _ h_step_hyp_51246 ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ polynomial_rings_exists_of_coeff_lem_6 euclid_norm_eq_lem_8 sum_le_lem_864 v' ⟨c', mc', e'⟩ matrixMatrixDef_222
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id matrixLinearDef_1582
  obtain ⟨U₀, v⟩ := J.core_arithmetic_exists_lem_270 sum_le_lem_864
  obtain ⟨c, rfl, ac⟩ : ∃ c : CoreArithmeticNs1920 _ e.W, h₂ = h * c.map e.W.subtype ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := sum_le_lem_864
    obtain ⟨k₃, m₃, q⟩ := (((core_arithmetic_eq_lem_1400.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 polynomial_rings_exists_of_coeff_lem_6).2
    obtain ⟨c, q', ac⟩ := (J.IsConvexMeasureExistsPred54 (mul_mem (mul_mem m₁ m₃) (J.IsConvexMeasureExistsPred54 m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.convexMeasureDef_680 (artinGaloisDef_1138 m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.IsConvexMeasureExistsPred54 mc').2
  subst e'
  have c1 := J.core_arithmetic_prop_lem_1208 w.1 w.2.2 v.2.2
  have c2 := J.core_arithmetic_prop_lem_1208 w'.1 w'.2.2 v'.2.2
  have E := J.tac_step_4 J.matrix_linear_eq_lem_7568
  obtain ⟨d, ad, hd⟩ := E.matrix_linear_exists_lem_1506 J.matrix_linear_eq_lem_7568.1 (matrix_linear_eq_lem_128 J.matrix_linear_eq_lem_7568) ac (E.low J.matrix_linear_eq_lem_7568 J.ideal_mem_lem_64 (ideal_prime_eq_lem_50 (J.ideal_eq_lem_440 ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.tensorPower.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.artinGaloisDef_1360 N U₀ h_step_hyp_51246 (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, core_arithmetic_eq_lem_4844 (linear_recurrence_eq_lem_872 ac') pr.up ac,
    matrix_det_eq_zero_lem_2 c1 (matrix_det_eq_zero_lem_2 pr.polynomialRingsDef_124 (matrix_eq_lem_2070 c2 (det_eq_of_matrix_lem_126 ac')))⟩
  have p₁ := J.abs_ne_zero_of_mvpoly_poly_lem_22 _ N _ _ _ pr 1 _ _ _ _ r.tensorPower.1 ar
  have p₂ := J.abs_ne_zero_of_mvpoly_poly_lem_22 _ N _ _ _ p₀ 1 _ _ _ _ r.tensorPower.1 a₂
  have artinGaloisDef_1218 : ∀ G, ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ (G.map r.ι)) := fun G n => by rw [polynomial_rings_eq_lem_3870]; exact matrixLinearDef_1018 n
  have nz : ∀ S G c, coreArithmeticDef_382 p e.H e.μ ⊤ S → coreArithmeticDef_382 p e.H e.μ ⊤ G → ConvexMeasureCellNs6 r.φ₁ S G c → IsArtinGaloisNeZeroPred6 e.H ⊤ c → ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G →
      ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ S := fun S G c a b q u n d => ArtinGaloisNs2232.nu_2 r ((J.tac_step_4 r.core_arithmetic_dvd_lem_44.1).convex_measure_prop_lem_1812 r.core_arithmetic_dvd_lem_44.1 r.core_arithmetic_dvd_lem_44.2.1 (ideal_prime_eq_lem_50 r.core_arithmetic_dvd_lem_44.2.2.1)
    (prime_eventually_lem_4 a _) (prime_eventually_lem_4 b _) (wittSubspaceDef_846 q r.ι r.tensorPower.2.1) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 u _)) (artinGaloisDef_1218 G n)) (by rw [polynomial_rings_eq_lem_3870]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, h_step_hyp_51246, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (polynomial_rings_prop_lem_392 ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (polynomial_rings_prop_lem_392 ac' _) n'⟩,
    rfl, rfl, rfl, sum_le_lem_864, matrixMatrixDef_222, fun M matrixDef_390 => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, abs_exists_lem_148⟩ := s M matrixDef_390
  dsimp only at F O F' O' abs_exists_lem_148
  have ne : ∀ P P' P₁ : ArtinGaloisNs1088 e, ArtinGaloisNs2082 P P' → Eq P P₁ → ArtinGaloisNs2082 P₁ P' := fun P P' P₁ n q => (core_arithmetic_eq_lem_1400.1 _ _ ((core_arithmetic_eq_lem_1400.1 _ _ (core_arithmetic_eq_lem_1400.1 _ _ n).1).2.1 _ (.inr q))).1
  have coreArithmeticDef_1432 := polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.ideal_exists_lem_30 ha r F p₂.wn.1 (polynomial_rings_prop_lem_392 ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.ideal_exists_lem_30 ha' r F' (prime_eventually_lem_4 p₂.wn.2 (r.φ₁ ^ N)) coreArithmeticDef_1432
    (wittSubspaceDef_846 q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := core_arithmetic_eq_lem_20988 M matrixDef_390 a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ polynomial_rings_exists_of_coeff_lem_6 e1) sum_le_lem_864 (matrix_linear_iff_of_ideal_lem_14 y constantCoeff (computable_le_lem_16 _))
    (polynomial_rings_prop_lem_392 (matrix_linear_iff_lem_1092.1 F₂).1 _) (IsCoreArithmeticEqPred1214 (matrix_linear_iff_lem_1092.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, matrix_linear_exists_lem_712, h_eq_hyp_9582, h_step_hyp_41662, h_step_hyp_41910⟩ := core_arithmetic_eq_lem_20988 M matrixDef_390 a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ euclid_norm_eq_lem_8 e2) matrixMatrixDef_222 (matrix_linear_iff_of_ideal_lem_14 y' constantCoeff (computable_le_lem_16 _))
    (polynomial_rings_prop_lem_392 (matrix_linear_iff_lem_1092.1 F₂').1 _) (IsCoreArithmeticEqPred1214 (matrix_linear_iff_lem_1092.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, core_arithmetic_eq_lem_19260, matrix_abs_eq_lem_36 (core_arithmetic_eq_lem_21494 r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, matrix_linear_exists_lem_712, ha, ha', g2, h_eq_hyp_9582, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, artin_galois_eq_lem_10278⟩, ⟨F₂', h_step_hyp_41910⟩, ?_⟩
  show IsCoreArithmeticEqPred2976 a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * abelianHeightsDef_598 r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' abs_exists_lem_148 ha ha' p₁ q artinGaloisDef_1218 nz n n' m m' g2 coreArithmeticDef_2204 h_step_hyp_41662 ac' matrixDef_390
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := matrix_linear_iff_lem_1092.1 F
  have w₁ := J.ideal_eq_lem_368 ha J.pS (J.inj_eq_lem_382 r) ⟨φ₀, l₀, b₁⟩
  have IsAbsLePred194 := (J.core_arithmetic_dvd_lem_104 ha (J.matrix_eq_lem_36 J.pS) (y φ₀).1 y).1
  have h_eq_hyp_8876 := (J.core_arithmetic_dvd_lem_104 ha' (J.matrix_eq_lem_36 J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, schemes_curves_eq_lem_1120 p₁.up (core_arithmetic_eq_lem_7518 linear_recurrence_eq_lem_486), matrix_det_eq_zero_lem_2 q₁ p₁.polynomialRingsDef_124⟩
  have F₃ := matrix_linear_prop_lem_2404 F' r.ι r.tensorPower.2.1
  rw [matrix_abs_eq_lem_36 r.tensorPower.2.1] at F₃
  obtain ⟨z, Z, MatrixLinearSizeNs, s⟩ := J.core_arithmetic_prop_of_ideal_lem_4 ha' r.core_arithmetic_dvd_lem_44.1 (J.core_arithmetic_prop_of_ideal_coprime_lem ha ha' ok (matrixDef_390.pow_left 2) (K.matrix_mem_lem_130 m' (K.coprime_exists_lem_14 J.core_arithmetic_eq_lem_106 m)) (core_arithmetic_dvd_lem_44 r)
    (ideal_prime_surj_exists_lem pp r.tensorPower.2.1) (artinGaloisDef_1218 _ (nz _ _ _ w₁ p₁.wn.1 q₁ linear_recurrence_eq_lem_486 n)) (artinGaloisDef_1218 _ n')
    ⟨φ₀, l₀, matrix_linear_eq_lem_7702 b₁ r.ι r.tensorPower.2.1⟩ F₃ (matrix_linear_iff_of_ideal_lem_14 y r.ι (computable_le_lem_16 _)) (by
      rw [← core_arithmetic_eq_lem_22916 r.tensorPower.2.1, ideal_matrix_ne_zero_lem_2 q₁, ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 (matrix_linear_iff_lem_1092.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact abs_exists_lem_148)) (matrix_linear_iff_of_ideal_lem_14 y' r.ι (computable_le_lem_16 _))
  refine ⟨z, Z, MatrixLinearSizeNs, polynomial_rings_exists_lem_506 (κ := Q₁.a * P₁.a⁻¹) (norm_le_lem_270.2 fun q => (norm_le_lem_270.1 h_step_hyp_41662 q).matrix_det_eq_zero_lem_2 ?_ (norm_nonneg _) (K.core_arithmetic_mem_lem_518 m') (K.core_arithmetic_mem_lem_518 (K.coprime_exists_lem_14 J.core_arithmetic_eq_lem_106 g2))) ?_⟩
  · have := ((K.core_arithmetic_mem_lem_518 (K.coprime_exists_lem_14 J.core_arithmetic_eq_lem_106 m)).mul (norm_le_lem_270.1 coreArithmeticDef_2204 q).symm zero_le_one (norm_nonneg _)).mul (K.core_arithmetic_mem_lem_518 (K.coprime_exists_lem_14 J.core_arithmetic_eq_lem_106 g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.core_arithmetic_mem_lem_406 J.core_arithmetic_eq_lem_106 g2.1, K.core_arithmetic_mem_lem_1310 J.core_arithmetic_eq_lem_106 m.1, mul_one, one_mul] at this
  rw [← core_arithmetic_eq_lem_22916 r.tensorPower.2.1, ideal_matrix_ne_zero_lem_2 q₁, ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 (matrix_linear_iff_lem_1092.1 F').1), ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 IsAbsLePred194), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [ideal_matrix_ne_zero_lem_2 q]
  simp only [abelianHeightsDef_598, Matrix.map_mul, sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 IsAbsLePred194), mul_one,
    mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 h_eq_hyp_8876)])
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
