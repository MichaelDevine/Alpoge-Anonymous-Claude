import Proofs.CoreArithmetic.CoreArithmeticNs2402MatrixAbsEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticEqPart5
import Proofs.CoreArithmetic.XCoreArithmeticEqPart13
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : CoreArithmeticNs1920 n A}
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N : ℕ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {A B : Type} [CommRing A] [CommRing B]
variable (e) in
structure CoreArithmeticNs266 : Prop extends CoreArithmeticNs2114 e where
  W : CoreArithmeticNs1810 p e.H e.μ ⊤
  tendsto_eq_lem_400 : IsMatrixLinearEqPred1916
  matrix_linear_exists_lem_1406 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticMemPred24 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e
  prop_fld_1136 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : CoreArithmeticNs1920 _ B), MatrixLinearNs1720 p B → Lift p φ → IsCoreArithmeticDvdPred p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G') → ∃ Z, AbelianHeightsNs112 e.H e.μ ⊤ Z ∧ CoreArithmeticNs3732 e.H e.μ (ex e.H ((p : B) • Z) * abelianHeightsDef_598 φ G Γ N)
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : MatrixLinearNs1250 m e.W →+* MatrixLinearNs1250 m e.W) G₁ val_fld_2232 Γ, IsCoreArithmeticEqPred306 p φ ψ →
    ArtinGaloisNs2220 p e.H e.μ ⊤ ψ G G' γ G₁ val_fld_2232 Γ → Pair p e.H e.μ ⊤ ψ N G₁ val_fld_2232 Γ
theorem core_arithmetic_eq_lem_1138 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) CoreArithmeticNs2114) (W : IsCoreArithmeticEqPred814) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (cp : IsMatrixLinearEqPred1916) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) CoreArithmeticNs266 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (k.core_arithmetic_eq_lem_264 (W.core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 (abs_lt_lem_186 W mvpolyPolyIdealDef_138) ((core_arithmetic_prop_lem_3628 core_arithmetic_eq_lem_16218).core_arithmetic_eq_lem_264 (core_arithmetic_prop_lem_3628 (core_arithmetic_eq_lem_19324 mvpolyPolyIdealDef_138)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.matrix_linear_eq_lem_7568 a).2.2 m ψ _ _ _ w b).1⟩)
namespace CoreArithmeticNs266
open PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402.CoreArithmeticNs3888
variable (J : CoreArithmeticNs266 e)
include J
theorem matrix_det_eq_lem_84 {b h G G'} (w : e.CoreArithmeticNs2910 ⊤ b h G) (w' : e.CoreArithmeticNs2910 ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.convexMeasureDef_680 w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem sumDef_32 (ok : IsInjAbsLePred4 e) (c : L.Coprime p) {a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ matrix_linear_exists_lem_1216 D p 3) {j : e.W →+* A} {φ : A →+* A} (t : ConvexMeasureDynNs e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : MatrixLinearNs1720 p B) (l : Lift p ψ) (s : IsSaturated p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (linear_recurrence_eq_lem_228 : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G)) (u' : IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G')) (F : IsIdealExistsPred74 a ψ G x k)
    (F' : IsIdealExistsPred74 a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : IsMatrixLinearExistsPred478 a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * abelianHeightsDef_598 ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    IsMatrixLinearExistsPred478 a a' N κ i x x' (k'⁻¹ * abelianHeightsDef_598 ψ G Γ N * k) := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, G₁, b, c₁⟩ := matrix_linear_iff_lem_1092.1 F
  obtain ⟨k1', matrix_linear_eq_lem_1882, val_fld_2232, b', c₁'⟩ := matrix_linear_iff_lem_1092.1 F'
  have E := J.tac_step_4 P
  have q := E.core_arithmetic_eq_lem_3572 pr
  obtain ⟨Z, z, f⟩ := J.prop_fld_1136 B ψ N G G' Γ P l (fun v d => s v (core_arithmetic_eq_of_ideal_lem_6 t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * abelianHeightsDef_598 ψ G Γ N * k) P.1 (matrix_linear_eq_lem_128 P) k1' matrix_linear_eq_lem_1882 z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 k1'), ← mul_assoc]; exact matrix_linear_le_lem_816 f linear_recurrence_eq_lem_500)
  exact J.matrix_linear_exists_lem_1406 ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ val_fld_2232 _ Y P l s bi f1 f2 linear_recurrence_eq_lem_228 b b'
    (core_arithmetic_prop_of_det_abs_lem E.w P c₁ (J.ideal_eq_lem_368 ha P l b) (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486) linear_recurrence_eq_lem_500 u) ⟨⟨J.ideal_eq_lem_368 ha P l b, J.ideal_eq_lem_368 ha' P l b'⟩, core_arithmetic_eq_lem_4844 (linear_recurrence_eq_lem_872 k1') q.up linear_recurrence_eq_lem_486,
      matrix_det_eq_zero_lem_2 c₁ (matrix_det_eq_zero_lem_2 q.polynomialRingsDef_124 (matrix_eq_lem_2070 c₁' (det_eq_of_matrix_lem_126 k1')))⟩ y g h
theorem core_arithmetic_exists_lem_598 {a : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : PolynomialRingsNs1660 e.toLoc) {φ₂ : MatrixLinearNs1250 2 e.W →+* MatrixLinearNs1250 2 e.W} (w : IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 φ₂)
    {matrixDef_332 : MatrixLinearNs1250 2 e.W →+* MatrixLinearNs1250 1 e.W} (h1 : r.φ₁.comp matrixDef_332 = matrixDef_332.comp φ₂) (h2 : constantCoeff.comp matrixDef_332 = constantCoeff) {G f k}
    (wn : coreArithmeticDef_382 p e.H e.μ ⊤ G) (F : IsIdealExistsPred74 a r.φ₁ (G.map matrixDef_332) f k) : ∃ f₂ k₂, IsIdealExistsPred74 a φ₂ G f₂ k₂ ∧ matrixDef_332.comp f₂ = f ∧ k₂.map matrixDef_332 = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l₀
  have artinGaloisDef_144 := matrix_linear_prop_lem_1016 F constantCoeff (core_arithmetic_eq_lem_21494 r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.core_arithmetic_eq_lem_1748 o J.core_arithmetic_eq_lem_3080 w wn (by rw [← h2]; exact artinGaloisDef_144)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.core_arithmetic_eq_lem_1748 o J.core_arithmetic_eq_lem_3080 r.tensorPower.1 (prime_eventually_lem_4 wn matrixDef_332) artinGaloisDef_144).unique (y₁ := (matrixDef_332.comp f₂, k₂.map matrixDef_332))
    (y₂ := (f, k)) ⟨matrix_linear_prop_lem_1016 F₂ matrixDef_332 h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end CoreArithmeticNs266
set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_2852 (J : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) CoreArithmeticNs266) (two : IsCoreArithmeticExistsPred44) : IsCoreArithmeticEqPred1492 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2820.up ( (J.core_arithmetic_eq_lem_264 (core_arithmetic_exists_lem_680 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, h_step_hyp_51246, δ, v, v', t', -, h_eq_hyp_3750, o, o'⟩ := id k₂
  obtain rfl := J.matrix_det_eq_lem_84 w v
  obtain rfl := J.matrix_det_eq_lem_84 w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.convexMeasureDef_680 w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, matrixDef_332, pj, β, w₂, st, matrix_linear_eq_lem_4104, coreArithmeticDef_2754, h_le_hyp_3966, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := core_arithmetic_eq_lem_224 J.matrix_linear_eq_lem_7568.1 hx ar h_eq_hyp_3750
  have p₂ := J.abs_ne_zero_of_mvpoly_poly_lem_22 _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.core_arithmetic_eq_lem_3080 p 2 _ _ J.W.hp.1 J.matrix_linear_eq_lem_7568 J.ideal_mem_lem_64
  obtain ⟨h_ne_hyp_174, φ', -, f1, f2⟩ := (J.core_arithmetic_eq_lem_3080 p 0 _ _ J.W.hp.1 r.core_arithmetic_dvd_lem_44.1 r.core_arithmetic_dvd_lem_44.2.1).2.2.2.2.2.2.2
  rw [polynomial_rings_eq_lem_3870] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, h_le_hyp_10052, h_step_hyp_37922, u, s₁, rfl, linear_recurrence_eq_lem_228, i₂⟩ := PrimeStruct126 J.tendsto_eq_lem_400 J.W.hp.1 P₂.1 (l₂ _ w₂) (artin_galois_exists_of_poly_lem e.H e.μ S * artin_galois_exists_of_poly_lem e.H e.μ S')
    h_ne_hyp_174 st (h_le_hyp_3966 φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun matrix_linear_eq_lem_4104 _).symm ▸ (by
      rw [map_mul]; exact (matrixLinearDef_1018 n).mul (matrixLinearDef_1018 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.core_arithmetic_dvd_lem_44.1 (r.ι.comp (matrixDef_332 1))
    (by rw [map_mul]; exact (matrixLinearDef_1018 o).mul (matrixLinearDef_1018 o'))
  rw [map_mul, IsUnit.mul_iff, ← polynomial_rings_eq_lem_3870, ← polynomial_rings_eq_lem_3870] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, abs_exists_lem_148⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.core_arithmetic_exists_lem_598 ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.core_arithmetic_exists_lem_598 ha' r w₂ (hx 0).1 (hx 0).2.1 (prime_eventually_lem_4 p₂.wn.2 (φ₂ ^ N)) ((matrix_abs_eq_lem_36 (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (matrixDef_332 1) = constantCoeff.comp (matrixDef_332 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : MatrixLinearNs1250 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * abelianHeightsDef_598 χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * abelianHeightsDef_598 φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, core_arithmetic_eq_lem_22916 q, sum_iff_lem_76 (det_eq_of_matrix_lem_126 (matrix_linear_iff_lem_1092.1 F₃).1)]
  have h_le_hyp_10052 := core_arithmetic_prop_lem_1564 (J.sumDef_32 ok (c.pow_left 2) ha ha' (K.matrix_mem_lem_130 m' (K.coprime_exists_lem_14 J.core_arithmetic_eq_lem_106 m)) (core_arithmetic_dvd_lem_44 r) (i := i.comp C) PB h_le_hyp_10052 s₁ (RingHom.ext coreArithmeticDef_2754)
    f1 f2 linear_recurrence_eq_lem_228 (ideal_prime_surj_exists_lem p₂ h_step_hyp_37922) u.1 u.2 (matrix_linear_prop_lem_2404 F₂ i h_step_hyp_37922) (matrix_abs_eq_lem_36 h_step_hyp_37922 N S' ▸ matrix_linear_prop_lem_2404 F₃ i h_step_hyp_37922) (by
      rw [g _ i ψ h_step_hyp_37922]
      have : IsMatrixLinearExistsPred478 a a' N _ _ ((r.ι.comp (matrixDef_332 0)).comp f) ((r.ι.comp (matrixDef_332 0)).comp f') (Matrix.map _ (r.ι.comp (matrixDef_332 0))) :=
        (congrArg (IsCoreArithmeticEqPred2976 a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp abs_exists_lem_148
      rw [← matrix_linear_eq_lem_4104] at this
      exact this)) β₂
  rw [g _ i ψ h_step_hyp_37922] at h_le_hyp_10052
  replace h_le_hyp_10052 : IsMatrixLinearExistsPred478 a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := h_le_hyp_10052
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at h_le_hyp_10052
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (matrixDef_332 1).comp f, k.map (matrixDef_332 1), (matrixDef_332 1).comp f', k'.map (matrixDef_332 1), rfl, rfl,
    ⟨matrix_linear_prop_lem_2404 F₂ _ (hx 1).1, (congrArg (fun τ : MatrixLinearNs1250 2 e.W →+* e.W => IsSubmoduleLtPred2 a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨matrix_abs_eq_lem_36 (hx 1).1 N S' ▸ matrix_linear_prop_lem_2404 F₃ _ (hx 1).1, (congrArg (fun τ : MatrixLinearNs1250 2 e.W →+* e.W => IsSubmoduleLtPred2 a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (IsCoreArithmeticEqPred2976 a a' r N _ ((matrixDef_332 1).comp f) ((matrixDef_332 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_le_hyp_10052⟩)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
