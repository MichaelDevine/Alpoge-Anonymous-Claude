import Proofs.CoreArithmetic.CoreArithmeticNs2402MvpolyPolyCoeff
import Proofs.CoreArithmetic.XCoreArithmeticEqPart6

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : CoreArithmeticNs1920 n A}
theorem matrix_abs_eq_lem_36 (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : CoreArithmeticNs1920 n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← artin_galois_eq_lem_4024, ← artin_galois_eq_lem_4024, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem core_arithmetic_eq_lem_22916 (e : ψ.comp τ = τ.comp φ) : (abelianHeightsDef_598 φ G Γ N).map τ = abelianHeightsDef_598 ψ (G.map τ) (Γ.map τ) N := by
  rw [abelianHeightsDef_598, abelianHeightsDef_598, Matrix.map_mul, matrix_abs_eq_lem_36 e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [matrix_abs_eq_lem_30, matrix_abs_eq_lem_30, Matrix.map_mul, matrix_abs_eq_lem_36 e, ih]
theorem ideal_prime_surj_exists_lem (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨prime_eventually_lem_4 a.wn.1 τ, prime_eventually_lem_4 a.wn.2 τ⟩, core_arithmetic_eq_lem_1586 a.up τ, wittSubspaceDef_846 a.polynomialRingsDef_124 τ e⟩
theorem ideal_matrix_ne_zero_lem_2 (a : ConvexMeasureCellNs6 φ G₁ G c) : abelianHeightsDef_598 φ G₁ (Γ * c) N = abelianHeightsDef_598 φ G Γ N * c := by
  rw [abelianHeightsDef_598, abelianHeightsDef_598, Matrix.map_mul, mul_assoc, mul_assoc, matrix_abs_eq_lem_48 a]
theorem core_arithmetic_eq_of_ideal_lem_6 (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : IsCoreArithmeticDvdPred p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem PrimeStruct126 (cp : IsMatrixLinearEqPred1916) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : MatrixLinearNs1720 p B) (s : IsSaturated p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : MatrixLinearNs1720 p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), MatrixLinearNs1720 p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ IsSaturated p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, core_arithmetic_eq_lem_23628⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := core_arithmetic_eq_lem_23628 B τ P.2 u
  obtain ⟨β', h7, -⟩ := core_arithmetic_eq_lem_23628 R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (core_arithmetic_eq_lem_23628 B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem core_arithmetic_eq_lem_224 (r : IsRegular (p : A)) {φ₁ : MatrixLinearNs1250 1 A →+* MatrixLinearNs1250 1 A} {φ₂ : MatrixLinearNs1250 2 A →+* MatrixLinearNs1250 2 A} {matrixDef_332 : Fin 2 → MatrixLinearNs1250 2 A →+* MatrixLinearNs1250 1 A}
    {pr : Fin 2 → MatrixLinearNs1250 1 A →+* MatrixLinearNs1250 2 A} (h : ∀ i, φ₁.comp (matrixDef_332 i) = (matrixDef_332 i).comp φ₂ ∧ constantCoeff.comp (matrixDef_332 i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (matrixDef_332 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ h_step_hyp_53730 V₁ : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 A)} (a : ArtinGaloisNs2220 p H μ Λ φ₁ G G' Γ U U' V) (b : ArtinGaloisNs2220 p H μ Λ φ₁ G G' Γ U₁ h_step_hyp_53730 V₁) :
    ∃ S S' T, ArtinGaloisNs2220 p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (matrixDef_332 0) = U ∧ S'.map (matrixDef_332 0) = U' ∧ T.map (matrixDef_332 0) = V) ∧
      S.map (matrixDef_332 1) = U₁ ∧ S'.map (matrixDef_332 1) = h_step_hyp_53730 ∧ T.map (matrixDef_332 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, rfl, polynomial_rings_eq_lem_3516, rfl⟩ := b
  obtain rfl := matrix_eq_lem_2368 r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have abelianHeightsDef_792 : ∀ i (M : CoreArithmeticNs1920 n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 A)), (M.map (pr j)).map (matrixDef_332 i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : MatrixLinearNs1250 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have artinGaloisDef_152 : ∀ i (M : CoreArithmeticNs1920 n A), (M.map C).map (matrixDef_332 i) = M.map C := fun i M => by rw [← abelianHeightsDef_792 i M, ap, ite_eq_left rfl]
  have k : ∀ u v : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 A), IsArtinGaloisNeZeroPred6 H Λ u ∧ u.map constantCoeff = 1 → IsArtinGaloisNeZeroPred6 H Λ v ∧ v.map constantCoeff = 1 →
      (IsArtinGaloisNeZeroPred6 H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (matrixDef_332 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (matrixDef_332 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (matrixDef_332 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 a.1 _) (polynomial_rings_prop_lem_392 b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 A)) (z : CoreArithmeticNs1920 n (MatrixLinearNs1250 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨matrix_linear_eq_lem_12938, d3, linear_recurrence_eq_lem_228⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨combinatoricsGraphDef_634, core_arithmetic_le_lem_3474, linear_recurrence_eq_lem_836⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (abelianHeightsDef_792 · Γ) a1 mvpoly_poly_eq_lem_1986
  have e2 := q _ _ _ _ _ (Γ.map C * coeffDef_30 p H μ _) (fun i => by rw [Matrix.map_mul, abelianHeightsDef_792, linear_recurrence_eq_lem_474]) a2 polynomial_rings_eq_lem_4406
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (matrixDef_332 i) = (y.map (matrixDef_332 i)).map φ₁ := fun i => (congrArg (fun f : MatrixLinearNs1250 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 combinatoricsGraphDef_634.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, linear_recurrence_eq_lem_474, sum_iff_lem_76 (det_eq_of_matrix_lem_126 combinatoricsGraphDef_634.1), sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 matrix_linear_eq_lem_12938.1 φ₂)), t, artinGaloisDef_152, d1, d2, d3, core_arithmetic_le_lem_3474, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 a.2.2.2.1)], by rw [← polynomial_rings_eq_lem_3516, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 b.2.2.2.1)]⟩
end

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N : ℕ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {A B : Type} [CommRing A] [CommRing B]
theorem core_arithmetic_prop_lem_1564 {a a' : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : IsMatrixLinearExistsPred478 a a' N κ j x x' Γ) (τ : A →+* B) :
    IsMatrixLinearExistsPred478 a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, matrix_linear_iff_of_ideal_lem_14 t τ (computable_le_lem_16 τ), by rw [← Matrix.map_mul]; exact mvpoly_poly_eq_lem_1984 τ s⟩
variable (e) in
structure CoreArithmeticNs3888 : Prop extends CoreArithmeticNs2114 e where
  W : CoreArithmeticNs1810 p e.H e.μ ⊤
  tendsto_eq_lem_400 : IsMatrixLinearEqPred1916
  matrix_linear_exists_lem_1406 : IsCoreArithmeticMemPred60 (rfl : AbsStruct106 = PolynomialRingsNs1928 _) e
  prop_fld_1136 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : CoreArithmeticNs1920 _ B), MatrixLinearNs1720 p B → Lift p φ → IsCoreArithmeticDvdPred p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G') → ∃ Z, AbelianHeightsNs112 e.H e.μ ⊤ Z ∧ CoreArithmeticNs3732 e.H e.μ (ex e.H ((p : B) • Z) * abelianHeightsDef_598 φ G Γ N)
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : MatrixLinearNs1250 m e.W →+* MatrixLinearNs1250 m e.W) G₁ val_fld_2232 Γ, IsCoreArithmeticEqPred306 p φ ψ →
    ArtinGaloisNs2220 p e.H e.μ ⊤ ψ G G' γ G₁ val_fld_2232 Γ → Pair p e.H e.μ ⊤ ψ N G₁ val_fld_2232 Γ
theorem polynomial_rings_le_lem_1506 (k : PolynomialRingsNs1928 CoreArithmeticNs2114) (W : IsCoreArithmeticEqPred1738) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (cp : IsMatrixLinearEqPred1916) : PolynomialRingsNs1928 CoreArithmeticNs3888 := (k.core_arithmetic_eq_lem_264 (W.core_arithmetic_eq_lem_264 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 (matrix_linear_exists_lem_1406 W mvpolyPolyIdealDef_138) ((polyDef_58 nat_deg_exists_lem).core_arithmetic_eq_lem_264 (polyDef_58 (IsMvpolyPolyIdealExistsPred70 mvpolyPolyIdealDef_138)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.matrix_linear_eq_lem_7568 a).2.2 m ψ _ _ _ w b).1⟩
namespace CoreArithmeticNs3888
variable (J : CoreArithmeticNs3888 e)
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
end CoreArithmeticNs3888

set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_11432 (J : PolynomialRingsNs1928 CoreArithmeticNs3888) (two : MeasurableExpNormStruct) : IsCoreArithmeticEqPred754 := (J.core_arithmetic_eq_lem_264 (zmodDef_250 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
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
    (congrArg (IsCoreArithmeticEqPred2976 a a' r N _ ((matrixDef_332 1).comp f) ((matrixDef_332 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_le_hyp_10052⟩

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
