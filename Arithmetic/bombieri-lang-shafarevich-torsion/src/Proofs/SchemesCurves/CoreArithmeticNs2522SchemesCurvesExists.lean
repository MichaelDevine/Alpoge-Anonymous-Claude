import Proofs.CoreArithmetic.CoreArithmeticNs120CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart26
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1864
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesExists

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private MatrixLinearNs2484.core_arithmetic_exists_of_matrix_lem from Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesExists in
theorem SchemesCurvesNs684.schemes_curves_exists_lem_292 {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e g} (F : SchemesCurvesNs684 A e g) {χ}
    (hχ : MatrixLinearNs316 χ) : ∃ E k, k ≠ 0 ∧ MatrixLinearNs780 F.complex E k ∧ ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : SchemesCurvesNs36.SchemesCurvesStruct78 (X := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) F.parameter F.exp := ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  obtain ⟨H, pos, int⟩ := SchemesCurvesNs286.T.schemes_curves_prop_lem_330 x (SchemesCurvesNs36.schemes_curves_eq_lem_1756 _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := MatrixLinearNs2484.core_arithmetic_exists_of_matrix_lem F.val_fld_1082 pos fun a b => int _ (mem a) _ (mem b)
  exact (matrix_linear_eq_lem_11408 K A e _ F χ hχ E 0 hE).schemes_curves_exists_lem_292

theorem schemes_curves_eq_lem_1878 : IsCoreArithmeticExistsPred122 := by
  refine ⟨fun g hg => ⟨16 * coreArithmeticDef_1530 g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := matrix_linear_eq_lem_10028 K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.schemes_curves_exists_lem_292 hχ
  exact ⟨k, fun N => schemes_curves_ne_zero_lem_156 K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {e : AlgebraicNumbers →+* ℂ} {g k N m : ℕ}

private theorem matrix_eq_lem_46 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : ArtinGaloisNs1088 A i) :
    ArtinGaloisNs1088.map A ψ' h' (ArtinGaloisNs1088.map A ψ h P) = ArtinGaloisNs1088.map A χ h'' P := CoreArithmeticNs1650.SchemesCurvesNs450.schemes_curves_eq_lem_1958 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) w h h' h'' P

private theorem mvpoly_poly_iff_lem_8 (P : ArtinGaloisNs1088 A σ) : ArtinGaloisNs1088.map A (RingHom.id ℂ) σ.id_comp P = P := ArtinGaloisNs1088.ext (by
  change specMap (RingHom.id ℂ) ≫ P.artinGaloisDef_16 = _
  simp [specMap])

private theorem ArtinGaloisNs422.schemes_curves_iff_of_mvpoly_poly_lem (X : ArtinGaloisNs422 A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : ArtinGaloisNs1088.map A τ h (X.SchemesCurvesNs32 x) = X.SchemesCurvesNs32 x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, inf_place_fld_8, q⟩ := (X.matrix_linear_iff_lem_490 τ h (P := X.SchemesCurvesNs32 x) (X.mvpolyPolyDef_1202 x) x').1 move
  rw [q, mvpoly_poly_eq_lem_864 (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n inf_place_fld_8), ← map_eval, map_eq_zero]

open private schemes_curves_exists_of_mvpoly_poly_lem from Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart5 in
private theorem ArtinGaloisNs422.schemes_curves_prop_lem_1418 [NumberField K] (X : ArtinGaloisNs422 A (e.comp (algebraMap K AlgebraicNumbers)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : ArtinGaloisNs1088 A (RingHom.id K)} (off : IsCoreArithmeticNeZeroPred36 P) : IsAbelianHeightsExistsPred38 P := by
  intro O h_step_hyp_54108
  obtain ⟨a, ha⟩ := X.surj_eq_lem_76 (ArtinGaloisNs1088.map A _ (RingHom.comp_id _) P)
  let c := X.artin_galois_iff_of_mvpoly_poly_lem_72
  refine (schemes_curves_exists_of_mvpoly_poly_lem ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.SchemesCurvesNs32 x).hom)
    X.surj_eq_lem_76 X.mvpolyPolyDef_1202 (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) h_step_hyp_54108).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (specMap (e.comp (algebraMap K AlgebraicNumbers)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (mvpoly_poly_eq_lem_864 hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : ArtinGaloisNs1088.map A τ h (X.SchemesCurvesNs32 a) = X.SchemesCurvesNs32 a := by
    rw [ha]
    exact matrix_eq_lem_46 h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : ArtinGaloisNs1088.map A τ h (X.SchemesCurvesNs32 x) = X.SchemesCurvesNs32 x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.schemes_curves_iff_of_mvpoly_poly_lem move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.schemes_curves_iff_of_mvpoly_poly_lem (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have IsConvexMeasureExistsPred82 (x) : X.SchemesCurvesNs32 x ∈ X.SchemesCurvesNs32 '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((mvpoly_poly_iff_lem_8 _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, nat_deg_ne_zero_of_coeff_lem, ⟨x, hx⟩, schemes_curves_eq_lem_248⟩ := core_arithmetic_exists_of_matrix_surj_lem X.absDef_314 (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact AbelianHeightsNs520.polynomial_rings_prop_of_mvpoly_poly_lem_26 X.matrix_linear_iff_lem_10 hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.surj_eq_lem_76 (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.matrix_linear_eq_zero_lem_1328, smul_zero]) IsConvexMeasureExistsPred82
  obtain ⟨B, φ, sub, lt, mem⟩ := X.core_arithmetic_exists_lem_1180 N₀ hN hp p₁ δ₀ nat_deg_ne_zero_of_coeff_lem fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (matrix_eq_lem_46 (A := A) τ.symm_comp h h' _ y).trans (mvpoly_poly_iff_lem_8 y)
    refine schemes_curves_eq_lem_248 ((ArtinGaloisNs1088.map A _ h).toAddEquiv (ArtinGaloisNs1088.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (matrix_eq_lem_46 τ.comp_symm h' h _ y).trans (mvpoly_poly_iff_lem_8 y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.surj_eq_lem_76 y
    obtain ⟨y', q⟩ := X.surj_eq_lem_76 (ArtinGaloisNs1088.map A _ h (X.SchemesCurvesNs32 y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]
    exact ⟨key q.symm, key ((congrArg (ArtinGaloisNs1088.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [matrix_eq_lem_46 rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem schemes_curves_eq_lem_1164 : IsCoreArithmeticEqPred422 := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := schemes_curves_eq_lem_1878.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.schemes_curves_prop_lem_1418 (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := core_arithmetic_exists_lem_1310 B (e.comp (algebraMap K AlgebraicNumbers))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A)
    (algebraMap K AlgebraicNumbers) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open CoreArithmeticNs120 in
theorem schemes_curves_exists_of_discr_finrank_lem {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : WittSubspaceNs424.PolynomialRingsNs780 e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (matrix_linear_eq_lem_10600 : (discr K).natAbs ≤ n) (good : IsArtinGaloisLePred30 b n A) (i : AlgebraicNumbers →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (ArtinGaloisNs422 A (i.comp (algebraMap K AlgebraicNumbers)) (dim A)
      (abelianHeightsDef_578 b (abelianHeightsDef_378 b n (artinGaloisDef_182 e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := matrix_linear_eq_lem_10028 K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (core_arithmetic_eq_lem_3582 e C h b n _ le_rfl).abelian_heights_exists_lem_138 K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, matrix_linear_eq_lem_10600⟩ good.2 χ hχ
  exact schemes_curves_ne_zero_lem_156 K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end CoreArithmeticNs2522
