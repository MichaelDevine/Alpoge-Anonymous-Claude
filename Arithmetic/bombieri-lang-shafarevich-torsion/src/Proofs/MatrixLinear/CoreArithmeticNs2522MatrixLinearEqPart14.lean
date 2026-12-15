import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixSurj
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableIff24
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart4
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix SchemesCurvesGaloisNs4

open CategoryTheory in
private theorem matrix_linear_eq_lem_13674 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) :
    ∃ φ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))),
      ∀ σ P, (φ σ P).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16 :=
  ⟨{ toFun σ := (ArtinGaloisNs1088.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (by
       change SchemesCurvesNs36.specMap (RingHom.id ℂ) ≫ P.artinGaloisDef_16 = _
       simp [SchemesCurvesNs36.specMap]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (by
       change SchemesCurvesNs36.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.artinGaloisDef_16 =
         SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap (τ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16
       simp [SchemesCurvesNs36.specMap]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem matrix_linear_iff_lem_1242 (K : AlgClosureLoc10) [NumberField K] {e : AlgebraicNumbers →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : PolynomialRingsNs410.WittSubspaceNs24 e Λ f) (schemes_curves_eq_lem_248 : ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : SchemesCurvesNs602 K) (F : SchemesCurvesNs684 A e g) (c : WittSubspaceNs1084 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, PolynomialRingsRepresentsNs e y (f z) → ∃ P, ArtinGaloisNs1088.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : CoreArithmeticNs1034 A) y z, ArtinGaloisNs1088.map A e rfl P = F.exp (T z) → (c.SchemesCurvesNs414 P.artinGaloisDef_16 y ↔ PolynomialRingsRepresentsNs e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).artinGaloisDef_16 = specMap σ ≫ (F.exp (T z)).artinGaloisDef_16 →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.witt_subspace_exists_lem_108 K fun σ hσ => by
    let τ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine polynomial_rings_prop_lem_1640 tor (schemes_curves_eq_lem_248 τ).2 (fun w => ?_) (schemes_curves_eq_lem_248 τ).1
    obtain ⟨z, a, q⟩ := (schemes_curves_eq_lem_248 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (PolynomialRingsNs410.schemes_curves_ne_zero_lem_114 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.polynomial_rings_eq_lem_2166 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c (algebraMap K AlgebraicNumbers) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := PolynomialRingsNs410.inj_prop_lem_2 B e ((SchemesCurvesNs36.ArtinGaloisNs1088.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.ArtinGaloisNs1958 (u z').artinGaloisDef_16 _ from (congrArg (c.ArtinGaloisNs1958 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.combinatorics_graph_eq_lem_1180 {K : AlgClosureLoc10} [NumberField K] {g k m n q R : ℕ} {c : ArtinGaloisNs2698 g k m} {ζ : AlgebraicNumbers}
    (v : c.CoreArithmeticModelNs K n) (coreArithmeticDef_826 : c.ConvexMeasureNs1206 ζ q R) {e : AlgebraicNumbers →+* ℂ} (he : e ζ = ex (1 / (artinGaloisDef_112 g k : ℂ) ^ 2)) :
    ∃ (A : SchemesCurvesNs602 K) (F : SchemesCurvesNs684 A e g) (Y : PolynomialRingsNs254 g q m _ _),
      c.ArtinGaloisNs138 A ∧ F.SchemesCurvesNs554 Y ∧ Y.PolynomialRingsNs412 e c := by
  have k₀ := v.ne_zero
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  obtain ⟨Ω, κ, h_step_hyp_61992, inf_place_fld_8, table⟩ := coreArithmeticDef_826.table.matrix_linear_eq_of_submodule_matrix_lem_20 M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (up (0 : MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k))) = 0 :=
    (congrArg _ matrix_linear_eq_zero_lem_854).trans (smul_zero _)
  have hy (b) : CoreArithmeticNs2522.matrixMatrixDef_44 8 Ω b = κ * e (c.matrixMatrixDef_44 b) := by
    obtain ⟨b', q⟩ := matrix_linear_eq_lem_6850 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, witt_subspace_ne_zero_lem_248 h_step_hyp_61992, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add, witt_eq_of_prime_lem_20 b', q,
      show polynomial_rings_ne_zero_of_matrix_abs_lem ((2 * k) • up b) = (2 * k) • polynomial_rings_ne_zero_of_matrix_abs_lem (up b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, CoreArithmeticNs2522.matrixMatrixDef_44, witt_eq_of_prime_lem_20]
    simp only [Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := matrixLinearDef_746 h_step_hyp_61992 k₀ (L := c.submodule_eq_lem_8) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.matrix_linear_prop_of_submodule_abs_lem_6 inf_place_fld_8 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show CoreArithmeticNs2522.matrixMatrixDef_44 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ inf_place_fld_8]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.matrix_linear_eq_zero_of_matrix_sum_lem.trans (by
      simp only [c.matrix_linear_iff_lem_524 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have cone := @h.sum_prod_iff_of_submodule_lem _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  have core_arithmetic_eq_zero_lem_680 : PolynomialRingsRepresentsNs e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, polynomial_rings_eq_lem_2166, coord, conj⟩ := matrix_linear_iff_lem_1242 K tor
    fun σ => ⟨core_arithmetic_eq_zero_lem_680.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.nat_deg_ne_zero_of_coeff_lem.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.nat_deg_ne_zero_of_coeff_lem.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have combinatorics_graph_eq_lem_462 : Function.Surjective j := F.val_fld_6328.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans coreArithmeticDef_826.dvd
  have exponent (l) : j (q • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := zmodZmodDef (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : MatrixLinearNs1568 (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, coreArithmeticDef_826.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (IsMatrixLinearNeZeroPred10 g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := CombinatoricsGraphNs30.matrixSurjDef h_step_hyp_61992 (left_ne_zero_of_mul (hr ▸ k₀)) j combinatorics_graph_eq_lem_462 (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.CoreArithmeticNs218 G ↔ X.CoreArithmeticNs218 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := matrix_linear_eq_lem_13674 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).matrix_linear_eq_lem_2868 σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.matrix_linear_eq_zero_of_matrix_sum_lem)
      (submodule_sum_ne_zero_lem _ _ _ _ X _ (theta.1 (CombinatoricsGraphNs30.core_arithmetic_eq_lem_11064 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 core_arithmetic_eq_zero_lem_680, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg ArtinGaloisNs1088.artinGaloisDef_16 q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (convex_measure_exists_lem_240 Ω a) = _ from hb, show f (convex_measure_exists_lem_240 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := combinatorics_graph_eq_lem_462 (ArtinGaloisNs1088.map A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (forms y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (forms y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : PolynomialRingsRepresentsNs e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end CoreArithmeticNs2522
