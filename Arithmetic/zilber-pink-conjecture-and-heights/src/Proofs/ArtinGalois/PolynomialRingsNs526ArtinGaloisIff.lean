import Proofs.PolynomialRings.PolynomialRingsNs526InjExists4
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Polynomial PureShimura.CoreArithmeticNs3762 Subring ArtinGaloisNs530

theorem artin_galois_iff_lem_584 (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset AlgebraicNumbers) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : AlgebraicNumbers, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := coeff_exists_lem_34 V A
  haveI := (schemes_curves_finite_lem_32 (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (ideal_mem_lem_20 a))).fintype
  let P : AlgebraicNumbers[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (cont_measurable_norm_eq_lem g a).2⟩)
  have e : P.map (algebraMap AlgebraicNumbers ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := coeff_exists_lem_34 V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (matrix_linear_mem_of_submodule_matrix_lem_6 (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap AlgebraicNumbers ℂ)).map σ.toRingHom = P.map (algebraMap AlgebraicNumbers ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem artin_galois_le_lem_232 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) {F : Type} [Field F] [Algebra AlgebraicNumbers F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : MatrixLinearNs2828 t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ AlgebraicNumbers) : (inclusion (le_sup_left : S ≤ S ⊔ IsAbelianHeightsLePred24 F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ IsAbelianHeightsLePred24 F W)).toAlgebra
  obtain ⟨mvpoly_poly_eq_lem_1152, -, -, -, nm⟩ := schemes_curves_eq_lem_1186 n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ IsAbelianHeightsLePred24 F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, scheme_eq_lem_284⟩ := schemes_curves_finite_of_mvpoly_poly_lem (R := S) (((algebraMap AlgebraicNumbers F).comp (W.subtype.codRestrict AlgebraicNumbers fun x => q _ x.2)).codRestrict (S ⊔ IsAbelianHeightsLePred24 F W)
    fun x => le_sup_right (a := S) (matrix_linear_mem_lem_932 x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (abelian_heights_le_lem_778 fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ IsAbelianHeightsLePred24 F W ≤ T.toSubring.map (S ⊔ IsAbelianHeightsLePred24 F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 scheme_eq_lem_284
  exact RingHom.etale_algebraMap.2 PolynomialRingsNs2190.polynomial_rings_prop_lem_1710

theorem core_arithmetic_eq_of_matrix_lem_476 (artin_galois_exists_lem_598 : IsTotDegExistsPred4) (dec : IsMatrixExistsPred16) (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) : CoreArithmeticNs2850 := by
  intro D C s K W l H N A p hp v P M j E lv core_arithmetic_eq_of_prime_lem_4 hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.measurableDef_2 M lv core_arithmetic_eq_of_prime_lem_4 j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have matrixLinearDef_486 : B ≤ W.ConvexMeasureSitesNs M := hB ▸ sup_le (A.schemes_curves_le_lem_446 lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | ArtinGaloisNs78 v.V g.1 ∧ MatrixLinearNs2044 C g.1 M ∧ ∀ b : B, W.CoreArithmeticNs3204 g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.polynomial_rings_prop_lem_216 lv w.2.1 u.2.1 (matrixLinearDef_486 (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .core_arithmetic_eq_lem_114, fun b => A.polynomial_rings_lt_lem_22 lv.1 (matrixLinearDef_486 b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.artin_galois_eq_lem_822 (P.polynomial_rings_exists_lem u.1) lv u.2.1 (matrixLinearDef_486 b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.CoreArithmeticNs3204 g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.polynomial_rings_iff_lem_76 (P.polynomial_rings_exists_lem u.1) lv u.2.1; ((k _ (matrixLinearDef_486 b.2) _).1 (u.2.2 b)).symm.trans ((k _ (matrixLinearDef_486 b.2) _).1 w)
  have ex : ∀ σ, ArtinGaloisNs78 v.V σ → MatrixLinearNs2044 C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.polynomial_rings_iff_lem_76 (P.polynomial_rings_exists_lem d) lv m
    have f := fun a => A.polynomial_rings_eq_lem_358 (a := a) (j := j) c (P.polynomial_rings_exists_lem d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (schemes_curves_mem_lem_4 m)))
          fun a m => hB.le (schemes_curves_mem_lem_14 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (matrixLinearDef_486 b.2) _).2 rfl⟩
  have polynomial_rings_eq_lem : ∀ σ, ArtinGaloisNs846 v.V σ → MatrixLinearNs2044 C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.polynomial_rings_eq_lem_5384 σ M i lv core_arithmetic_eq_of_prime_lem_4; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, measurableDef_2, sp, fx⟩ := artin_galois_exists_lem_598 p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.measurableDef_2 j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (polynomial_rings_eq_lem σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.polynomial_rings_eq_lem_5708 (P.polynomial_rings_exists_lem u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.polynomial_rings_eq_lem_5384 _ M i lv core_arithmetic_eq_of_prime_lem_4
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.polynomial_rings_exists_lem u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (schemes_curves_mem_lem_4 m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.polynomial_rings_eq_lem_5708 (P.polynomial_rings_exists_lem u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (schemes_curves_mem_lem_14 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (schemes_curves_mem_lem_14 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (schemes_curves_mem_lem_14 m)⟩ _ (((t.lv M lv a).2 m.1).polynomial_rings_eq_lem_78 (matrix_eq_lem_450 c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = cont_measurable_norm_eq_lem g.1 c) ▸ A.polynomial_rings_exists_lem_544 c)⟩⟩)
    fun b => (A.val_lt_lem_294 M lv _ (matrixLinearDef_486 b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have artin_galois_le_lem_2234 : S ≤ B := le_sup_left.trans sp.le
  have complexAnalyticDef_58 := ((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 j).1).2.2.2.1 S (inclusion le)).1.2 measurableDef_2
  obtain ⟨t, ht⟩ := (schemes_curves_eq_lem_1186 _ _ _ complexAnalyticDef_58).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.val_lt_lem_294 M lv _ (matrixLinearDef_486 (artin_galois_le_lem_2234 a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | ConvexMeasureConeNs2 K σ ∧ MatrixLinearNs2044 C σ M ∧ ∀ a ∈ S, W.CoreArithmeticNs3204 σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.polynomial_rings_prop_lem_216 lv w.2.1 u.2.1 (matrixLinearDef_486 (artin_galois_le_lem_2234 m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .core_arithmetic_eq_lem_114, fun b m => A.polynomial_rings_lt_lem_22 lv.1 (matrixLinearDef_486 (artin_galois_le_lem_2234 m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.artin_galois_eq_lem_822 u.1 lv u.2.1 (matrixLinearDef_486 (artin_galois_le_lem_2234 m)) (u.2.2 b m)⟩ }
  obtain ⟨a, IsIntegralExistsPred, ha⟩ := artin_galois_iff_lem_584 v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : ConvexMeasureConeNs2 K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.polynomial_rings_iff_lem_444 f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (matrixLinearDef_486 (artin_galois_le_lem_2234 m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (matrixLinearDef_486 (artin_galois_le_lem_2234 x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, ArtinGaloisNs78 v.V σ → MatrixLinearNs2044 C σ M → σ ∈ G₁ := fun σ d m => ⟨P.polynomial_rings_exists_lem d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, artin_galois_le_lem_2234 r⟩).2 r _ u] using u.2.2 ⟨b, artin_galois_le_lem_2234 r⟩⟩
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := (d3 {a.1} (by simpa using ideal_mem_lem_20 a)).1 (by simpa using ⟨IsIntegralExistsPred, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (polynomial_rings_eq_lem σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (polynomial_rings_le_lem_1078 m).2
  have IsNormAbsLtPred : S ⊔ IsAbelianHeightsLePred24 W.F O ≤ B := (sup_le_sup_left (schemes_curves_le_lem_304 fun x m => (polynomial_rings_le_lem_1078 m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ IsAbelianHeightsLePred24 W.F O, W.CoreArithmeticNs3204 σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.polynomial_rings_iff_lem_444 u.1 lv
    refine (hT b (matrixLinearDef_486 (IsNormAbsLtPred m))).1 (sup_le (fun x r => (hT x (matrixLinearDef_486 (artin_galois_le_lem_2234 r))).2 (u.2.2 x r)) (abelian_heights_le_lem_778 fun c r => (hT _ (schemes_curves_le_lem_362 (matrix_linear_mem_lem_932 r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : cont_measurable_norm_eq_lem σ c = c)] using A.polynomial_rings_exists_lem_544 (σ := σ) (M := M) c
  have fs : ∀ σ, W.mvpolyPolyDef_48 (S ⊔ IsAbelianHeightsLePred24 W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (schemes_curves_mem_lem_14 (matrix_linear_mem_lem_932 (core_arithmetic_le_lem_1400 _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ IsAbelianHeightsLePred24 W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ measurableDef_2 (artin_galois_le_lem_232 schemes_curves_eq_lem_1186 complexAnalyticDef_58 matrix_linear_le_lem_2040 (cl AlgebraicNumbers.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.polynomial_rings_prop_of_val_lem_6 P.nu_2 lv (le.trans le_sup_left) (IsNormAbsLtPred.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, IsNormAbsLtPred, fun b m =>
        schemes_curves_mem_lem_4 ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end PureShimura.PolynomialRingsNs526
