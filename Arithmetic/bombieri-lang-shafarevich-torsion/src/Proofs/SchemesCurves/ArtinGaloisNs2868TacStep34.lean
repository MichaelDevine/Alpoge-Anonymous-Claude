import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.ArtinGalois.ArtinGaloisNs2868ArtinGaloisNs818
import Proofs.ComplexAnalytic.ComplexAnalyticNs190MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs146MatrixLinearIff
import Proofs.CoreArithmetic.SchemesCurvesNs128CoreArithmeticExists
import Proofs.SchemesCurves.SchemesCurvesNs128MvpolyPolyCoeff
set_option autoImplicit false

namespace CanonicalHeights.P.ArtinGaloisNs2868
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix CategoryTheory AlgebraicGeometry CanonicalHeights.P.ComplexAnalyticNs190
variable {g h : ℕ}

theorem tac_step_34 {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (idealDef_134 : WittSubspaceNs580 (RingHom.id ℂ) Λ X) : ConvexMeasureGenNs Λ X := by
  intro I _ β ⟨d, n0, combinatorics_graph_eq_lem_5482⟩ p p0 p' h_ne_zero_hyp_1878 h
  obtain ⟨K, IsTensorLiouvilleLePred, hK⟩ := idealDef_134.matrix_linear_exists_lem_198
  have co : ComplexAnalyticNs (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => matrix_linear_eq_lem_6810 idealDef_134.diff, fun u _ _ => idealDef_134.ne u, ⟨K, IsTensorLiouvilleLePred, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (idealDef_134.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact idealDef_134.core_arithmetic_eq_lem_19028 u v c r
  obtain ⟨S, hS⟩ := ComplexAnalyticNs.complex_analytic_iff_of_mvpoly_poly_lem_16 (ι := fun _ : Bool => J ⊕ I) (f := fun b z => complex_analytic_eq_lem_4 (X z) (β z) b) co (fun b => matrix_linear_eq_lem_6810 (diff_submodule_abs_exists_lem idealDef_134.diff d b))
    (fun u _ => matrix_linear_ne_zero_lem_212 (idealDef_134.ne u) (n0 u)) ⟨K, IsTensorLiouvilleLePred, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := combinatorics_graph_eq_lem_5482 w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, mvpoly_poly_exists_lem_230.2 ⟨(idealDef_134.inj _ _).2 l, this⟩, fun _ => (idealDef_134.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (complex_analytic_eq_lem_4 p p') (matrix_linear_ne_zero_lem_212 p0 h_ne_zero_hyp_1878)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (complex_analytic_eq_lem_4 (X z) (β z)) (matrix_linear_ne_zero_lem_212 (idealDef_134.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, mvpoly_poly_exists_lem_230.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : MatrixLinearNs1282 Ω) (o' : MatrixLinearNs1282 W) {f : PolynomialRingsStruct384 (Fin g) → PolynomialRingsStruct384 (Fin h)} (l : IsMatrixMatrixExistsPred6 Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (f a)) ∧ ∀ b, convex_measure_exists_lem_240 W (L b) = N *ᵥ convex_measure_exists_lem_240 Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := CoreArithmeticNs146.mvpoly_poly_coeff_ne_zero_lem o
  obtain ⟨P', hP'⟩ := CoreArithmeticNs146.mvpoly_poly_coeff_ne_zero_lem o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ convex_measure_exists_lem_240 Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem schemes_curves_eq_lem_2542 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : CoreArithmeticNs92 K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) :
    val_lt_lem_128 A k (SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl P) = SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (γ • P) := by
  refine SchemesCurvesNs36.ArtinGaloisNs1088.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.artinGaloisDef_16 = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.artinGaloisDef_16
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem fourCycleEndpoints (core_arithmetic_eq_lem_3584 : IsMatrixDetExistsPred54) {K : Ground} [NumberField K] {A : Arithmetic2.AbelianHeights.AbelianVariety K} {m : ℕ} (c : AbelianHeightsNs2 A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ CoreArithmeticNs2664 (IsIntegralExistsPred A) e} (t : SchemesCurvesNs116 (IsIntegralExistsPred A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (convex_measure_exists_lem_240 Ω a) = κ • Θ (convex_measure_exists_lem_240 Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', ArtinGaloisNs818 σ (Θ (convex_measure_exists_lem_240 Ω a)) (Θ (convex_measure_exists_lem_240 Ω a')) ↔ val_lt_lem_128 (IsIntegralExistsPred A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : CoreArithmeticNs2664 (IsIntegralExistsPred A) e → Fin m → Prop := fun P j => ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ c.U j
  let val : CoreArithmeticNs2664 (IsIntegralExistsPred A) e → Fin m → Fin m → ℂ := fun P j i => SchemesCurvesNs36.ev P.artinGaloisDef_16 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => SchemesCurvesNs128.polynomial_rings_iff_lem_290 P.artinGaloisDef_16 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (SchemesCurvesNs36.ev P.artinGaloisDef_16 (c.U j)) (c.self j)).trans (SchemesCurvesNs128.matrix_linear_prop_of_mvpoly_poly_lem_276 P.artinGaloisDef_16 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => SchemesCurvesNs128.polynomial_rings_eq_of_mvpoly_poly_lem_288 P.artinGaloisDef_16 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, matrix_linear_eq_zero_of_norm_lem_2, -, t2, -, matrix_linear_lt_lem_352⟩ :=
    SchemesCurvesNs128.tor core_arithmetic_eq_lem_3584 u (SchemesCurvesNs36.schemes_curves_eq_lem_1756 K (IsIntegralExistsPred A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.artin_galois_prop_lem_1672 (c.U j) (c.s j i)
  have matrix_linear_eq_lem_12402 : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ convex_measure_exists_lem_240 Ω a)) = κ • val (j a) i := fun a i => by
    have := matrix_linear_lt_lem_352 (N⁻¹ *ᵥ (N₀ *ᵥ convex_measure_exists_lem_240 Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), matrix_linear_eq_zero_of_norm_lem_2.diff.comp ((cont_eq_of_diff_matrix_lem _).comp (cont_eq_of_diff_matrix_lem _)), fun _ => t2 _,
    fun a a' o => (artin_galois_iff_lem_538 (σ := .refl ℂ) h0 h1 h2 h4 matrix_linear_eq_lem_12402 (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => artin_galois_iff_lem_538 h0 h1 h2 h4 matrix_linear_eq_lem_12402 (S := val_lt_lem_128 (IsIntegralExistsPred A) k) fun P i p => (SchemesCurvesNs128.mvpoly_poly_coeff_mem_lem (IsIntegralExistsPred A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := SchemesCurvesNs128.artin_galois_eq_of_matrix_lem d₀ w
  obtain ⟨P, hP⟩ := CoreArithmeticNs146.mvpoly_poly_coeff_ne_zero_lem t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end CanonicalHeights.P.ArtinGaloisNs2868
