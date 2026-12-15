import Proofs.MatrixLinear.ProjectiveVarietiesDefsConvexMeasure624
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties.ComplexAnalyticNs96
variable {k A J J' : Type} [Field k] [CommRing A] {σ : WittSubspaceNs8} {p q N : ℕ}

theorem ideal_iff_lem_104 (G : J → CombinatoricsGraphNs8 N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : ArtinGaloisNs2186 (gen G) φ x ↔ x ∈ cone_2 (complexAnalyticDef_134 φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem deriv_sum_iff_lem {G : J → CombinatoricsGraphNs8 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : ArtinGaloisNs2186 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent_2 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem polynomial_rings_mem_lem_412 {G : J → CombinatoricsGraphNs8 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : ArtinGaloisNs2186 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent_2 (gen (complexAnalyticDef_134 φ G)) (RingHom.id ℂ) x ↔ w ∈ tangent_2 (gen G) φ x := by
  have h1 := (ideal_iff_lem_104 G φ x).1 h
  rw [deriv_sum_iff_lem h, deriv_sum_iff_lem ((ideal_iff_lem_104 (complexAnalyticDef_134 φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [complexAnalyticDef_134, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [complexAnalyticDef_134, pderiv_map, eval₂_map, RingHom.id_comp]

theorem polynomial_rings_eq_lem_2794 (P : ConvexMeasureNs1584 σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.complexAnalyticDef_134 φ).IsConvexMeasureExistsPred2 (RingHom.id ℂ) β x i = P.IsConvexMeasureExistsPred2 φ β x i := by
  ext j
  simp only [ConvexMeasureNs1584.IsConvexMeasureExistsPred2, ConvexMeasureNs1584.complexAnalyticDef_134, eval₂_map, RingHom.id_comp]

theorem polynomial_rings_eq_lem_156 (P : ConvexMeasureNs1584 σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.complexAnalyticDef_134 φ).sum_eq_lem_32 (RingHom.id ℂ) β x w = P.sum_eq_lem_32 φ β x w := by
  simp only [ConvexMeasureNs1584.sum_eq_lem_32, ConvexMeasureNs1584.complexAnalyticDef_134, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : ConvexMeasureNs86 σ.N' J'} {ϑ : ConvexMeasureStruct4 σ J'}
  {ν : (J' → MatrixLinearNs2040 σ.N') → ConvexMeasureNs1584 σ ℂ → ℝ} {G : J → CombinatoricsGraphNs8 σ.N A} {G' : J' → CombinatoricsGraphNs8 σ.N' A} {P : ConvexMeasureNs1584 σ A}

def artin_galois_le_lem_818 (ϑ : ConvexMeasureStruct4 σ J') (δ : Fin p → Derivation k A A) (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P : ConvexMeasureNs1584 σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) ComplexAnalyticStruct16 := (ϑ (complexAnalyticDef_134 (φ : A →+* ℂ) G') (P.complexAnalyticDef_134 (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => complexAnalyticDef_134 (φ : A →+* ℂ) fun j => coeff_abs_eq_lem_2 (δ a) (G' j)

omit [Fintype J'] in
theorem complex_analytic_eq_lem_40 (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    artin_galois_le_lem_818 ϑ δ G' P φ j v = polynomial_rings_eq_lem_5570 ϑ δ G' P φ v := rfl

theorem deriv_sum_eq_of_analytic_lem (co : IsMonoNeZeroPred) (S : MatrixLinearStruct154 k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (matrix_linear_eq_lem_6810 : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    AbelianHeightsNs8 U (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G) (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G') (fun w => P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        mvpoly_poly_tot_deg_ne_zero_lem ϑ (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G') (fun w => P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) w v = polynomial_rings_eq_lem_5570 ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o matrix_linear_eq_lem_6810).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (complexAnalyticDef_134 (Φ w : A →+* ℂ) G') (P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o matrix_linear_eq_lem_6810).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem matrix_linear_ne_zero_of_matrix_lem_2 (co : IsMonoNeZeroPred) (S : MatrixLinearStruct154 k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    polynomial_rings_eq_lem_5570 ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := deriv_sum_eq_of_analytic_lem (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((polynomial_rings_eq_lem_156 P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((ideal_iff_lem_104 G' _ x).1 h1) β w fun a => (polynomial_rings_mem_lem_412 h1 _).2 (h2 a)))

end ProjectiveVarieties.ComplexAnalyticNs96
