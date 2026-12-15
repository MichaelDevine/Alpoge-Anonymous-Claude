import Proofs.MatrixLinear.MatrixLinearNs1136MatrixEq346
import Proofs.CoreArithmetic.CoreArithmeticNs1442CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs1136
open Matrix Complex CoreArithmeticNs192 CoreArithmeticNs192.ConvexMeasureNs1588 MatrixLinearNs642.B
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem mvpoly_poly_abs_eq_zero_lem_8 (l1 : coefficientNorm) : IsMatrixLinearEqPred1968 := by
  intro diff_det_deriv_eq_lem main bas pt combinatorics_graph_eq_lem_462 matrixLinearDef_1116 nu matrix_linear_eq_lem_1176 core_arithmetic_eq_lem_20596 artin_galois_prop_lem_526 n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨h_step_hyp_58734, artin_galois_eq_lem_252, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, mvpoly_poly_eq_lem_1986, t1, d1, polynomial_rings_eq_lem_4406⟩ := matrixLinearDef_1116 g n m L J₀ c h
  replace polynomial_rings_eq_lem_4406 : ∀ τ x, c.ArtinGaloisNs2824 τ x → IsFrame L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B c.τ₀) ∧ ∀ F, IsFrame L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (matrixLinearDef_510 L J₀)) (Fin (matrixLinearDef_510 L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := polynomial_rings_eq_lem_4406
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := artin_galois_prop_lem_526 g n m L J₀ c h
  choose! φ hφ using combinatorics_graph_eq_lem_462 g n m L J₀ c h
  have artinGaloisDef_260 := fun γ : Γ => ar.1 γ.1 γ.2
  have cont_eq_zero_lem : ∀ {τ τ' x}, c.ArtinGaloisNs2824 τ x → c.ArtinGaloisNs2824 τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have h_step_hyp_23422 : ∀ {τ x x'}, c.ArtinGaloisNs2824 τ x → c.ArtinGaloisNs2824 τ x' → x = x' := fun a b => inj_eq_lem_454 c (a.2.symm.trans b.2)
  have mvpoly_poly_det_exists_lem_2 : ∀ {τ x} {u : Matrix (Fin (matrixLinearDef_510 L J₀)) (Fin (matrixLinearDef_510 L J₀)) ℂ}, c.ArtinGaloisNs2824 τ x → ∀ F : MatrixLinearNs718 L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (polynomial_rings_eq_lem_4406 τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ det_norm_eq_of_matrix_lem_4 (polynomial_rings_eq_lem_4406 τ x o).1 hu)
      exact ⟨a, by rw [v3, witt_subspace_prop_lem_2 (polynomial_rings_eq_lem_4406 τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, artin_galois_prop_lem_1672⟩ : ∃ (a : Γ → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) (j : Γ → ArtinGaloisNs1088 g → ℂ), c.ConvexMeasureNs1594 a ∧
      (∀ γ, ∀ τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2, ∃ u : Matrix (Fin (matrixLinearDef_510 L J₀)) (Fin (matrixLinearDef_510 L J₀)) ℂ, u.det ≠ 0 ∧
        artinGaloisDef_1108 ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, ComplexAnalyticNs154 (IsAbsExistsPred6 c.complexAnalyticDef_2) (j γ) ∧ ∀ p q, ComplexAnalyticNs154 (IsAbsExistsPred6 c.complexAnalyticDef_2) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.ArtinGaloisNs2824 τ x → _ := fun γ τ x o => (polynomial_rings_eq_lem_4406 _ _ (hφ _ (matrix_linear_prop_lem_1724 (artinGaloisDef_260 γ) (polynomial_rings_eq_lem_4406 τ x o).1).1)).2.2 _
      (matrix_linear_prop_lem_1724 (artinGaloisDef_260 γ) (polynomial_rings_eq_lem_4406 τ x o).1)
    refine ⟨fun γ τ => of (T (artinGaloisDef_1108 ℂ γ.1 * of (B τ) :)), fun γ τ => d (artinGaloisDef_1108 ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (matrix_linear_prop_lem_1724 (artinGaloisDef_260 γ) (polynomial_rings_eq_lem_4406 τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := k γ τ x o
      exact ⟨u, u1, core_arithmetic_eq_lem_20322.trans (congrArg (fun s => of (B s) * u) e.symm), wittMvpolyPolyDef_84⟩
    have core_arithmetic_le_lem_4728 : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((artinGaloisDef_1108 ℂ γ.1 * of (B (of τ)) :) : MatrixLinearNs718 L J₀))
        {τ | of τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (mvpoly_poly_eq_lem_1986 r q) (artinGaloisDef_1108 ℂ γ.1 p r)
    have core_arithmetic_le_lem_2850 : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((artinGaloisDef_1108 ℂ γ.1 * of (B (of τ)) :) : MatrixLinearNs718 L J₀))
        {τ | of τ ∈ IsAbsExistsPred6 c.complexAnalyticDef_2} {F | ∃ x, IsFrame L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, matrix_linear_prop_lem_1724 (artinGaloisDef_260 γ) (polynomial_rings_eq_lem_4406 _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850) p) q⟩
  have h_step_hyp_24326 : ∀ (γ : Γ), ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, PureShimura.arithmeticAction γ.1 x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ∧ φ (PureShimura.arithmeticAction γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(artinGaloisDef_260 γ).2.subset ⟨x, hx, rfl⟩, cont_eq_zero_lem (hφ _ ((artinGaloisDef_260 γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : ArtinGaloisNs2300 c.complexAnalyticDef_2 a j fun τ => ‖((of (B τ))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B τ)).det‖ := by
    refine ⟨h_step_hyp_58734.2.1, ⟨_, artin_galois_eq_lem_252.1⟩, fun τ hτ => ?_, artin_galois_prop_lem_1672, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(polynomial_rings_eq_lem_4406 τ x o).1, (polynomial_rings_eq_lem_4406 τ x o).2.1⟩, (matrix_linear_eq_lem_1176 g n m L J₀ c h Γ a ar.1 ha).2,
      (matrix_linear_eq_lem_1176 g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨cont_eq_zero_lem (ha 1 τ x o) ((show PureShimura.arithmeticAction 1 x = x from (congrArg (· *ᵥ x) matrix_eq_lem_1670).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := cont_eq_zero_lem (ha _ τ x o) ((show PureShimura.arithmeticAction (δ.1 * γ.1) x = PureShimura.arithmeticAction δ.1 (PureShimura.arithmeticAction γ.1 x) from
        (congrArg (· *ᵥ x) (matrix_eq_lem_940 δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, complexAnalyticDef_38, complexAnalyticDef_128⟩ := hj (δ * γ) τ hτ
      rw [show artinGaloisDef_1108 ℂ (δ * γ).1 = _ from matrix_eq_lem_940 δ.1 γ.1, Matrix.mul_assoc, core_arithmetic_eq_lem_20322, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at complexAnalyticDef_38
      exact ⟨e, by rw [complexAnalyticDef_128, wittMvpolyPolyDef_84, v3, ← witt_subspace_prop_lem_2 (polynomial_rings_eq_lem_4406 _ _ (ha _ τ x o)).1.2.2 complexAnalyticDef_38, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := witt_subspace_eq_lem_2272 γ.1 (artinGaloisDef_260 γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hj γ τ hτ
      rw [wittMvpolyPolyDef_84, ← matrixMatrixDef_4, ← core_arithmetic_eq_lem_20322, matrix_linear_eq_of_matrix_lem_1312 (artinGaloisDef_260 γ)]
  have card_iff_lem_18 : ∀ {k f}, PureShimura.IsForm L J₀ Γ k f → ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, f (B (φ x)) = 0 ↔ ∀ F, IsFrame L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (polynomial_rings_eq_lem_4406 _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (polynomial_rings_eq_lem_4406 _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (polynomial_rings_eq_lem_4406 _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, PureShimura.IsForm L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : PureShimura.Closed2 L J₀ Γ = Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (card_iff_lem_18 y x hx).symm).trans (Set.forall_mem_image (f := fun (f : MatrixLinearNs718 L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, PureShimura.IsForm L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (card_iff_lem_18 y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (card_iff_lem_18 y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.complexAnalyticDef_2 → (∀ τ x, c.ArtinGaloisNs2824 τ x → (τ ∈ IsAbsExistsPred6 𝔨 ↔ x ∈ PureShimura.IsAbsExistsPred6 L J₀ U)) →
      ((IsAbsExistsPred6 𝔨).Nonempty ↔ (PureShimura.IsAbsExistsPred6 L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ PureShimura.IsAbsExistsPred6 L J₀ U, x = PureShimura.arithmeticAction γ y} =
        matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ∩ φ ⁻¹' IsAbsExistsPred10 a ⊤ (IsAbsExistsPred6 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ IsAbsExistsPred6 𝔨, ∃ y ∈ PureShimura.IsAbsExistsPred6 L J₀ U, c.ArtinGaloisNs2824 τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(h_step_hyp_24326 ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (h_step_hyp_24326 ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, core_arithmetic_le_lem_1694, h_step_hyp_23422 (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := CoreArithmeticNs192.CoreArithmeticNs1442.core_arithmetic_eq_lem_6820 _ _ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (IsAbsExistsPred6 c.complexAnalyticDef_2) φ 𝓕
    (IsNormAbsExistsPred14 c.complexAnalyticDef_2 a j (fun τ => ‖((of (B τ))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B τ)).det‖) ⊤) (PureShimura.WittSubspaceNs904 L J₀ Γ) (WittSubspaceNs904 c.complexAnalyticDef_2 a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = PureShimura.arithmeticAction γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, cont_eq_zero_lem (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => mvpoly_poly_eq_lem_1986 p q) fun τ u => (pt _ u).imp fun x o => (polynomial_rings_eq_lem_4406 _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (polynomial_rings_eq_lem_4406 τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (polynomial_rings_eq_lem_4406 _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (polynomial_rings_eq_lem_4406 τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, linear_recurrence_eq_lem_228⟩
      have fr : ∀ x F, IsFrame L J₀ x F → _ := fun x F u => (polynomial_rings_eq_lem_4406 _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((diff_det_deriv_eq_lem g _ _ h_step_hyp_58734).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ IsAbsExistsPred6 c.complexAnalyticDef_2 from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := fr x F u
        obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := mvpoly_poly_det_exists_lem_2 (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero abelianHeightsDef_260 v1)
          ((congrArg (· * v) complexAnalyticDef_38).trans (Matrix.mul_assoc _ _ _))
        rw [core_arithmetic_le_lem_1694, y2, e, complexAnalyticDef_128, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := mvpoly_poly_det_exists_lem_2 (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (artinGaloisDef_1108 ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 abelianHeightsDef_260)
          ((congrArg (artinGaloisDef_1108 ℂ γ * ·) complexAnalyticDef_38).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [core_arithmetic_le_lem_1694, y2, e, complexAnalyticDef_128, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (linear_recurrence_eq_lem_228 _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 abelianHeightsDef_260
        rw [e, complexAnalyticDef_128, complexAnalyticDef_38, matrixMatrixDef_4, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := mvpoly_poly_det_exists_lem_2 (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [core_arithmetic_le_lem_1694, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩, e'⟩ => (s2 𝔨 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U linear_recurrence_eq_lem_486 u.2).1.1 linear_recurrence_eq_lem_500, (e'.trans (by rw [e])).trans (sp 𝔨 U linear_recurrence_eq_lem_486 u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(h_step_hyp_24326 ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (h_step_hyp_24326 ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, h_step_hyp_23422 (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (core_arithmetic_eq_lem_20596 g n m L J₀ c h Γ a ar ha) _ artin_galois_eq_lem_252.1)
  rw [← hd] at z
  unfold PureShimura.WellDefined PureShimura.AtypFinite PureShimura.Atypical PureShimura.Optimal PureShimura.defect PureShimura.dim PureShimura.chains_2 PureShimura.Subvariety
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show IsAbsExistsPred14 (fun p q => ∃ γ ∈ Γ, q = PureShimura.arithmeticAction γ p) {x} = {q | ∃ γ ∈ Γ, q = PureShimura.arithmeticAction γ x} from
    Set.ext fun _ => exists_eq_left] at this

end MatrixLinearNs642.MatrixLinearNs1136
