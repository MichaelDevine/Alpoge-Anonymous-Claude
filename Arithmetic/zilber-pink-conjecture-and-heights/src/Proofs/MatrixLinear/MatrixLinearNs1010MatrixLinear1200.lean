import Proofs.MatrixLinear.CSubmoduleEq260
import Proofs.MatrixLinear.LMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs1010
open PureShimura CoreArithmeticNs3622 Filter Topology Matrix MixedShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_linear_prop_lem_1200 {D E : PolynomialRingsNs280} {f : Fin D.n → Fin E.n} (h : MixedShimura.L.MatrixLinearNs1568 E D f) {u : IsPolynomialRingsEqPred490 E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.ConvexMeasureNs1540 (E.submoduleDef_14 u) u)
    (cm : E.CombinatoricsGraphNs366 u) : D.CombinatoricsGraphNs366 (u ∘ f) := by
  have matrixLinearDef_184 : ∀ a ∈ (E.submoduleDef_14 u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.submoduleDef_14 u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.submoduleDef_14 (u ∘ f) ≤ (E.submoduleDef_14 u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [matrixLinearDef_184 a p b q]; exact zero_mem _,
    matrix_linear_iff_lem_1224.1 (PureShimura.L.matrix_linear_iff_lem_238.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact matrixLinearDef_184 a (le p) b (le q)))⟩
theorem cont_exists_lem_6 (B : CoreArithmeticNs3622 g) : ∃ ψ : IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℝ → ArtinGaloisNs1088 g, ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℝ → MatrixLinearNs2372.AbelianHeightsNs14 g ℝ, Continuous C ∧ ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, C (B.π τ) = MatrixLinearNs2372.artinGaloisDef_132 τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • MatrixLinearNs2372.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.sum_prod_eq_lem_184.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, MatrixLinearNs2372.artinGaloisDef_132, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have matrix_linear_eq_lem_12938 : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, MatrixLinearNs2372.artinGaloisDef_132, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul matrix_linear_eq_lem_12938)).add ((k.continuousAt.comp matrix_linear_eq_lem_12938).const_smul Complex.I)
  exact this
section
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.C
theorem matrix_linear_exists_lem_1134 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    ∃ V S, T = IsConvexMeasureExistsPred2 (tau_2 T) V S ∧ ∀ τ, MatrixLinearNs2372.ConvexMeasureNs1540 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) τ → OptimalSubvarieties.ConvexMeasureNs1540 (OptimalSubvarieties.submoduleDef_14 T) (IsConvexMeasureExistsPred2 τ V S) := by
  obtain ⟨v₀, s₀, IsMatrixSumEqPred2, hw⟩ := (l.val_fld_4914 g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.val_fld_5166 g r T h).2.2.2 _ (matrix_linear_mem_lem_1944 l v₀ IsMatrixSumEqPred2)
  have pβ := matrix_linear_mem_lem_1944 l (-v₀) IsMatrixSumEqPred2.neg
  have e := mul _ pβ
  rw [(((l.val_fld_346 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show combinatorics_graph_eq_lem_20 (1 * 1) _ _ = combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r ℚ) 0 by simp [OptimalSubvarieties.matrixLinearDef_962],
    ((l.val_fld_346 g r).1 ℚ).2.1, ((G.f.val_fld_4024 _).2.2.1 T).1] at e
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.val_fld_3830 g r).2.2 T₁ m₁).1
  obtain ⟨det_eq_lem_342, -, eq, -⟩ := (l.val_fld_4914 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.val_fld_4914 g r T₁ m₁).2.1 _ _ _ det_eq_lem_342).1.1 (eq hw ▸ am)
  have up := (matrix_linear_eq_lem_4008 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, witt_subspace_eq_lem_2858, -⟩ := (l.val_fld_1226 g r).1 T₁ m₁
  rw [← e1, matrix_linear_eq_lem_11750 G l _ IsMatrixSumEqPred2.neg (τ := tau_2 T₁) m₁.2 _ witt_subspace_eq_lem_2858] at e
  have measurableDef_2 : tau_2 T = tau_2 T₁ := (congrArg tau_2 e).trans (matrix_linear_mem_lem_1160 _ _ _)
  rw [measurableDef_2]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, matrix_linear_eq_lem_9940, -⟩ := (l.val_fld_1226 g r).2.1 τ hτ.1 (polynomial_rings_eq_lem_2610 T₁) _ witt_subspace_eq_lem_2858
  rw [← matrix_linear_eq_lem_11750 G l _ IsMatrixSumEqPred2.neg hτ.1 _ witt_subspace_eq_lem_2858]
  refine up _ (eq hw ▸ ((l.val_fld_4914 g r _ m₂).2.1 _ _ _ det_eq_lem_342).1.2 ?_)
  rw [matrix_linear_mem_lem_1160, e2, matrix_linear_eq_lem_9940, (l.val_fld_4914 g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem matrix_linear_eq_lem_4922 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) : IsAbsMemPred50 := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := cont_exists_lem_6 B
  obtain ⟨V, S, e, li⟩ := matrix_linear_exists_lem_1134 a.G a.l h.1.1
  have am : ∀ D : PolynomialRingsNs280, ∀ u ∈ D.X, D.ConvexMeasureNs1540 (D.submoduleDef_14 u) u := fun D u m => (y.core_arithmetic_le_lem_6338 D ⊥ u (submodule_eq_zero_lem_40 m)).2.2.2.2.1
  have t0 : OptimalSubvarieties.tau_2 x.1 ∈ MatrixLinearNs2372.absDef_314 g := h.1.1.2
  let f : IsPolynomialRingsEqPred490 B.E.n ℝ → B.P r := fun u => (OptimalSubvarieties.IsConvexMeasureExistsPred2 (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.IsMatrixLinearLePred x) := Prod.ext (by simp only [f]; rwa [coreArithmeticDef_2308, (hψ _ t0).1]) (tensorLiouvilleDef_94 _ _).symm
  have cf : ContinuousAt f (B.IsMatrixLinearLePred x) := ((a.l.val_fld_1226 g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : IsPolynomialRingsEqPred490 B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : IsPolynomialRingsEqPred490 B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt coreArithmeticDef_2308).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.abs_subset_lem B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322, rfl⟩ := abs_exists_lem_418 B.e u
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (B.card_prod_le_lem_40.2.1 _ _).1 hu.1
  have c1 := matrix_linear_prop_lem_1200 (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40) (by rwa [tensorLiouvilleDef_136]) (am _ _ hu.1) cm
  have c2 := matrix_linear_prop_lem_1200 (matrix_linear_eq_lem_1284 B.card_prod_le_lem_40) (by rwa [tensorLiouvilleDef_94]) (am _ _ hu.1) cm
  rw [tensorLiouvilleDef_136] at c1
  rw [tensorLiouvilleDef_94] at c2
  have a0 := ((a.G.f.val_fld_4196 g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.sum_prod_eq_lem_184).2 _ t0
  have w := matrix_linear_iff_lem_1224.1 (PureShimura.L.matrix_linear_iff_lem_238.2 ((matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).submoduleDef_14 (y := B.IsMatrixLinearLePred x) (coreArithmeticDef_2308 (x := x) ▸ convex_measure_mem_lem_408 h.1.1)) hu.2)
  rw [Pi.sub_comp, coreArithmeticDef_2308, tensorLiouvilleDef_136, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have matrix_linear_eq_lem_6810 := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.matrix_linear_le_lem_1848 a.l) h.1.2.1
  have am' := ((a.l.val_fld_3830 g r).2.2 _ matrix_linear_eq_lem_6810.1).1
  have IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := matrix_linear_mem_lem_70 (B := B) a d ((matrix_linear_eq_lem_9732 a IsMatrixSumEqPred2 matrix_linear_eq_lem_6810.1).matrix_linear_prop_lem_2132 a.l)
  rw [matrix_linear_exists_lem_1048 a d IsMatrixSumEqPred2 matrix_linear_eq_lem_6810.1, OptimalSubvarieties.C.matrix_linear_mem_lem_1160] at nm
  have q := ((y.val_fld_3436 _ ⊥ _ (submodule_eq_zero_lem_40 m1)).2.1 _ nm.1 (submodule_exists_lem_20 bot_le)).2 ((((y.abs_subset_lem _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, tensorLiouvilleDef_136, tensorLiouvilleDef_94, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, core_arithmetic_eq_lem_20322) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.val_fld_4622 g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.artin_galois_iff_lem_678.2 ((am'.artin_galois_iff_lem_678.1 hT.1).up (matrix_linear_eq_lem_6810.matrix_linear_le_lem_1848 a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (OptimalSubvarieties.submodule_exists_lem_20 le_sup_left _ hT.1))).2
  rw [submodule_eq_zero_lem_6, Submodule.mem_bot, sub_eq_zero] at k
  show MatrixLinearNs806.card_abs_prod_le_lem B.e (B.π (OptimalSubvarieties.tau_2 T)) core_arithmetic_eq_lem_20322 ∈ _
  rw [k]
  exact submodule_exists_lem_20 (show B.E.submoduleDef_14 (B.IsMatrixLinearLePred x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end MixedShimura.MatrixLinearNs1010
