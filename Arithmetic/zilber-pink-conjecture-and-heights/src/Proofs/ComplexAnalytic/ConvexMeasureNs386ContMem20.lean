import Proofs.ConvexMeasure.ConvexMeasureNs386MvpolyPolyStruct30

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex PureShimura Filter Topology CoreArithmeticNs3622 MixedShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 artinGaloisDef_132)
open MatrixLinearNs2372.MatrixLinearNs1428 (sym mvpolyPolySuppDef_10 matrixLinearDef_920 matrix_eq_lem_2478 core_arithmetic_eq_lem_766 MatrixLinearNs4 ackermannBound)
open OptimalSubvarieties (co matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 submoduleDef_176 matrixLinearDef_1370 absDef_574)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef prod_ne_zero_lem_12)
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : ComplexAnalyticNs6.CoreArithmeticNs1034} {Φ : ComplexAnalyticNs6.complexAnalyticDef_90 G → B.P r}

theorem cont_mem_lem_20 (a : CoreArithmeticStruct268) {A : Set ℂ} {T : ℂ → ArtinGaloisNs1088 (g + r)} (m : ∀ u ∈ MatrixLinearNs4, T u ∈ absDef_574 g r) (h : ComplexAnalyticNs166 (ex A) T)
    (j : ComplexAnalyticNs166 (ex A) fun u => matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T u)))) : ComplexAnalyticNs166 (ex A) fun u => OptimalSubvarieties.matrixLinearDef_1292 (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), matrixMatrixDef_14 (P * Q) = matrixMatrixDef_14 P * matrixMatrixDef_14 Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have mvpoly_poly_ideal_mem_lem_34 : ∀ {a b : Type} (P Q : Matrix a b ℝ), matrixMatrixDef_14 (P - Q) = matrixMatrixDef_14 P - matrixMatrixDef_14 Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : ComplexAnalyticNs166 (ex A) fun u => submoduleDef_176 (T u) := .matrixDef fun i j => h.artinGaloisDef_934 _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → ComplexAnalyticNs166 (ex A) fun u => matrixMatrixDef_14 (fromRows ((submoduleDef_176 (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .matrixDef (Sum.rec (fun i j => combinatorics_graph_le_lem_722 (z.artinGaloisDef_934 i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : ComplexAnalyticNs166 (ex A) fun u => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T u)) := ((z' re abs_re_le_norm).core_arithmetic_prop_lem_12 (j.mul (z' im abs_im_le_norm))).IsSumPrimeExistsPred2 fun u _ => by
    rw [← mu, ← mvpoly_poly_ideal_mem_lem_34, artinGaloisDef_132, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [polynomial_rings_eq_lem_2610, Matrix.mul_assoc]
  have v2 : ComplexAnalyticNs166 (ex A) fun u => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 (T u)).toRows₂ := .matrixDef fun i j => v.artinGaloisDef_934 (Sum.inr i) j
  have s : ComplexAnalyticNs166 (ex A) fun u => matrixLinearDef_1370 (T u) := (ComplexAnalyticNs166.matrixDef fun i j => h.artinGaloisDef_934 _ _).add (((v2.mvpoly_poly_eq_lem_4.mul z).add (z.mvpoly_poly_eq_lem_4.mul v2)).smul _)
  have w : ComplexAnalyticNs166 (ex A) fun u => matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T u)) * polynomial_rings_eq_lem_2610 (T u)) := (j.mul v).IsSumPrimeExistsPred2 fun u _ => mu _ _
  have b : ComplexAnalyticNs166 (ex A) fun u => matrixMatrixDef_14 (OptimalSubvarieties.matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (T u)) (artinGaloisDef_132 (tau_2 (T u)) * polynomial_rings_eq_lem_2610 (T u))) :=
    (((w.mvpoly_poly_eq_lem_4.mul (.const (matrixMatrixDef_14 (J (Fin g) ℝ)))).mul v).core_arithmetic_prop_lem_12 ((v.mvpoly_poly_eq_lem_4.mul (.const (matrixMatrixDef_14 (J (Fin g) ℝ)))).mul w)).IsSumPrimeExistsPred2 fun u _ => by
      rw [OptimalSubvarieties.matrixLinearDef_962, mvpoly_poly_ideal_mem_lem_34, mu _ (polynomial_rings_eq_lem_2610 _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).core_arithmetic_prop_lem_12 w
  refine ComplexAnalyticNs166.IsSumPrimeExistsPred2 (.matrixDef fun i k => ?_) fun u h => (a.l.val_fld_5166 g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨k, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective k
  simp only [OptimalSubvarieties.linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.artinGaloisDef_934 i k, c _, p.artinGaloisDef_934 i k, neg_mem ((p.mvpoly_poly_eq_lem_4.mul (.const _)).artinGaloisDef_934 i k), c _, ((s.smul _).core_arithmetic_prop_lem_12 (b.smul _)).artinGaloisDef_934 i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) (𝒰 : Finset (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ)) (U : ComplexAnalyticNs6.MatrixLinearNs1134 G (Option (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰
  x : U.x = fun v => cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (Φ v)
  matrix_linear_eq_lem_6810 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  complex_analytic_exists_of_deriv_inj_lem : U.Ω.Nonempty → ∃ P, ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ abelian_heights_le_lem_94 M {Φ v}
  core_arithmetic_eq_lem_23120 : ∀ β, ComplexAnalyticNs6.IsAnalyticExpNormExistsPred2 U β → (ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (OptimalSubvarieties.matrixLinearDef_1292 (Φ (β u)).1, mvpoly_poly_eq_lem_10 (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(matrixLinearDef_1370 (Φ (β u)).1 i j).im| : ℂ)) ∈ ex matrix_linear_le_lem_32) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex matrix_linear_le_lem_32 ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex matrix_linear_le_lem_32
theorem complex_analytic_prop_lem_50 {𝒯 h_step_hyp_59978} (y : CoreArithmeticStruct38) (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒯) (b : B.D.Base M θ h_step_hyp_59978) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ abelian_heights_le_lem_94 M {z}) :
    ConvexMeasureNs1122 (artin_galois_exists_lem_240 (co M) θ z) (artin_galois_exists_lem_240 (co M) θ z') ∧ ConvexMeasureNs1122 (artin_galois_exists_lem_240 (co M) θ z') (artin_galois_exists_lem_240 (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((coreArithmeticDef_2492.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [artin_galois_exists_lem_240, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem deriv_norm_eventually_lem (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (surjDef_24 : MvpolyPolyStruct30) (M0 : 0 < M) {c h_step_hyp_5426 h_step_hyp_7054 𝒯} (tac_step_4 : OptimalSubvarieties.CoreArithmeticNs3170 g M c h_step_hyp_5426) (b : B.D.Base M θ h_step_hyp_7054)
    (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒯) {p} (mvpolyPolyIdealDef_20 : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 ∧
      ∀ W G Φ π, MatrixLinearNs556 M W G Φ π → MatrixLinearNs2372.F.Subvariety (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M) θ)) (abelian_heights_le_lem_94 M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne p mvpolyPolyIdealDef_20)
  obtain ⟨h_step_hyp_2886, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨h_step_hyp_1914, tensorLiouvilleDef_56⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ h_step_hyp_2886 ×ˢ h_step_hyp_1914 ↔ artin_galois_exists_lem_240 (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, tensorLiouvilleDef_56, artin_galois_exists_lem_240, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨mvpolyPolyIdealDef_20, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h schemesCurvesDef_666 => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) (h_step_hyp_2886 ×ˢ h_step_hyp_1914) ↔ z.1 ∈ absProdDef (absDef_574 g r) (co M) h_step_hyp_2886 ∧ z.2 ∈ absProdDef B.D.X θ h_step_hyp_1914 := fun z => by
    simp only [absProdDef, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, artin_galois_exists_lem_240, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : OptimalSubvarieties.MatrixLinearNs1428.ContainsSpecialLinear h_step_hyp_5426 h_step_hyp_2886 := ⟨(coreArithmeticDef_2492.off _ mvpolyPolyIdealDef_20.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((coreArithmeticDef_2492.off _ mvpolyPolyIdealDef_20.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (surjDef_24.matrix_linear_le_lem_562 g r M c h_step_hyp_5426 tac_step_4).2 _ matrix_linear_mem_of_mvpoly_poly_lem_134 _ c1
  obtain ⟨C, hC⟩ := y.norm_exists_lem_134 B.D
  obtain ⟨a', ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ mvpolyPolyIdealDef_20.2
  obtain ⟨U₂, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := y.ub B.D C M a' ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ h_step_hyp_7054 M0 b T t1 h_step_hyp_1914
    (fun k j => (tensorLiouvilleDef_56 _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := mvpoly_poly_prod_ne_zero_lem_2 (.sectL _ c₀.2) (𝒰 := h_step_hyp_2886 ×ˢ h_step_hyp_1914) (𝒰' := h_step_hyp_2886) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := mvpoly_poly_prod_ne_zero_lem_2 (.sectR c₀.1 _) (𝒰 := h_step_hyp_2886 ×ˢ h_step_hyp_1914) (𝒰' := h_step_hyp_1914) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => matrix_eq_lem_2478 (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => mvpolyPolySuppDef_10 (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.matrix_linear_eq_lem_6810 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.matrix_linear_eq_lem_6810 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have matrix_linear_eq_lem_6810 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.IsMatrixLinearLePred76 g r
    obtain ⟨h_step_hyp_28594, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ absDef_574 g r)) (X v m).1)).comp
      (f := fun v => mvpolyPolySuppDef_10 (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.artin_galois_prop_lem_1672 i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => artin_galois_exists_lem_240 (co M) θ (Φ v) k) v := fun k v m => ((matrix_linear_eq_lem_6810 v m).1 k.1).mul ((matrix_linear_eq_lem_6810 v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ h_step_hyp_2886 ×ˢ h_step_hyp_1914, artin_galois_exists_lem_240 (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize h_step_hyp_2886 ×ˢ h_step_hyp_1914 = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have polynomial_rings_le_lem_1128 : AnalyticOnNhd ℂ (fun v => cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, mvpolyPolySuppDef_10 (Φ v).1 ∈ U₁.Ω ∧ U₁.x (mvpolyPolySuppDef_10 (Φ v).1) = fun o => MvPolynomial.eval (cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => prod_ne_zero_lem_12 c₀ 𝒰 (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, polynomial_rings_le_lem_1128, fun v m => ?g2, fun K k => ?coreArithmeticDef_2204⟩,
    rfl, rfl, rfl, matrix_linear_eq_lem_6810, fun ne => ?artin_galois_eq_lem_10278, ?artin_galois_eq_lem_1364, fun v m v' m' e => ?artin_galois_eq_lem_4184, fun β xl => ?matrix_linear_eq_lem_266⟩
  case g1 =>
    have i := (((ComplexAnalyticNs6.complex_analytic_mem_lem_50 G v).2 γ m.1).2.2.2 1).1
    have j := ((h.IsMatrixLinearLePred72 _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.matrix_linear_eq_lem_6810 v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (polynomial_rings_le_lem_1128 v m) k).differentiableAt
    obtain ⟨f, hf⟩ := OptimalSubvarieties.MatrixLinearNs1428.matrix_linear_eq_zero_lem_1490 (fun k => (fderiv ℂ (fun v => cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.matrix_linear_eq_lem_6810 v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => cardProdDef (artin_galois_exists_lem_240 (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (mvpoly_poly_tot_deg_le_lem_236 (polynomial_rings_le_lem_1128 v m) (a1 v m.1).1 (U₁.matrix_linear_eq_lem_6810 _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.core_arithmetic_eq_lem_19028 _ (f1 v m).1) e) (mvpoly_poly_tot_deg_le_lem_236 (polynomial_rings_le_lem_1128 v m) (a1 v m.1).2 (U₂.matrix_linear_eq_lem_6810 _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.core_arithmetic_eq_lem_19028 _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case coreArithmeticDef_2204 =>
    obtain ⟨K₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (linear_recurrence_eq_lem_486 i), e' ▸ (mvpolyPolyDef_950.le (l1 j)).2⟩
    obtain ⟨K', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h.matrix_linear_prop_lem_1924 _ (fun z m => (i m).1) ((linear_recurrence_eq_lem_500.image matrixLinearDef_920.continuous_of_finiteDimensional).prod
      (sqrtNormIntegralDef.image_of_continuousOn (C.matrix_linear_eq_lem_6810.1.continuousOn.mono fun v m => (mvpolyPolyDef_950.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, log_sum_prod_exists_lem, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := linear_recurrence_eq_lem_320 _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := core_arithmetic_le_lem_1308 _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (abelian_heights_eq_lem_2914 v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((surjDef_24.core_arithmetic_eq_lem_9840 _ _).2 γ (U₁.schemes_curves_eq_lem_3268 γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (ComplexAnalyticNs6.complex_analytic_eq_lem_334 δ (e2 v m.1).1)).trans (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case artin_galois_eq_lem_10278 =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := mvpolyPolyDef_182.polynomial_rings_prop_of_mvpoly_poly_lem_412 p mvpolyPolyIdealDef_20
    obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (OptimalSubvarieties.MatrixLinearNs1428.mvpoly_poly_card_mem_lem_12 _ _ (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 c₀ c0).2 (fun x e => mvpolyPolyDef_182.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ schemesCurvesDef_666
      ⟨_, artin_galois_mem_lem_1248 (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (core_arithmetic_ne_zero_lem_70 _ m.2).2 (artin_galois_mem_lem_1248 (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (core_arithmetic_ne_zero_lem_70 z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := prod_ne_zero_lem_12 c₀ 𝒰 (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case artin_galois_eq_lem_1364 =>
    convert OptimalSubvarieties.MatrixLinearNs1428.P.complex_analytic_eq_lem_702 _ _ _ G.op h.convex_eq_lem_2 a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case artin_galois_eq_lem_4184 =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := coreArithmeticDef_2492.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero convexMeasureDef_106 n1, funext fun k => by
      have := i (k, c₀.2); simp only [artin_galois_exists_lem_240, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero polynomial_rings_le_lem_1608 polynomial_rings_not_lem_24, funext fun k => by
      have := i (c₀.1, k); simp only [artin_galois_exists_lem_240, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case matrix_linear_eq_lem_266 =>
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, t, polynomial_rings_eq_lem_3516⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => mvpolyPolySuppDef_10 (Φ (β u)).1) MatrixLinearNs4 := fun u m => (a1 _ (polynomial_rings_eq_lem_4406 m).1).1.comp (mvpoly_poly_eq_lem_1986 u m)
    obtain ⟨t', -, polynomial_rings_exists_lem_690⟩ := norm_iff_lem_24.2 fun o => core_arithmetic_iff_lem_114 (norm_iff_lem_24.1 (norm_abs_le_of_exp_lem (A := MatrixLinearNs4) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (polynomial_rings_eq_lem_3516 u m))) (Q₁ o)
    have xl : OptimalSubvarieties.MatrixLinearNs1428.IsAnalyticExpNormExistsPred2 U₁ fun u => mvpolyPolySuppDef_10 (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (polynomial_rings_eq_lem_4406 m)).1, t', fun u m =>
      (f1 _ (polynomial_rings_eq_lem_4406 m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (polynomial_rings_exists_lem_690 u m m)⟩
    obtain ⟨t1, -, s1⟩ := surjDef_24.core_arithmetic_eq_lem_23120 g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, witt_subspace_eq_lem_2272, -⟩ := surjDef_24.val_fld_4138 g r M c h_step_hyp_5426 tac_step_4 _ matrix_linear_mem_of_mvpoly_poly_lem_134 _ c1 U₁ i₁ mu
    have matrix_linear_eq_lem_9940 := fun u (m : u ∈ MatrixLinearNs4) => matrix_eq_lem_2478 (A := tau_2 (Φ (β u)).1) (polynomial_rings_eq_lem_4406 m).2.1.1.2.1
    obtain ⟨t2, witt_subspace_eq_lem_3180⟩ := surjDef_24.val_fld_3720 g (fun u => mvpolyPolySuppDef_10 (tau_2 (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.matrix_linear_eq_lem_6810 _ (polynomial_rings_eq_lem_4406 m).1).1.comp (mvpoly_poly_eq_lem_1986 u m)) (Sum.inl (_, _))) fun u m => (matrix_linear_eq_lem_9940 u m).symm.subst (motive := (· ∈ MatrixLinearNs2372.absDef_314 g)) (polynomial_rings_eq_lem_4406 m).2.1.1.2
    obtain ⟨matrix_linear_le_lem_2088, k, witt_subspace_le_lem_560⟩ := y.matrix_linear_eq_lem_7046 B.D (fun u => (Φ (β u)).2) (fun u m => (polynomial_rings_eq_lem_4406 m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.matrix_linear_eq_lem_6810 _ (polynomial_rings_eq_lem_4406 m).1).1.comp (mvpoly_poly_eq_lem_1986 u m)) (Sum.inr i)
    have matrixLinearDef_800 : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * ackermannBound u ^ k : ℝ) : ℂ)) ∈ ex matrix_linear_le_lem_32 := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex matrix_linear_le_lem_32).smul_mem (pow_mem mvpoly_poly_le_lem_120 k) (t : ℂ)
    obtain ⟨-, matrix_linear_lt_lem_352, k', core_arithmetic_eq_lem_5898⟩ := b.artin_galois_prop_lem_1672 c₀.2
    refine ⟨(((cont_mem_lem_20 a (fun u m => (polynomial_rings_eq_lem_4406 m).2.1.1) (((ComplexAnalyticNs166.coreArithmeticDef_34 fun p => .convexMeasureDef_16 (norm_iff_lem_88.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).matrix_linear_prop_of_mvpoly_poly_lem_16 matrixLinearDef_920).IsSumPrimeExistsPred2
      fun u m => (e1 _ (polynomial_rings_eq_lem_4406 m).1).symm) (.matrixDef fun i j => polynomial_rings_iff_of_norm_lem (matrixLinearDef_800 t2 1) fun u _ m => (norm_real _).trans_le ?_)).matrix_linear_prop_of_mvpoly_poly_lem_16 (.inl ℂ _ _)).add
        ((ComplexAnalyticNs166.coreArithmeticDef_34 fun i => .convexMeasureDef_16 (polynomial_rings_iff_of_norm_lem (matrixLinearDef_800 matrix_linear_le_lem_2088 k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (witt_subspace_le_lem_560 u m)))).matrix_linear_prop_of_mvpoly_poly_lem_16
          (.inr ℂ _ _))).IsSumPrimeExistsPred2 fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => norm_abs_le_of_exp_lem (C := t1) fun u m m' => ?_,
      combinatorics_graph_le_lem_722 (norm_iff_lem_88.2 ((witt_subspace_eq_lem_2272 _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (polynomial_rings_eq_lem_4406 m).1, le_refl], polynomial_rings_mem_of_diff_on_diff_lem surjDef_24.linear_recurrence_eq_lem_320 (C := |matrix_linear_lt_lem_352| * (1 + |matrix_linear_le_lem_2088|) ^ k') (c := k * k')
        (fun u m => (((matrix_linear_eq_lem_6810 _ (polynomial_rings_eq_lem_4406 m).1).2 _).comp (mvpoly_poly_eq_lem_1986 u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (polynomial_rings_eq_lem_4406 m))) fun u m => (core_arithmetic_eq_lem_5898 _ (polynomial_rings_eq_lem_4406 m).2.1.2).trans ?_⟩
    · rw [pow_one, ← matrix_linear_eq_lem_9940 u m]; exact (witt_subspace_eq_lem_3180 u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (polynomial_rings_eq_lem_4406 m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ ackermannBound u ^ k := one_le_pow₀ (by
        rw [ackermannBound, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((witt_subspace_le_lem_560 u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end MixedShimura.ConvexMeasureNs386
