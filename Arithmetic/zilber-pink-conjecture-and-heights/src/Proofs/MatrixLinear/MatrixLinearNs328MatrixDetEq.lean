import Proofs.CoreArithmetic.LinearRecurrenceNs94NormLeMatrix
import Proofs.ComplexAnalytic.QMatrixEq2484
set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs.MatrixLinearNs328
open Matrix Complex Filter Topology PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs.LinearRecurrenceNs94
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} (ρ : ArtinGaloisNs2632 D 𝔱) {g : CoreArithmeticNs1920 D.n ℂ} {T : CombinatoricsGraphNs618}

theorem matrix_det_eq_lem_134 {ι : Type} [Fintype ι] {n : ℕ} (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 n ℂ)) {A : CoreArithmeticNs1920 n ℂ} {d : ι → ℂ}
    (h : ∀ i, A *ᵥ e i = d i • e i) : A.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [LinearMap.toMatrix_apply, toLin'_apply, norm_le_of_matrix_abs_lem_2 e h, e.repr_self_apply, diagonal_apply]
  simp [eq_comm]
theorem proj (i : Fin ρ.r × Fin 3) : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ ρ.e i = (if i.1 ∈ Finset.univ.map ρ.J ∧ i.2 = 2 then 1 else 0 : ℂ) • ρ.e i ∧
    (i.1 ∈ Finset.univ.map ρ.J → i.2 = 0 → D.pm D.y₀ *ᵥ ρ.e i = ρ.e i) := by
  have a : (I • D.artinGaloisDef_152 D.y₀) *ᵥ ρ.e i = (if i.1 ∈ Finset.univ.map ρ.J then 1 - (i.2.1 : ℂ) else 0) • ρ.e i := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_zero_lem_1314, ρ.matrix_linear_eq_lem_1488, sum_mem_lem_2116, sum_mulVec, ← Finset.sum_ite_eq' _ i.1 fun _ => 1 - (i.2.1 : ℂ),
      Finset.sum_map, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => ρ.wt _ i
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, show D.artinGaloisDef_152 D.y₀ ^ 2 = -(I • D.artinGaloisDef_152 D.y₀ * I • D.artinGaloisDef_152 D.y₀) by
    rw [smul_mul_smul_comm, I_mul_I, neg_one_smul, neg_neg, sq]]
  generalize I • D.artinGaloisDef_152 D.y₀ = A at a
  simp only [neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, a, mulVec_smul]
  obtain ⟨σ, b⟩ := i
  refine ⟨?_, fun h z => by rw [z]; simp only [h, ite_true, Fin.val_zero, Nat.cast_zero]; module⟩
  generalize ρ.e (σ, b) = v
  by_cases h : σ ∈ Finset.univ.map ρ.J
  · simp only [h, ite_true, true_and]
    fin_cases b <;> simp <;> module
  · simp only [h, ite_false, false_and]; module
theorem mvpoly_poly_eq_lem_28 {g' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs2814 D.L g) (u : g * g' = 1) {l : Fin ρ.r × Fin 3 → ℂ} (h : ∀ i, g *ᵥ ρ.e i = l i • ρ.e i) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun n => ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (by
  have k : ∀ i, ρ.e i ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun i => by
    by_cases e : i = (σ, 2)
    · have := congrArg (ρ.e i ⬝ᵥ · *ᵥ ρ.e (σ, 0)) (a.matrix_linear_mem_lem_2370 u)
      simp only [← mulVec_mulVec, dotProduct_mulVec _ gᵀ, vecMul_transpose, h, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, e] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 n) (by rw [e]; linear_combination this)
    have := matrix_eq_lem_1636 (L := D.L) (ρ.e (σ, 1)) (ρ.e i) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, mulVec_smul, smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    refine (smul_eq_zero.1 this).resolve_left ?_
    obtain ⟨τ, b⟩ := i
    by_cases s : σ = τ
    · subst s; fin_cases b <;> simp at e ⊢
    · simp [s]
  refine funext fun j => (single_one_dotProduct j _).symm.trans ?_
  rw [← ρ.e.sum_repr (Pi.single j 1), sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, k, smul_zero]))
theorem prod_eq_lem_478 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) {l : Fin ρ.r × Fin 3 → ℂ} (h : ∀ i, g *ᵥ ρ.e i = l i • ρ.e i) {y} (hy : y ∈ D.X) :
    D.detDef_26 g y = ∏ j, l (ρ.J j, 2) := by
  have p := fun i => (proj ρ i).1
  have o := CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn hy
  rw [PolynomialRingsNs280.detDef_26] at o ⊢
  generalize D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = P at *
  have c : P * g = g * P := matrix_eq_lem_776 ρ.e fun i => by simp only [← mulVec_mulVec, h, p, mulVec_smul, smul_comm (l i)]
  have q : P * P = P := matrix_eq_lem_776 ρ.e fun i => by rw [← mulVec_mulVec, p]; split_ifs with s <;> simp [p, s]
  rw [show P * g * D.e2 (D.co D.y₀ y) * P + (1 - P) = (g * P + (1 - P)) * (P * 1 * D.e2 (D.co D.y₀ y) * P + (1 - P)) by
    simp only [c, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, q, ← mul_assoc P P]; abel, det_mul, o, mul_one,
    matrix_det_eq_lem_134 ρ.e (d := fun i => if i.1 ∈ Finset.univ.map ρ.J ∧ i.2 = 2 then l i else 1) fun i => by
      rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, p]; split_ifs <;> simp [h],
    ← Finset.prod_map Finset.univ ρ.J fun σ => l (σ, 2), Fintype.prod_prod_type, ← Finset.prod_ite_mem_eq (Finset.univ.map ρ.J)]
  exact Finset.prod_congr rfl fun σ _ => by
    by_cases s : σ ∈ Finset.univ.map ρ.J <;> simp only [s] <;> simp
theorem diff_eq_of_cont_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : E → IsPolynomialRingsEqPred490 D.n ℝ} {Λ : E →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ}
    (h : ∀ᶠ u in 𝓝 0, ψ u ∈ D.X ∧ D.co D.y₀ (ψ u) = Λ u) {F} (f : D.ComplexAnalyticNs154 F) : DifferentiableAt ℂ (fun u => F (ψ u)) 0 :=
  let ⟨_, p, q⟩ := f
  ((p.comp Λ.differentiable.differentiableOn fun _ u => ⟨_, u.1, u.2⟩).congr fun _ u => (q _ u.1).trans (congrArg _ u.2)).differentiableAt h
theorem matrix_linear_eq_lem_8750 (o : ArtinGaloisNs300 T D) (t : ℂˣ) (f : T.R) : D.ComplexAnalyticNs154 fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
  choose φ p q using fun j => show D.ComplexAnalyticNs154 fun y => T.ev (o.sec y) (g j) by
    obtain ⟨A, b, c⟩ := T.val_lt_lem_294 (g j)
    obtain ⟨M, m, d⟩ := (o.op A).1 b
    exact ((o.polynomial_rings_iff_lem_218 M j _ m).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun x γ r s => c x (d x γ r s)⟩, fun _ _ => by simp⟩).1.1
  exact ⟨fun ξ => ∑ j ∈ Finset.range N, t.1 ^ j * φ j ξ, .fun_sum fun j _ => (p j).const_mul _, fun y m => (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (q j y m)))⟩

theorem sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem inj (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) : Set.InjOn (D.co D.y₀) D.X := fun y a y' a' e => by
  have c1 := ((ch D).1 _ sumDef_200).2
  have t := (c1 y a).2.1
  rw [e] at t
  exact (((artinGaloisDef_260 D).2.2 _ sumDef_200).2.2.2 _ y' ((artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ sumDef_200).2.1 _ (c1 y' a').1)) (c1 y' a').2.1).1 y t
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : E → IsPolynomialRingsEqPred490 D.n ℝ} {Λ : E →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ}
theorem artin_galois_eq_lem_7100 (ch : N.PolynomialRingsMapsNs) (h : ∀ u, D.pm D.y₀ *ᵥ Λ u = Λ u) : ∃ ψ : E → IsPolynomialRingsEqPred490 D.n ℝ, ∀ᶠ u in 𝓝 0, ψ u ∈ D.X ∧ D.co D.y₀ (ψ u) = Λ u :=
  have t : Tendsto Λ (𝓝 0) (𝓝[{ξ | D.pm D.y₀ *ᵥ ξ = ξ}] D.co D.y₀ D.y₀) := tendsto_nhdsWithin_iff.2
    ⟨Λ.continuous.tendsto' 0 _ (by rw [map_zero, ArtinGaloisNs2080.Q.complex_analytic_eq_zero_lem_66]), .of_forall h⟩
  ⟨fun u => Function.invFunOn (D.co D.y₀) D.X (Λ u), mem_of_superset (t ((((ch D).1 _ sumDef_200).2 _ sumDef_200).2.2.2 _ self_mem_nhdsWithin))
    fun _ h => Function.invFunOn_pos h⟩
theorem core_arithmetic_eq_lem_19028 {M : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯)
    (hψ : ∀ᶠ u in 𝓝 0, ψ u ∈ D.X ∧ D.co D.y₀ (ψ u) = Λ u) {Z : κ → E → ℂ} {d : κ → E →L[ℂ] ℂ} (hd : ∀ b, HasFDerivAt (Z b) (d b) 0)
    (v : ∀ u, ψ u ∈ D.X → ∃ s, ∀ b, Z b u = s * θ (ψ u) b) {b₀} (n0 : Z b₀ 0 ≠ 0) {c : E} {c₀ : ℂ} (h : ∀ b, d b c = c₀ * Z b 0) :
    Λ c = 0 := by_contra fun h_eq_hyp_4494 => by
  choose w prop_fld_2294 using fun b => diff_eq_of_cont_lem_2 hψ (B.artin_galois_prop_lem_1672 b).1
  obtain ⟨s, hs⟩ := v _ hψ.self_of_nhds.1
  have k : ∀ b, w b c = w b₀ c / θ (ψ 0) b₀ * θ (ψ 0) b := fun b => by
    have := DFunLike.congr_fun (((hd b).fun_mul (prop_fld_2294 b₀)).unique (((hd b₀).fun_mul (prop_fld_2294 b)).congr_of_eventuallyEq
      (hψ.mono fun u r => (v _ r.1).elim fun s h => by simp only [h]; ring))) c
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h, hs] at this n0
    rw [div_mul_eq_mul_div, eq_div_iff (right_ne_zero_of_mul n0)]
    exact mul_left_cancel₀ (left_ne_zero_of_mul n0) (by linear_combination -this)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (((show Continuous fun z : ℂ => z • c by fun_prop).tendsto' (0 : ℂ) _
    (zero_smul ℂ c)).eventually hψ)
  replace hε : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (z • (ε : ℂ) • c) ∈ D.X ∧ ∀ i, D.co D.y₀ (ψ (z • (ε : ℂ) • c)) i = z * (ε * Λ c i) :=
    fun z r => by
      rw [smul_smul]
      exact (hε (by simpa [abs_of_pos ε0, ε0] using r)).imp_right fun e i => by rw [e, map_smul, ← mul_assoc]; rfl
  obtain ⟨i, n1⟩ := Function.ne_iff.1 h_eq_hyp_4494
  replace n1 := mul_ne_zero (ofReal_ne_zero.2 ε0.ne') n1
  have polynomial_rings_eq_lem_4406 : (2⁻¹ : ℂ) ∈ Metric.ball 0 1 := by simpa using two_inv_lt_one
  have := B.core_arithmetic_eq_lem_19028 (fun z => ψ (z • (ε : ℂ) • c)) ⟨fun i => (differentiableOn_id.mul_const _).congr fun z r => (hε z r).2 i,
    fun z r => (hε z r).1, _, polynomial_rings_eq_lem_4406, fun z => mul_ne_zero (inv_ne_zero two_ne_zero) n1 (((hε _ polynomial_rings_eq_lem_4406).2 i).symm.trans
      ((congrArg (D.co D.y₀ · i) z).trans (((hε 0 (by simp)).2 i).trans (zero_mul _))))⟩ (ε * (w b₀ c / θ (ψ 0) b₀)) (fun b =>
    ((prop_fld_2294 b).comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).smul_const ((ε : ℂ) • c)) (zero_smul ℂ _).symm).deriv.trans (by
      rw [one_smul, map_smul, k b, zero_smul, mul_assoc]; rfl)) i
  rw [(((hasDerivAt_id' (0 : ℂ)).mul_const _).congr_of_eventuallyEq (Filter.eventually_of_mem
    (Metric.ball_mem_nhds 0 one_pos) fun z r => (hε z r).2 i)).deriv, one_mul] at this
  exact n1 this
end
theorem matrix_linear_le_lem_12 (o : ArtinGaloisNs300 T D) (y : D.y₀ ∈ matrixLinearDef_666 𝔱) {δ} (fx : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D ((o.mat δ).map Rat.cast) ∧
    MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem (o.mat δ)) ∧ mvpoly_poly_eq_lem_4 (o.mat δ) D.y₀ = D.y₀ ∧ ∀ i, ∃ l : ℂ, coeff_deg_sum_mem_lem (o.mat δ) *ᵥ ρ.e i = l • ρ.e i := by
  obtain ⟨_, -, a, -⟩ := (o.inj.2 _).1 ⟨δ, rfl⟩
  have r := ArtinGaloisNs2080.P.mvpoly_poly_tot_deg_exists_lem_18 ⟨(rank_of_isUnit _ ((Group.isUnit δ).map o.mat)).trans (Fintype.card_fin _), rfl, a⟩
  have s := (MatrixLinearNs806.Ab.matrix_det_eq_lem_186 r.1).2
  have e := ArtinGaloisNs2080.P.matrix_mem_lem_68 (o.mat δ)
  generalize o.mat δ = α at *
  have k : ∀ a ∈ 𝔱, α.map (Rat.cast : ℚ → ℝ) *ᵥ matrix_linear_prop_of_prime_lem_26 a = matrix_linear_prop_of_prime_lem_26 a := fun a m => funext fun i =>
    ((Rat.castHom ℝ).map_mulVec α a i).symm.trans (by rw [fx a m]; rfl)
  rw [e] at s
  exact ⟨r, s, (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) LinearMap.id)).2 (Set.forall_mem_image.2 k) y,
    core_arithmetic_eq_lem_7054 ρ.wt s fun σ => (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) LinearMap.id)).2 (Set.forall_mem_image.2
      fun a m => ((congrArg (· *ᵥ _) e.symm).trans (matrix_linear_eq_of_matrix_lem_1158 _ _).symm).trans (congrArg mvpoly_poly_eq_lem_10 (k a m))) (ρ.tor σ)⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → T.X} {d : T.R → E →L[ℂ] ℂ}
    (hd : ∀ f, HasFDerivAt (fun u => T.ev (x u) f) (d f) 0) (c : E) : ∃ v : T.R →ₗ[AlgebraicNumbers] ℂ, (∀ f, v f = d f c) ∧
      ∀ f f', v (f * f') = T.ev (x 0) f * v f' + T.ev (x 0) f' * v f :=
  ⟨⟨⟨fun f => d f c, fun f f' => by
    rw [(hd _).unique (by simpa only [map_add] using (hd f).fun_add (hd f'))]; rfl⟩, fun a f => by
    have := (hd (a • f)).unique (((hd f).const_mul a.1).congr_of_eventuallyEq (.of_forall fun u => map_smul (T.ev (x u)) a f))
    exact DFunLike.congr_fun this c⟩, fun _ => rfl, fun f f' => DFunLike.congr_fun ((hd (f * f')).unique
      (((hd f).fun_mul (hd f')).congr_of_eventuallyEq (.of_forall fun u => map_mul (T.ev (x u)) f f'))) c⟩

theorem matrix_linear_eq_lem_5332 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) : IsMatrixLinearExistsPred460 := fun D 𝔱 ρ C M T o m one M0 LinearRecurrenceNs110 is x hx => by
  obtain ⟨t, rfl⟩ := (o.im.2 _ x).1 ((o.sc _ sumDef_200).1.trans hx.symm)
  have pr : ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun y a => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y a).1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Fin T.n → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ u, Λ u = ∑ i, u i • ρ.e (ρ.J (i.cast o.can.2), 0) :=
    ⟨LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ _), Fintype.linearCombination_apply ℂ _⟩
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_7100 (Λ := Λ) ch fun u => by
    rw [hΛ, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, (proj ρ _).2 (by simp) rfl]
  have polynomial_rings_eq_lem_1186 : ψ 0 = D.y₀ := inj ch artinGaloisDef_260 hψ.self_of_nhds.1 sumDef_200 (by rw [hψ.self_of_nhds.2, map_zero, ArtinGaloisNs2080.Q.complex_analytic_eq_zero_lem_66])
  choose d hd using fun f => diff_eq_of_cont_lem_2 hψ (matrix_linear_eq_lem_8750 o t f)
  choose v v1 v2 using fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 (x := fun u => t • o.sec (ψ u)) hd (Pi.single i 1)
  refine ⟨v, ⟨by simpa only [polynomial_rings_eq_lem_1186] using v2, fun c₀ c h => ?_⟩, fun δ fx => ?_⟩
  · obtain ⟨a, e, abs_ne_zero_lem_124, -⟩ := is.prodDef_104
    obtain ⟨I, n0, -⟩ := m.core_arithmetic_eq_lem_19028 (t • o.sec (ψ 0))
    replace n0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n0)
    rw [← e.symm_apply_apply (I 0), ← Fin.cons_self_tail (e (I 0))] at n0
    generalize e (I 0) 0 = b₀, Fin.tail (e (I 0)) = μ at n0
    refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i : Fin T.n => (ρ.J (i.cast o.can.2), 0))
      fun _ _ e => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst e))) c ((hΛ c).symm.trans (core_arithmetic_eq_lem_19028 (C.base M M0 LinearRecurrenceNs110).1 hψ
        (fun b => hd (m.z (e.symm (Fin.cons b μ)))) (fun u r => ?_) n0 (c₀ := -c₀) fun b => ?_)))
    · obtain ⟨s, h⟩ := abs_ne_zero_lem_124 (t • o.sec (ψ u))
      refine ⟨s * ∏ j, C.θ M (ψ u) (μ j), fun b => ?_⟩
      rw [h, pr _ r, show mvpoly_poly_eq_lem_4 (D' := D) 1 (ψ u) = ψ u by simp [mvpoly_poly_eq_lem_4], e.apply_symm_apply, Fin.prod_univ_succ, mul_right_comm, mul_assoc]
      rfl
    rw [polynomial_rings_eq_lem_1186, neg_mul, eq_neg_iff_add_eq_zero, add_comm, ← h (e.symm (Fin.cons b μ)), congrArg (d _) (pi_eq_sum_univ' c), map_sum]
    simp only [map_smul, v1, smul_eq_mul]
  have injDef_100 : ∀ a b, coeff_deg_sum_mem_lem (o.mat (a * b)) = coeff_deg_sum_mem_lem (o.mat a) * coeff_deg_sum_mem_lem (o.mat b) := fun a b => by
    rw [map_mul]; exact Matrix.map_mul (f := Rat.castHom ℂ)
  obtain ⟨r, a, linear_recurrence_eq_lem_96, h⟩ := matrix_linear_le_lem_12 ρ o one.1.1.2.2 fx
  choose l hl using h
  obtain ⟨s, -, s1⟩ := (o.sc _ sumDef_200).2 δ
  have mv : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (mvpoly_poly_eq_lem_4 (o.mat δ) y) := fun y m => by
    obtain ⟨s', p, q⟩ := (o.sc y m).2 δ
    rw [p, T.polynomialRingsDef_124, smul_comm, show s' = s from Units.ext (by rw [q, s1, prod_eq_lem_478 ρ cn hl m, prod_eq_lem_478 ρ cn hl sumDef_200])]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, by rw [mv _ sumDef_200, linear_recurrence_eq_lem_96], fun Φ p i f => ?_, fun δ' fx' => ?_⟩
  · rw [s1, prod_eq_lem_478 ρ cn hl sumDef_200, ← mul_pow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ => mvpoly_poly_eq_lem_28 ρ a
      ((injDef_100 δ δ⁻¹).symm.trans (by simp)) hl _, one_pow]
  · obtain ⟨A, hA⟩ : ∃ A : (Fin T.n → ℂ) →L[ℂ] Fin T.n → ℂ, ∀ u i, A u i = l (ρ.J (i.cast o.can.2), 0) * u i :=
      ⟨ContinuousLinearMap.mul ℂ _ fun i => l (ρ.J (i.cast o.can.2), 0), fun _ _ => rfl⟩
    have k : ∀ᶠ u in 𝓝 0, T.ev (t • o.sec (ψ u)) (Φ f) = T.ev (t • o.sec (ψ (A u))) f :=
      (hψ.and ((A.continuous.tendsto' 0 0 (map_zero A)).eventually hψ)).mono fun u b => by
        have := ArtinGaloisNs2080.Q.matrix_linear_eq_lem_9674 r.1 D.y₀ (ψ u)
        rw [show _ *ᵥ D.y₀ = _ from linear_recurrence_eq_lem_96, show ((o.mat δ).map Rat.cast).map ofReal = coeff_deg_sum_mem_lem (o.mat δ) from ArtinGaloisNs2080.P.matrix_mem_lem_68 (o.mat δ), b.1.2, hΛ, mulVec_sum,
          Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, hl, smul_smul, mul_comm, ← hA], ← hΛ, ← b.2.2] at this
        rw [p, mv _ b.1.1, ← inj ch artinGaloisDef_260 (r.2 _ b.1.1) b.2.1 this, mvpoly_poly_eq_lem_4]
    have h := hd f
    rw [← map_zero A] at h
    rw [v1, v1, (hd (Φ f)).unique ((h.comp 0 A.hasFDerivAt).congr_of_eventuallyEq k), ← smul_eq_mul, ← map_smul]
    exact congrArg (d f) (funext fun j => by by_cases e : j = i <;> simp [hA, e])
  · choose l' hl' using (matrix_linear_le_lem_12 ρ o one.1.1.2.2 fx').2.2.2
    refine o.inj.1 (Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((injDef_100 _ _).trans (.trans (matrix_eq_lem_776 ρ.e fun i => ?_) (injDef_100 _ _).symm)))
    simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_comm (l i)]

end PureShimura.SchemesCurvesNs.MatrixLinearNs328
