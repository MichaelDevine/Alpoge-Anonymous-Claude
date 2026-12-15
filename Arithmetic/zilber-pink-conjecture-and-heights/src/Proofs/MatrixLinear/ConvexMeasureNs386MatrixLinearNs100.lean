import Proofs.ConvexMeasure.ConvexMeasureNs386ConvexMeasureEq
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex PureShimura Filter Topology Module CoreArithmeticNs3622 MixedShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 matrixDef_106 IsPolynomialRingsExistsPred102)
open OptimalSubvarieties (tau_2 absDef_574 matrixLinearDef_1116)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : ArtinGaloisNs1088 (g + r)} {B : CoreArithmeticNs3622 g} {x : B.P r}

def MatrixLinearNs100 (T T' Y : ArtinGaloisNs1088 (g + r)) : Prop := ∃ k : ArtinGaloisNs1088 (g + r), k.det ≠ 0 ∧ matrixDef_106 T' * k = matrixLinearDef_1116 T * fromRows (1 : ArtinGaloisNs1088 (g + r)) Y
theorem MatrixLinearNs100.matrixLinearDef_184 (d : (matrixLinearDef_1116 T).det ≠ 0) (h : MatrixLinearNs100 T T' Y) : ((matrixLinearDef_1116 T)⁻¹ * matrixDef_106 T').toRows₁.det ≠ 0 ∧
    Y * ((matrixLinearDef_1116 T)⁻¹ * matrixDef_106 T').toRows₁ = ((matrixLinearDef_1116 T)⁻¹ * matrixDef_106 T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (MatrixLinearNs2372.artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ => (matrixLinearDef_1116 T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((matrixLinearDef_1116 T)⁻¹ * matrixDef_106 T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem MatrixLinearNs100.matrix_linear_eq_of_mvpoly_poly_lem_8 (d : (matrixLinearDef_1116 T).det ≠ 0) (h : MatrixLinearNs100 T T' Y) (h' : MatrixLinearNs100 T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.matrixLinearDef_184 d).1.isUnit).mul_right_cancel ((h.matrixLinearDef_184 d).2.trans (h'.matrixLinearDef_184 d).2.symm)
theorem MatrixLinearNs100.convex_measure_le_lem_18 (h : MatrixLinearNs100 T T' Y) : tau_2 T' * (1 + tau_2 Y) = tau_2 T + IsPolynomialRingsExistsPred102 (tau_2 T) * tau_2 Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [matrixLinearDef_1116, fromCols_mul_fromRows, Matrix.mul_one, matrixDef_106, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + tau_2 Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, matrixDef_106, OptimalSubvarieties.low, tau_2, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, matrixDef_106, OptimalSubvarieties.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, matrixDef_106, OptimalSubvarieties.low, tau_2, IsPolynomialRingsExistsPred102, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem matrixLinearDef_8 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r)) (L : _ →ₗ[ℂ] IsPolynomialRingsEqPred490 B.E.n ℂ), ArtinGaloisNs142 (B.X r) x diff_deriv_eq_lem ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.IsMatrixLinearLePred x) (B.IsMatrixLinearLePred z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ MatrixLinearNs100 x.1 z.1 (Y w)) ∧
    ∀ 𝔨, OptimalSubvarieties.ArtinGaloisNs1668 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = OptimalSubvarieties.finrankDef_12 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ OptimalSubvarieties.submoduleAbsDef 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, IsNormLePred22, artin_galois_eq_lem_252, h_step_hyp_15704, im⟩, matrix_linear_eq_lem_6810, ind, IsMvpolyPolyCoeffNeZeroPred, -, sub⟩ := a.l.val_fld_3120 g r 𝔭 _ (witt_subspace_eq_lem_336.matrix_linear_prop_lem_2132 a.l)
  have d := (a.l.val_fld_5166 g r _ h.1).1
  have sumDef_200 : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace IsMvpolyPolyCoeffNeZeroPred : ∀ w ∈ Ω, MatrixLinearNs100 x.1 (Φ w) (Y w) := IsMvpolyPolyCoeffNeZeroPred
  let ω := Function.invFunOn Φ Ω
  have abelianHeightsDef_260 : ∀ T ∈ absDef_574 g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans core_arithmetic_exists_lem_182).ge m)
  have complexAnalyticDef_38 : ∀ T ∈ absDef_574 g r, MatrixLinearNs100 x.1 T (Y (ω T)) := fun T m => by simpa only [(abelianHeightsDef_260 T m).2] using IsMvpolyPolyCoeffNeZeroPred _ (abelianHeightsDef_260 T m).1
  have complexAnalyticDef_128 : ∀ w ∈ Ω, Φ w ∈ absDef_574 g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans core_arithmetic_exists_lem_182).le ⟨w, m, rfl⟩
    ⟨this, iY ((complexAnalyticDef_38 _ this).matrix_linear_eq_of_mvpoly_poly_lem_8 d (IsMvpolyPolyCoeffNeZeroPred w m))⟩
  obtain ⟨b, -, s⟩ := MatrixLinearNs806.MatrixLinearNs812.matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨Λ, hΛ⟩ := artin_galois_iff_lem_538 s a.G.f.val_fld_574 a.G.f.val_fld_4180 y.ch y.aut (τ := tau_2 x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := complex_analytic_mem_lem_14 fun k => convex_measure_eq_lem_2788 y.ch y.aut h.2 sumDef_200 (p := id) (fun _ => id) (.coreArithmeticDef_34 fun i => .convexMeasureDef_16 (complex_analytic_ne_zero_lem_44 i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have h_step_hyp_52132 : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(abelianHeightsDef_260 _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(complexAnalyticDef_128 _ m).1, m'⟩,
      funext (Sum.rec (congrFun (complexAnalyticDef_128 _ m).2) (congrFun e))⟩⟩
  have matrix_linear_le_lem_368 : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have core_arithmetic_eq_lem_4396 : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (OptimalSubvarieties.matrix_linear_eq_lem_166 (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, MatrixLinearNs806.MatrixLinearNs1610.coreArithmeticDef_2656 ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨tau_2, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω h_step_hyp_15704).symm.trans (complexAnalyticDef_128 0 artin_galois_eq_lem_252).2)) (congrFun complex_analytic_eq_zero_lem_66)), fun z m z' m' e => Prod.ext ?g1
      (convex_measure_mem_lem_216 y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), h_step_hyp_52132 ▸ (IsNormLePred22.linear_preimage _).inter
        ((convex_eq_lem_14 y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(convex_measure_eventually_lem_128 y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (convex_measure_eventually_lem_128 y.ch sumDef_200 m.2).1⟩, ?coreArithmeticDef_2204⟩, .coreArithmeticDef_34 (Sum.rec (fun i => ?artin_galois_eq_lem_10278) fun i => ?artin_galois_eq_lem_1364),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?artin_galois_eq_lem_4184) fun i => ?matrix_linear_eq_lem_266), ?matrix_linear_eq_lem_11610⟩⟩, fun v e => ?finrank_eq_lem_10,
    fun z m => ⟨?prop_fld_1818, rfl, fun w => ⟨fun e => e ▸ complexAnalyticDef_38 _ m.1, fun e => iY ((complexAnalyticDef_38 _ m.1).matrix_linear_eq_of_mvpoly_poly_lem_8 d e)⟩⟩, fun 𝔨 n => ?matrix_linear_eq_zero_lem_256⟩
  case g1 => exact (abelianHeightsDef_260 _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (abelianHeightsDef_260 _ m'.1).2)
  case g2 =>
    rw [h_step_hyp_52132]
    filter_upwards [(matrix_linear_le_lem_368 Sum.inl (ch z)).eventually (o.mem_nhds (abelianHeightsDef_260 _ m.1).1), (matrix_linear_le_lem_368 Sum.inr (ch z)).eventually (convex_measure_eventually_lem_128 y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case coreArithmeticDef_2204 =>
    filter_upwards [(matrix_linear_le_lem_368 Sum.inr (diff_deriv_eq_lem x)).eventually (convex_measure_eventually_lem_128 y.ch sumDef_200 h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (diff_deriv_eq_lem x)).eventually
        (CoreArithmeticNs192.MatrixLinearNs1270.mvpoly_poly_eq_lem_102 ((CoreArithmeticNs192.MatrixLinearNs1270.polynomial_rings_eq_lem_4414 h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [CoreArithmeticNs192.MatrixLinearNs1270.IsMatrixSumEqPred2, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case artin_galois_eq_lem_10278 =>
    have abelianHeightsDef_526 : ComplexAnalyticNs166 (linear_recurrence_le_lem (B.X r) diff_deriv_eq_lem) fun z => matrixDef_106 z.1 :=
      .coreArithmeticDef_34 (Sum.rec (fun i => .coreArithmeticDef_34 fun j => .convexMeasureDef_16 (complex_analytic_ne_zero_lem_44 (Sum.inl (i, j)))) fun i => .const ((1 : ArtinGaloisNs1088 (g + r)) i))
    have r1 := abelianHeightsDef_526.matrix_linear_prop_of_mvpoly_poly_lem_16 (mulLeftLinearMap _ ℂ (matrixLinearDef_1116 x.1)⁻¹)
    have r2 : ComplexAnalyticNs166 (linear_recurrence_le_lem (B.X r) diff_deriv_eq_lem) fun z => Y (ω z.1) := .coreArithmeticDef_34 fun i => .solve (M := fun z : B.P r => ((matrixLinearDef_1116 x.1)⁻¹ * matrixDef_106 z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((matrixLinearDef_1116 x.1)⁻¹ * matrixDef_106 z.1).toRows₂ i)
      (.coreArithmeticDef_34 fun i => .coreArithmeticDef_34 fun j => .convexMeasureDef_16 (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.coreArithmeticDef_34 fun j => .convexMeasureDef_16 (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((complexAnalyticDef_38 _ m.1).matrixLinearDef_184 d).1, (mulVec_transpose _ _).trans (congrFun ((complexAnalyticDef_38 _ m.1).matrixLinearDef_184 d).2 i)⟩
    replace r2 := (r2.matrix_linear_prop_of_mvpoly_poly_lem_16 l).matrix_linear_prop_of_mvpoly_poly_lem_16 (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case artin_galois_eq_lem_1364 =>
    exact (convex_measure_eq_lem_2788 y.ch y.aut sumDef_200 h.2 (S := B.X r) (c := diff_deriv_eq_lem) (fun _ m => m.2) (.coreArithmeticDef_34 fun i => .convexMeasureDef_16 (complex_analytic_ne_zero_lem_44 (Sum.inr i)))).matrix_linear_prop_of_mvpoly_poly_lem_16 (LinearMap.proj i)
  case artin_galois_eq_lem_4184 => exact (matrix_linear_eq_lem_6810 i.1 i.2 _ (abelianHeightsDef_260 _ m.1).1).comp_of_eq (core_arithmetic_eq_lem_4396 Sum.inl (ch z)) rfl
  case matrix_linear_eq_lem_266 => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (core_arithmetic_eq_lem_4396 Sum.inr (ch z)) rfl
  case matrix_linear_eq_lem_11610 => exact congrArg₂ Sum.elim (congrArg OptimalSubvarieties.matrix_linear_eq_lem_166 (abelianHeightsDef_260 _ m.1).2) (hψ _ m.2).2
  case finrank_eq_lem_10 =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case prop_fld_1818 =>
    exact ((MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_eq_lem_5822 B.card_prod_le_lem_40 y.ch (convex_measure_mem_lem_408 h.1) (convex_measure_mem_lem_408 m.1) h.2 m.2).trans
      (congrArg (MatrixLinearNs806.MatrixLinearNs1610.tendstoDef_18 B.e · _) (hΛ _ m.1.2 _ (complexAnalyticDef_38 _ m.1).convex_measure_le_lem_18))).symm
  case matrix_linear_eq_zero_lem_256 =>
    obtain ⟨U, u1, core_arithmetic_eq_lem_20322, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (abelianHeightsDef_260 _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (core_arithmetic_eq_lem_20322 _ (abelianHeightsDef_260 _ m.1).1)⟩

theorem finrank_eq_lem_22 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r)), ArtinGaloisNs142 (B.X r) x diff_deriv_eq_lem ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ MatrixLinearNs100 x.1 z.1 (Y w)) ∧
    ∀ l, ArtinGaloisNs1668 l x → ∃ W ≤ V, finrank ℂ W = finrankDef_12 l x ∧ submoduleAbsDef l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := matrixLinearDef_8 a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.val_fld_546 g r _ _ n.1).2.2.2.1 _ (matrix_linear_eq_lem_2588 a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := matrix_linear_exists_lem_1524 a d n
  have s := fun U n => (y.core_arithmetic_le_lem_6338 B.E U (B.IsMatrixLinearLePred x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.IsMatrixLinearLePred x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ submoduleAbsDef l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (matrix_linear_mem_lem_328 m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ submoduleAbsDef l x, z ∈ B.X r := fun z k => matrix_linear_mem_lem_1662 k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have linear_recurrence_eq_lem_486 : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_iff_lem_662 _ _ _ _).1 (convex_measure_mem_lem_216 y.ch y.aut (matrix_linear_mem_lem_328 h) (matrix_linear_mem_lem_328 m) (matrix_linear_mem_lem_328 h)
        (((c z m).1.symm.trans k.2).trans complex_analytic_eq_zero_lem_66.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, matrix_linear_mem_lem_798 a h.1 m.1 (B.sum_prod_eq_lem_184.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ complex_analytic_eq_zero_lem_66)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((matrix_linear_mem_lem_70 (B := B) a d (matrix_linear_eq_lem_2588 a h.1)).2.2 _ i').2
      rw [matrix_det_eq_lem, schemes_curves_eq_lem_1568, le_bot_iff.1 (matrix_linear_le_lem_1710 a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.sum_prod_eq_lem_184.1, submodule_eq_zero_lem_6,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.IsMatrixLinearLePred z = B.IsMatrixLinearLePred x := congrArg₂ _ j (convex_measure_mem_lem_216 y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans complex_analytic_eq_zero_lem_66.symm))
      exact ⟨(e z m).2 ⟨i, matrix_linear_mem_lem_328 m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ complex_analytic_eq_zero_lem_66)⟩
  have linear_recurrence_eq_lem_500 : W.map L = B.E.slice (mvpoly_poly_le_of_submodule_lem l) (B.IsMatrixLinearLePred x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (matrix_linear_mem_lem_328 m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((tendsto_has_deriv_deriv_eq_lem _ ζ).eventually (convex_measure_eventually_lem_128 y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [complex_analytic_eq_zero_lem_66, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (PureShimura.L.complex_analytic_iff_lem_64 f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := linear_recurrence_eq_lem_228 b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [inj_exists_of_matrix_lem L W, submodule_mem_lem_382 a n.1.2.1, ← r', ← (s _ f1).2.1, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, inj_exists_of_matrix_lem p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem matrix_linear_eq_lem_11318 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) : IsAnalyticConvexDetIffPred := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := finrank_eq_lem_22 a y d (matrix_linear_mem_lem_1662 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, deriv_sum_eq_zero_lem {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.deriv_sum_eq_zero_lem w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ submoduleAbsDef l x, MvPolynomial.eval (diff_deriv_eq_lem z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704, core_arithmetic_le_lem_6436, core_arithmetic_le_lem_3714, b, core_arithmetic_le_lem_4550⟩ := t.artin_galois_eq_lem_7100 w k
    refine ⟨Ω, Φ, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704.trans e.symm, core_arithmetic_le_lem_6436, core_arithmetic_le_lem_3714, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (core_arithmetic_le_lem_4550 u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, inj_exists_of_matrix_lem (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.complex_analytic_eq_zero_of_deriv_lem_4 t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(matrix_linear_eq_lem_10312 a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.complex_analytic_eq_zero_of_deriv_lem_4 t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.mvpoly_poly_exists_lem_76 fun P i => u P fun z m => i z m.1 m.2)

theorem matrix_linear_eq_lem_12704 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) : IsAnalyticEventuallyPred := fun g r B κ _ Ω β 𝒳 o k matrix_linear_eq_lem_6810 s c h => schemes_curves_mem_lem_426 o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := finrank_eq_lem_22 a y d (matrix_linear_mem_lem_1662 n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.artin_galois_prop_lem_1672 matrix_linear_eq_lem_6810 s
end MixedShimura.ConvexMeasureNs386
