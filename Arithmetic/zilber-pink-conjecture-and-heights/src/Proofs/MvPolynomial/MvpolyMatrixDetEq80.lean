import Proofs.MvPolynomial.MvpolyPolyMatrix249
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe31
import Proofs.MvPolynomial.MvpolyMatrixDetDefs13
import Proofs.Matrix.MatrixComplexFilter18
import Proofs.Convex.ConvexMvpolyPoly8

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.G
open Matrix MvPolynomial Filter Topology Metric aux_sym_6671 AuxNs1671.A
open Function (Injective ne_iff)
open aux_sym_9078 (aux_sym_3628 aux_sym_6975 aux_sym_1179)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 complexDef_360 sym auxDef_2809 AuxNs1017 aux_sym_7206 aux_sym_1133 AuxNs2909 AuxNs4271)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_2281.AuxNs3645 (aux_sym_10665)
open aux_sym_6671.G (aux_sym_1783 of_complex_lem_270)

def lo (G : ℕ) : Matrix (Fin G) (aux_sym_6975 G) ℂ := fromCols 0 1
theorem aux_eq_lem_12175 {G : ℕ} (T : aux_sym_3628 G) : lo G * aux_sym_1179 T = 1 := by simp [lo, aux_sym_1179, fromCols_mul_fromRows]
theorem eq_of_matrix_complex_lem_16 {G : ℕ} {n : Type} (T : aux_sym_3628 G) (A : Matrix (Fin G) n ℂ) : lo G * (aux_sym_1179 T * A) = A := by
  rw [← Matrix.mul_assoc, aux_eq_lem_12175, Matrix.one_mul]

section
variable {G n : ℕ} (U : AuxNs2909 G (Fin n)) (f : aux_sym_6959 G → Fin n)
def aux_sym_5923 : Subalgebra ℂ (complexDef_360 G → ℂ) where
  carrier := {φ | AnalyticOnNhd ℂ φ U.Ω ∧ (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (auxDef_2809 γ v) = φ v) ∧ AuxNs1017 U.Ω (fun v p => U.x v (f p)) φ}
  mul_mem' a b := ⟨a.1.mul b.1, fun γ c v h => congrArg₂ (· * ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((aux_sym_298.aux_lem_18627 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).2⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ c v h => congrArg₂ (· + ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((aux_sym_298.aux_lem_18627 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).1⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, fun _ _ _ _ => rfl, show AuxNs1017 _ _ fun _ => c by simpa only [eval_C] using (aux_sym_298.aux_lem_18627 _ _ U.Ω _).2.1 (C c)⟩
variable {U f} (cn : IsPreconnected U.Ω) {v₁ : complexDef_360 G} (m1 : v₁ ∈ U.Ω) (ch : ∀ v ∈ U.Ω, Injective (fderiv ℂ (fun y p => U.x y (f p)) v))
include cn m1 ch
theorem eq_of_complex_eval_lem (fl : aux_sym_9078.mvpolyIdealComplexDef_48) {κ : Type} [Fintype κ] {ψ : complexDef_360 G → κ → ℂ} {i : Fin n → κ} (e : ∀ v k, ψ v (i k) = U.x v k)
    (h : ∀ k, (ψ · k) ∈ aux_sym_5923 U f) (z : κ → ℂ) (r : ∀ p, (∀ v ∈ U.Ω, eval (ψ v) p = 0) → eval z p = 0) : ∃ v ∈ U.Ω, ψ v = z := by
  obtain ⟨P, -, hP⟩ := aux_sym_2832.aux_sym_5475.P.aux_sym_1794 fl aux_sym_298.aux_lem_1818 aux_sym_298.aux_lem_8461 G κ ⟨U.Γ, U.Ω, ψ, U.isOpen, U.aux_sym_8917, fun γ c v m => ⟨(U.aux_sym_940 γ c v m).1,
    funext fun k => (h k).2.1 γ c v m⟩, fun v m => .pi fun k => (h k).1 v m, fun v m => ⟨i ∘ f, by simpa only [Function.comp, e] using ch v m⟩,
    fun K c => (U.proper _ (c.image (aux_sym_3178 i).continuous)).imp fun _ a => ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, funext (e v)⟩⟩⟩
    (i ∘ f) cn ⟨v₁, m1, by simpa only [Function.comp, e] using ch _ m1⟩ fun k => by simpa only [Function.comp, e] using (h k).2.2
  exact hP.le fun p m => r p fun v a => hP.ge ⟨v, a, rfl⟩ p m
theorem aux_sym_1281 (fl : aux_sym_9078.mvpolyIdealComplexDef_48) (sp : aux_sym_9078.F.auxDef_10148) (sep : aux_sym_2832.aux_sym_5475.AuxNs163 U) (hx : ∀ k, (U.x · k) ∈ aux_sym_5923 U f) : ∃ (k : ℕ) (ψ : complexDef_360 G → Fin k → ℂ),
    (∀ i, (ψ · i) ∈ aux_sym_5923 U f) ∧ ∀ φ ∈ aux_sym_5923 U f, ∃ p, ∀ v ∈ U.Ω, φ v = eval (ψ v) p := by
  let res : (complexDef_360 G → ℂ) →ₐ[ℂ] U.Ω → ℂ := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ _ y.1
  let R := (aux_sym_5923 U f).map res
  let ev : U.Ω → R →ₐ[ℂ] ℂ := fun y => (Pi.evalAlgHom ℂ _ y).comp R.val
  have : Nonempty U.Ω := ⟨⟨_, m1⟩⟩
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, φ, a, rfl⟩ ⟨_, φ', b, rfl⟩ e
    refine or_iff_not_imp_left.2 fun n => Subtype.ext (funext fun y => ?_)
    obtain ⟨v, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact b.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero cn v.2 ((((a.1 v v.2).continuousAt.eventually_ne n).and
      (U.isOpen.mem_nhds v.2)).mono fun w u => (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) ⟨w, u.2⟩)).resolve_left u.1) y.2⟩
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨k, F, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (complex_lem_47 (ev := ev) (x := fun k => ⟨_, _, hx k, rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ z r
    obtain ⟨v, m, rfl⟩ := eq_of_complex_eval_lem cn m1 ch fl (ψ := fun v o => Option.elim o (φ v) (U.x v)) (i := some) (fun _ _ => rfl)
      (fun o => o.rec a hx) z fun p h => r p (Subtype.ext (funext fun y => (comp_aeval_apply _ (ev y) p).trans
        ((congrArg (eval · p) (funext fun o => o.rec rfl fun _ => rfl)).trans (h y y.2))))
    exact ⟨⟨v, m⟩, fun o => o.rec rfl fun _ => rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ y y' e
    obtain ⟨γ, c, e⟩ := sep y y.2 y' y'.2 (funext e)
    exact (a.2.1 γ c y y.2).symm.trans (congrArg φ e.symm)) (by
    rintro ⟨_, φ, a, rfl⟩ ρ
    obtain ⟨K, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := U.proper _ (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ)
    refine (aux_sym_6691.exists_bound_of_continuousOn (a.1.mono aux_sym_8407).continuousOn).imp fun b h y u => ?_
    obtain ⟨γ, c, e⟩ := aux_sym_5404 y y.2 fun i _ => mem_closedBall_zero_iff.2 (u i)
    exact (congrArg norm (a.2.1 γ c y y.2)).ge.trans (h _ e)) sp)
  choose ψ a b using fun i => (F (X i)).2
  refine ⟨k, fun v i => ψ i v, a, fun φ h => (s ⟨_, φ, h, rfl⟩).imp fun p e v m => (congrArg (ev ⟨v, m⟩) e).symm.trans ?_⟩
  exact AlgHom.congr_fun (algHom_ext (f := (ev ⟨v, m⟩).comp F) (g := aeval fun i => ψ i v) fun i =>
    (congrFun (b i) ⟨v, m⟩).symm.trans (aeval_X (fun i => ψ i v) i).symm) p
theorem aux_decl_109 (j : aux_sym_9078.aux_sym_5475.complexAnalyticDef_5) : ∃ aux_sym_10491 : aux_sym_6959 G → complexDef_360 G → complexDef_360 G, (∀ v ∈ U.Ω, (∀ z, ∃ r : aux_sym_6959 G → ℂ, z = ∑ k, r k • aux_sym_10491 k v) ∧
    ∀ k, AnalyticAt ℂ (aux_sym_10491 k) v ∧ fderiv ℂ (fun y p => U.x y (f p)) v (aux_sym_10491 k v) = Pi.single k 1) ∧
    ∀ k, ∀ φ ∈ aux_sym_5923 U f, (fun v => fderiv ℂ φ v (aux_sym_10491 k v)) ∈ aux_sym_5923 U f := by
  set ξ := fun y p => U.x y (f p)
  have h_step_22386 : AnalyticOnNhd ℂ ξ U.Ω := fun v m => .pi fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 v m) _
  let J := fun v => LinearMap.toMatrix' (fderiv ℂ ξ v).toLinearMap
  have e : ∀ v w, J v *ᵥ w = fderiv ℂ ξ v w := fun v w => LinearMap.toMatrix'_mulVec _ _
  have d : ∀ v ∈ U.Ω, IsUnit (J v).det := fun v m => (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    (funext (e v) ▸ ch v m :))
  have a1 : ∀ v ∈ U.Ω, ∀ k, AnalyticAt ℂ (fun v => (J v)⁻¹ *ᵥ Pi.single k 1) v ∧ fderiv ℂ ξ v ((J v)⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 :=
    fun v m k => ⟨.pi fun p => by
      simp only [mulVec_single_one]
      exact aux_sym_10665.aux_decl_130 (f := J) (fun k p => analyticAt_pi_iff.1
        (((ContinuousLinearMap.apply ℂ (complexDef_360 G) (Pi.single p 1 : complexDef_360 G)).analyticAt _).comp (h_step_22386 v m).fderiv) k) (d v m).ne_zero p k,
      by rw [← e, mulVec_mulVec, mul_nonsing_inv _ (d v m), one_mulVec]⟩
  refine ⟨fun k v => (J v)⁻¹ *ᵥ Pi.single k 1, fun v m => ⟨fun z => ⟨J v *ᵥ z, ?_⟩, a1 v m⟩, fun k φ h => ⟨fun v m =>
    ((ContinuousLinearMap.id ℂ (complexDef_360 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1), fun γ c v m => ?_, ?_⟩⟩
  · simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (d v m), one_mulVec]
  · have m' := (U.aux_sym_940 γ c v m).1
    have i : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : complexDef_360 G → E}, AnalyticAt ℂ F (auxDef_2809 γ v) →
        (∀ y ∈ U.Ω, F (auxDef_2809 γ y) = F y) → ∀ w, fderiv ℂ F (auxDef_2809 γ v) (fderiv ℂ (auxDef_2809 γ) v w) = fderiv ℂ F v w := fun a b w => by
      rw [← EventuallyEq.fderiv_eq (mem_of_superset (U.isOpen.mem_nhds m) b), fderiv_fun_comp v a.differentiableAt
        ((j G v).2 γ (U.aux_sym_8917 γ c v m)).1.differentiableAt]
      rfl
    beta_reduce
    rw [← i (h.1 _ m') (h.2.1 γ c), ch _ m' ((i (h_step_22386 _ m') (fun y u => congrArg (· ∘ f) (U.aux_sym_940 γ c y u).2) _).trans
      ((a1 v m k).2.trans (a1 _ m' k).2.symm))]
  · obtain ⟨ψ, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_298.aux_lem_1818 _ ξ _ (h_step_22386 _ m1) (ch _ m1)
    obtain ⟨r, aux_sym_6612, aux_sym_9087⟩ := Metric.eventually_nhds_iff_ball.1 ((aux_sym_8407.eventually_analyticAt.and aux_sym_5404).and
      (aux_sym_8407.continuousAt.eventually (aux_sym_6691.self_of_nhds.symm ▸ U.isOpen.mem_nhds m1 :)))
    have aux_sym_7089 : AnalyticOnNhd ℂ (φ ∘ ψ) (ball (ξ v₁) r) := fun z u => (h.1 _ (aux_sym_9087 z u).2).comp (aux_sym_9087 z u).1.1
    refine (aux_sym_298.aux_lem_14383.1 _ _ _ (Pi.single k 1) isOpen_ball aux_sym_7089 (h.2.2.imp fun P p => ⟨p.1, fun z u =>
      (congrArg (aux_sym_7206 P · (φ (ψ z))) (aux_sym_9087 z u).1.2.symm).trans (p.2 _ (aux_sym_9087 z u).2)⟩)).imp fun P p => ⟨p.1,
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v m => aux_sym_2832.aux_sym_5475.P.complex_analytic_of_mvpoly_lem_7 (h_step_22386 v m)
        (((ContinuousLinearMap.id ℂ (complexDef_360 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1)) P) cn m1 ?_⟩
    filter_upwards [aux_sym_6691.eventually_nhds, U.isOpen.mem_nhds m1, (h_step_22386 _ m1).continuousAt.eventually (ball_mem_nhds _ aux_sym_6612)] with y c1 c2 aux_sym_10146
    refine (congrArg (aux_sym_7206 P _) ?_).trans (p.2 _ aux_sym_10146)
    rw [← EventuallyEq.fderiv_eq (f₁ := (φ ∘ ψ) ∘ ξ) (f := φ) (c1.mono fun _ u => congrArg φ u),
      fderiv_comp y (aux_sym_7089 _ aux_sym_10146).differentiableAt (h_step_22386 y c2).differentiableAt]
    exact congrArg _ (a1 y c2 k).2
end

theorem aux_sym_8515 (a : AuxStruct182) (j : aux_sym_10635) {g r M L c₀} (Y : aux_sym_2832.aux_sym_5475.AuxStruct68 g r M L c₀) :
    AuxStruct76 Y.U.Ω (fun v => aux_sym_138 (aux_sym_2832.co M) c₀ (sym v)) (fun v => aux_sym_1179 (sym v) * lo (g + r)) (aux_sym_1179 (0 : aux_sym_3628 (g + r)) * lo (g + r)) 1 := by
  obtain ⟨h_step_35953, h_step_20912⟩ := Y.full.all
  have m1 := Y.C.sub Y.C.mem
  have ch := h_step_35953 ▸ Y.C.aux_sym_7565
  have hx : ∀ k, (Y.U.x · k) ∈ aux_sym_5923 Y.U Y.C.f := fun k => ⟨fun v m => analyticAt_pi_iff.1 (Y.U.aux_sym_5420 v m) k,
    fun γ c v m => congrFun (Y.U.aux_sym_940 γ c v m).2 k, h_step_35953 ▸ Y.C.aux_sym_9447 k⟩
  obtain ⟨k, ψ, a1, a2⟩ := aux_sym_1281 Y.mu.conn m1 ch a.G.f.fld_1734 a.G.f.fld_216 Y.mu.sep hx
  obtain ⟨aux_sym_10491, aux_sym_8407, aux_sym_6691⟩ := aux_decl_109 Y.mu.conn m1 ch j.aux_sym_4079
  have hψ : ∀ o, (fun v => Sum.elim (Y.U.x v) (ψ v) o) ∈ aux_sym_5923 Y.U Y.C.f := fun o => o.rec hx a1
  choose p hp using fun k o => a2 _ (aux_sym_6691 k _ (hψ o))
  choose aux_sym_6050 hB using Y.full.aux_sym_1184
  refine ⟨Y.U.isOpen, _, inferInstance, .inl ∘ Y.ι, fun v => Sum.elim (Y.U.x v) (ψ v), fun v => (Y.C.aux_sym_5986 v)⁻¹, aux_sym_10491,
    fun k o => rename .inr (p k o), fun k => of fun i l => -X (.inl (aux_sym_6050 k i l)),
    eq_of_complex_eval_lem Y.mu.conn m1 ch a.G.f.fld_1734 (i := .inl) (fun _ _ => rfl) hψ, fun v m => ?_⟩
  have d := (Y.C.ne v (h_step_35953.ge m)).2
  have e1 : Y.C.aux_sym_5986 v * aux_sym_1179 (0 : aux_sym_3628 (g + r)) = aux_sym_1179 (sym v) * (Y.C.aux_sym_5986 v).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Y.C.aux_sym_5986 v), Y.C.flag v m]
    simp [aux_sym_1179, fromBlocks_mul_fromRows, fromRows_mul]
  have e2 : aux_sym_1179 (0 : aux_sym_3628 (g + r)) = (Y.C.aux_sym_5986 v)⁻¹ * aux_sym_1179 (sym v) * (Y.C.aux_sym_5986 v).toBlocks₂₂ := by
    rw [Matrix.mul_assoc, ← e1, nonsing_inv_mul_cancel_left _ _ d.isUnit]
  have aux_sym_7858 := mul_eq_one_comm.1 (((Matrix.mul_assoc _ _ _).trans (congrArg _ e2.symm)).trans (aux_eq_lem_12175 0))
  refine ⟨⟨funext (Y.rat v m).2, ?_, ?_, (one_mul _).trans (mul_one _).symm⟩, fun o => (hψ o).1 v m,
    (isUnit_nonsing_inv_det _ d.isUnit).ne_zero, aux_sym_10665.aux_decl_130 (fun i l => Y.C.complex_fld_14 i l v m) d, (aux_sym_8407 v m).1, fun k => ⟨((aux_sym_8407 v m).2 k).1,
      fun o => (hp k o v m).trans (of_complex_lem_270 _ _ _).symm, fun i l => congrFun (congrFun
        ((aux_sym_298.aux_lem_27736 ℂ _ _ Y.C.aux_sym_5986 v _ (fun i l _ u => u ▸ Y.C.complex_fld_14 i l v m) d).1.trans ?_) i) l⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _⁻¹, ← Matrix.mul_assoc (lo (g + r)), ← Matrix.mul_assoc (aux_sym_1179 (0 : aux_sym_3628 (g + r))), e2, Matrix.mul_assoc _ _ (lo (g + r) * _), aux_sym_7858, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv _ d.isUnit, ← Matrix.mul_assoc (Y.C.aux_sym_5986 v), e1, Matrix.mul_assoc _ (Y.C.aux_sym_5986 v), ← Matrix.mul_assoc (Y.C.aux_sym_5986 v), e1]
    simp only [Matrix.mul_assoc, eq_of_matrix_complex_lem_16]
  · have c := Y.C.conn v (h_step_35953.ge m) (aux_sym_10491 k v)
    have c' := ((aux_sym_8407 v m).2 k).2
    rw [fderiv_pi fun p => ((hx _).1 v m).differentiableAt] at c'
    simp only [h_step_20912, Pi.one_apply, _root_.inv_one, one_smul, show ∀ p, fderiv ℂ (fun y => Y.U.x y (Y.C.f p)) v (aux_sym_10491 k v) = _ from congrFun c',
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    rw [c, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← neg_mul]
    exact congrArg (· * _) (Matrix.ext fun i l => by simp [hB k i l v m])

theorem AuxStruct76.aux_decl_100 {ι ι' κ κ' N N' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype N] [DecidableEq N] [Fintype N']
    [DecidableEq N'] {O O'} {y : (ι → ℂ) → κ → ℂ} {y' : (ι' → ℂ) → κ' → ℂ} {p p'} {π : Matrix N N ℂ} {π' : Matrix N' N' ℂ}
    (h : AuxStruct76 O y p π 1) (h' : AuxStruct76 O' y' p' π' 1) : AuxStruct76 {v : ι ⊕ ι' → ℂ | v ∘ .inl ∈ O ∧ v ∘ .inr ∈ O'}
      (fun v (k : κ × κ') => y (v ∘ .inl) k.1 * y' (v ∘ .inr) k.2) (fun v => fromBlocks (p (v ∘ .inl)) 0 0 (p' (v ∘ .inr)))
      (fromBlocks π 0 0 π') (fromBlocks 1 0 0 0) := by
  obtain ⟨o, σ, _, e, x, H, aux_sym_10491, a, B, s, h⟩ := h
  obtain ⟨o', σ', _, e', x', H', h_step_17194, a', B', s', h'⟩ := h'
  let P := MvPolynomial ((σ ⊕ σ') ⊕ κ × κ') ℂ
  let b : ι ⊕ ι' → σ ⊕ σ' → P := Sum.elim (fun k => Sum.elim (fun o => rename (.inl ∘ .inl) (a k o)) 0)
    fun k => Sum.elim 0 fun o => rename (.inl ∘ .inr) (a' k o)
  let aux_sym_4166 := fun v : ι ⊕ ι' → ℂ => Sum.elim (Sum.elim (x (v ∘ .inl)) (x' (v ∘ .inr))) fun k : κ × κ' =>
    x (v ∘ .inl) (e k.1) * x' (v ∘ .inr) (e' k.2)
  let aux_sym_7814 : ι ⊕ ι' → (ι ⊕ ι' → ℂ) → _ := Sum.elim (fun k v => Sum.elim (aux_sym_10491 k (v ∘ .inl)) 0) fun k v => Sum.elim 0 (h_step_17194 k (v ∘ .inr))
  refine ⟨(o.preimage (aux_sym_3178 Sum.inl).continuous).inter (o'.preimage (aux_sym_3178 Sum.inr).continuous), (σ ⊕ σ') ⊕ κ × κ', inferInstance, .inr,
    aux_sym_4166, fun v => fromBlocks (H (v ∘ .inl)) 0 0 (H' (v ∘ .inr)), aux_sym_7814,
    fun k => Sum.elim (b k) fun c => X (.inl (.inl (e c.1))) * b k (.inr (e' c.2)) + X (.inl (.inr (e' c.2))) * b k (.inl (e c.1)),
    Sum.elim (fun k => fromBlocks ((B k).map (rename (.inl ∘ .inl))) 0 0 0) fun k => fromBlocks 0 0 0 ((B' k).map (rename (.inl ∘ .inr))),
    fun z r => ?_, fun v m => ?_⟩
  · obtain ⟨v, m, c⟩ := s (z ∘ .inl ∘ .inl) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.1))
    obtain ⟨v', m', c'⟩ := s' (z ∘ .inl ∘ .inr) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.2))
    refine ⟨Sum.elim v v', ⟨m, m'⟩, funext ?_⟩
    rintro ((o | o) | k)
    exacts [congrFun c o, congrFun c' o, by
      have := r (X (.inl (.inl (e k.1))) * X (.inl (.inr (e' k.2))) - X (.inr k)) fun _ _ => by simp [aux_sym_4166]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero] at this
      exact (congrArg₂ (· * ·) (congrFun c _) (congrFun c' _)).trans this]
  obtain ⟨⟨c1, c2, aux_sym_10146, -⟩, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986⟩ := h _ m.1
  obtain ⟨⟨d1, d2, d3, -⟩, aux_sym_5663, aux_sym_6133, aux_sym_7310, h_step_52562, h_step_35166⟩ := h' _ m.2
  have r1 : ∀ f, eval (x (v ∘ .inl)) f = eval (aux_sym_4166 v) (rename (.inl ∘ .inl) f) := fun f => by rw [eval_rename]; rfl
  have r2 : ∀ f, eval (x' (v ∘ .inr)) f = eval (aux_sym_4166 v) (rename (.inl ∘ .inr) f) := fun f => by rw [eval_rename]; rfl
  have dt := (det_fromBlocks_zero₂₁ _ 0 _).trans_ne (mul_ne_zero aux_sym_4544 aux_sym_6133)
  refine ⟨⟨funext fun k => congrArg₂ (· * ·) (congrFun c1 _) (congrFun d1 _), by simp only [aux_sym_7797, c2, d2],
    by simp only [of_matrix_det_lem_58 dt, aux_sym_7797, aux_sym_10146, d3], by simp only [aux_sym_7797, mul_one, one_mul, mul_zero, zero_mul]⟩, ?_, dt, ?_, fun z => ?_,
    fun k => ⟨k.rec (fun k => complex_analytic_of_norm_lem_2 (of_complex_lem_155 _ (aux_sym_4986 k).1) analyticAt_const) fun k => complex_analytic_of_norm_lem_2 analyticAt_const (of_complex_lem_155 _ (h_step_35166 k).1), ?_, ?_⟩⟩
  · rintro ((o | o) | k)
    exacts [of_complex_lem_155 _ (aux_sym_10046 o), of_complex_lem_155 _ (aux_sym_5663 o), (of_complex_lem_155 _ (aux_sym_10046 _)).mul (of_complex_lem_155 _ (aux_sym_5663 _))]
  · rintro (i | i) (l | l)
    exacts [of_complex_lem_155 _ (aux_sym_6327 i l), analyticAt_const, analyticAt_const, of_complex_lem_155 _ (aux_sym_7310 i l)]
  · obtain ⟨t, e1⟩ := aux_sym_6317 (z ∘ .inl)
    obtain ⟨t', e2⟩ := h_step_52562 (z ∘ .inr)
    refine ⟨Sum.elim t t', funext ?_⟩
    rintro (i | i)
    exacts [by simpa [aux_sym_7814] using congrFun e1 i, by simpa [aux_sym_7814] using congrFun e2 i]
  · have f : ∀ o, fderiv ℂ (fun v => aux_sym_4166 v (.inl o)) v (aux_sym_7814 k v) = eval (aux_sym_4166 v) (b k o) := by
      rcases k with k | k <;> rintro (o | o)
      exacts [(complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_10046 o) _).trans (((aux_sym_4986 k).2.1 o).trans (r1 _)), (complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_5663 o) _).trans ((map_zero _).trans (map_zero (eval _)).symm),
        (complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_10046 o) _).trans ((map_zero _).trans (map_zero (eval _)).symm), (complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_5663 o) _).trans (((h_step_35166 k).2.1 o).trans (r2 _))]
    rintro (o | c)
    · exact f o
    simp only [Sum.elim_inr, map_add, map_mul, eval_X, ← f]
    exact congrArg (· (aux_sym_7814 k v)) (fderiv_fun_mul (of_complex_lem_155 Sum.inl (aux_sym_10046 (e c.1))).differentiableAt (of_complex_lem_155 Sum.inr (aux_sym_5663 (e' c.2))).differentiableAt)
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_map, Matrix.map_zero _ (map_zero (eval _)), aux_sym_7797,
      zero_mul, Matrix.map_map, Function.comp_def (eval _), ← r1, ← r2] <;> rintro (i | i) (l | l)
    exacts [(complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_6327 i l) _).trans ((aux_sym_4986 k).2.2 i l), by simp, by simp, (complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_7310 i l) _).trans (map_zero _),
      (complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_6327 i l) _).trans (map_zero _), by simp, by simp, (complex_deriv_eq_of_analytic_lem_3 _ (aux_sym_7310 i l) _).trans ((h_step_35166 k).2.2 i l)]
end AuxNs1671.G
