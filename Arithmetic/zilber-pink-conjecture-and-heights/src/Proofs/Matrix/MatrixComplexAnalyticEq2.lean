import Proofs.Derivation.DerivationMatrixSubmoduleEqZero
import Proofs.Matrix.MatrixComplexAnalytic15
import Proofs.Matrix.MatrixTraceSubmoduleEqZero4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76 complexEventuallyNhdsDef_25)
open aux_sym_2962.Ab (aux_sym_9192 aux_lem_29810)
open aux_sym_298.aux_sym_9507 (aux_eq_lem_4368 complex_eq_lem_656 aux_mem_lem_2691)
open scoped ComplexOrder
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {x : aux_sym_3583 D.n ℂ}

theorem complex_eq_lem_192 (Z a : aux_sym_3583 D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (aux_eq_lem_2050 (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (aux_eq_lem_10227 _ Z))
theorem eq_of_complex_lem_111 (y : aux_sym_3583 D.n ℝ) (a : aux_sym_3583 D.n ℂ) : star (D.aux_sym_905 y *ᵥ a) = D.aux_sym_905 y *ᵥ star a := by rw [AuxStruct54.aux_sym_905, complex_eq_lem_192, aux_sym_10665.P.aux_eq_lem_472]
theorem eq_of_complex_lem_1003 (y : aux_sym_3583 D.n ℝ) (a : aux_sym_3583 D.n ℂ) : star (D.aux_sym_68 y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [complex_eq_lem_656, aux_eq_lem_4368, star_neg, star_smul, star_add, eq_of_complex_lem_111, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem eq_of_complex_lem_596 (Z a : aux_sym_3583 D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, complex_eq_lem_192, star_inv₀, star_ofNat]
theorem aux_lem_13973 (h : aux_sym_2312 D x) : aux_sym_2312 D (star x) := fun y hy => by rw [← eq_of_complex_lem_111, h y hy, star_zero]
theorem eq_zero_of_complex_lem_130 (h : aux_sym_2312 D x) (e : star x ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (aux_sym_5219 D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.aux_sym_6532 D.y₀) = -(aux_sym_9261 D.L ℂ * (1 + (D.aux_sym_905 D.y₀ ^ 2 + D.aux_sym_905 D.y₀ ^ 2))) := by
    rw [AuxStruct54.aux_sym_6532, two_smul, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_278]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ aux_sym_10665.P.aux_sym_4150, e] at this

theorem aux_sym_4680 : auxDef_12405 := fun D x h => by
  obtain ⟨e, aux_sym_1889⟩ := aux_sym_2962.AuxNs4467.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → aux_sym_2312 D x := fun x h y hy => by
    have := aux_sym_2962.AuxNs4467.aux_sym_407 aux_sym_1889 aux_sym_10665.P.aux_sym_4150 (neg_ne_zero.2 I_ne_zero) aux_sym_2962.AuxNs4467.complex_mem_lem_40 (fun w m => m.self_of_nhdsWithin aux_sym_10665.P.aux_sym_4150) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [aux_eq_lem_4368, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [AuxStruct54.aux_sym_905, ← aux_sym_2962.AuxNs4467.aux_eq_lem_1708 aux_sym_1889 hy, ← ((aux_sym_2962.AuxNs4467.aux_sym_8116 D e aux_sym_1889).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ aux_lem_13973 (k _ fun y hy => by rw [← eq_of_complex_lem_1003, h y hy, star_zero])

theorem aux_sym_4323 (c : aux_sym_298.AuxStruct68 D) (h : y ∈ D.X) {f : aux_sym_2962.aux_sym_6710 D} (a : complexEventuallyNhdsDef_25 D f y) : ContinuousWithinAt f D.X y :=
  (((aux_sym_9192 c h).1 a).continuousAt.comp_continuousWithinAt (c.aux_sym_5420.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem aux_decl_192 (aux_sym_1033 : F.auxDef_6035) {f : aux_sym_2962.aux_sym_6710 D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.aux_sym_3590 x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((aux_sym_1033 D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, aux_lem_29828⟩)
  have s : {x' ∈ D.aux_sym_179 ⊤ x | D.aux_sym_3590 x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem aux_lem_2054 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_1033 : F.auxDef_6035) (aux_sym_6979 : auxDef_4762) : algHomComplexEventuallyDef_2 := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((aux_sym_10665.P.aux_lem_15204.comp aux_sym_10665.P.aux_lem_28124).const_smul I).sub ((aux_sym_10665.P.aux_lem_15204.comp aux_sym_10665.P.aux_lem_28124).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => aux_decl_192 aux_sym_1033 (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (aux_sym_4323 K.toAuxStruct68 p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (aux_sym_10665.P.E D x' *ᵥ z) := fun z x' p => by
    rw [eq_of_complex_lem_596, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (aux_eq_lem_2050 (starRingEnd ℂ) _ _).symm
  have z := fun z => aux_sym_6979 _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.aux_sym_68 D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (aux_sym_9192 K.toAuxStruct68 m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : aux_sym_298.MvpolyMatrixNs34.AuxNs5896 ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (K.B.map star).mulVecLin u)
      ((((aux_sym_298.MvpolyMatrixNs34.AuxNs5896.const 1).add a).add (a.aux_sym_273.smul (2 : ℂ)⁻¹)).aux_sym_192 analyticAt_const).differentiableAt)
    ((((aux_lem_29810 K.toAuxStruct68 m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.aux_sym_68 D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 (K.bij.1 v p.2).1).a, ← mulVec_mulVec, eq_of_complex_lem_1003, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, aux_sym_2312 D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (aux_sym_9184.aux_sym_39 m (fun i => aux_sym_9184.mul m ⟨o i, rfl⟩ (aux_sym_9184.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (aux_sym_9184.aux_sym_256 m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (aux_sym_10665.P.aux_sym_5271 (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : aux_sym_2312 D W := aux_sym_4680 D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun u => by
    have i := aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 p
    have := z ((aux_sym_10665.P.E D x')⁻¹ *ᵥ D.aux_sym_68 x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      eq_of_complex_lem_1003, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231 x' W u).symm.trans this))
  rw [eq_zero_of_complex_lem_130 w ((aux_eq_lem_3627 _ _).trans (k' _ (aux_lem_13973 w))), zero_vecMul]

end aux_sym_6671.aux_sym_7961.P
