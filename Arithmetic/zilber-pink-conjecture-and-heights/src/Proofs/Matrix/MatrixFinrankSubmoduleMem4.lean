import Proofs.Matrix.MatrixTraceSubmodule18
import Proofs.Matrix.MatrixDetSubmodule10
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.MatrixFinrankNs3
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 aux_sym_6671.L
open aux_sym_6671.N.MatrixTraceNs9 (aux_sym_833 sum_eq_lem_858 eq_of_complex_lem_381 G aux_sym_478 aux_lem_6033 tendsto_nhds_lem_18 aux_lem_22736 complex_deriv_eq_lem_29 of_complex_lem_183 sum_eq_of_complex_lem)
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x₀ x y : aux_sym_3583 D.n ℝ} {Q : aux_sym_5046 D.n ℝ}

theorem aux_sym_8541 (h : D.aux_sym_5787 U x₀) : ∀ z ∈ aux_sym_4713 U, ad D.L ℝ x₀ *ᵥ z ∈ aux_sym_4713 U := fun _ hz =>
  (aux_lem_31391 (W := (aux_sym_4713 U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem aux_sym_1292 (h : D.aux_sym_5787 U x₀) {s : aux_sym_3583 D.n ℝ} (hs : s ∈ aux_sym_4713 U) : ∀ z ∈ aux_sym_4713 U, ad D.L ℝ s *ᵥ z ∈ aux_sym_4713 U := fun _ hz =>
  (aux_lem_31391 (W := (aux_sym_4713 U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ aux_sym_8218 u ∈ aux_sym_4713 U
    rw [aux_eq_lem_10312]
    exact neg_mem ((aux_lem_31391 (W := (aux_sym_4713 U).comap (ad D.L ℝ (aux_sym_8218 u)).mulVecLin)).2 (fun v aux_sym_6589 =>
      show ad D.L ℝ (aux_sym_8218 u) *ᵥ aux_sym_8218 v ∈ aux_sym_4713 U from aux_eq_lem_7051 (L := D.L) u v ▸ aux_sym_7515 (h.2.1 u hu v aux_sym_6589)) hs)) hz
theorem aux_sym_3800 {z : aux_sym_3583 D.n ℝ} (h : z ∈ aux_sym_4713 U) : aux_sym_135 z ∈ aux_sym_13 U :=
  aux_lem_3956.2 fun φ => aux_lem_33201.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.aux_sym_5787 U x₀) : ∃ Q : aux_sym_5046 D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ aux_sym_4713 U) ∧
    ∀ s, (∀ z ∈ aux_sym_4713 U, ad D.L ℝ s *ᵥ z ∈ aux_sym_4713 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ aux_sym_4713 U, z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (aux_sym_4713 U) W → IsCompl (aux_sym_4713 U) W) :=
    ⟨(toBilin' (aux_sym_9261 D.L ℝ)).orthogonal (aux_sym_4713 U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', aux_eq_lem_3627, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ aux_sym_4713 U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (MatrixDetNs5.aux_lem_8533 h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, aux_eq_lem_3627, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (aux_sym_8541 h _ (aux_sym_8541 h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b aux_sym_8407 e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ aux_sym_4713 U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (aux_sym_8407 i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((aux_eq_lem_8861 s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem aux_decl_411 {s : aux_sym_3583 D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.aux_sym_905 s) := by
  rw [aux_sym_905, complex_eq_lem_106]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def AuxStruct77 (Q : aux_sym_5046 D.n ℝ) (x : aux_sym_3583 D.n ℝ) (g : aux_sym_5046 D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ aux_sym_135 x = Q.map ofReal *ᵥ aux_sym_135 x
theorem AuxStruct77.mul {g g' : aux_sym_5046 D.n ℂ} (h : AuxStruct77 Q x g) (h' : AuxStruct77 Q x g') : AuxStruct77 Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem of_complex_lem_186 (h : D.aux_sym_5787 U x₀) (aux_sym_1323 : ∀ z, Q *ᵥ z = 0 ↔ z ∈ aux_sym_4713 U)
    (aux_sym_1492 : ∀ s, (∀ z ∈ aux_sym_4713 U, ad D.L ℝ s *ᵥ z ∈ aux_sym_4713 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.aux_sym_905 x)) {Z : aux_sym_3583 D.n ℂ} (aux_sym_5944 : Z ∈ aux_sym_13 U) : AuxStruct77 Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction aux_sym_5944 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨aux_decl_411 (aux_sym_1492 _ (aux_sym_1292 h (aux_sym_7515 hu))), (eq_of_matrix_lem_759 _ _).symm.trans (by
        rw [(aux_sym_1323 _).2 (aux_sym_7515 hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [aux_eq_zero_lem_1359]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [aux_sym_5935]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [aux_sym_8511]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ aux_sym_135 x = 0 := by
    rw [aux_eq_lem_10312, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (aux_sym_135 x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem aux_eq_lem_11471 (h : x ∈ D.X) : D.aux_sym_905 x * D.aux_sym_68 x = I • D.aux_sym_68 x ∧ D.aux_sym_68 x * D.aux_sym_905 x = I • D.aux_sym_68 x := by
  have h3 : D.aux_sym_905 x ^ 3 = -D.aux_sym_905 x := MatrixDetNs5.aux_sym_8728 h
  have c : Commute (D.aux_sym_905 x) (D.aux_sym_68 x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, aux_sym_68]
  generalize D.aux_sym_905 x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem aux_sym_4038 (aux_sym_1524 : auxDef_11238) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.aux_sym_905 x)) {g : aux_sym_5046 D.n ℂ} (h1 : AuxNs120 D g)
    (h2 : AuxStruct77 Q x g) (t : complexDef_122 D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.AuxNs5301 (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.aux_sym_68 x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := MatrixDetNs5.aux_eq_lem_10830 (MatrixDetNs5.aux_sym_8728 hx)
    have b' : D.aux_sym_68 x * D.aux_sym_68 x = D.aux_sym_68 x := MatrixDetNs5.aux_eq_lem_2499 (aux_eq_lem_11471 hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((aux_sym_1524 D).2.2 y t.1).2.2.1 Q (((((aux_sym_1524 D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.aux_sym_905 y *ᵥ (aux_sym_135 y - g *ᵥ aux_sym_135 x) = I • (aux_sym_135 y - g *ᵥ aux_sym_135 x) := by
    rw [← t.2, mulVec_mulVec, (aux_eq_lem_11471 t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (aux_sym_135 y - g *ᵥ aux_sym_135 x) = aux_sym_135 (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, eq_of_matrix_lem_759]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, aux_decl_411 c, ← mulVec_mulVec, mulVec_smul, e1, aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [aux_sym_135] using (congrArg im (congrFun e i)).symm

theorem aux_sym_292 (a : D.AuxNs3719) (h : x ∈ D.X) (V : Submodule ℂ (aux_sym_3583 D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ aux_sym_833 a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → aux_sym_3583 D.n ℂ) (l : aux_sym_3583 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ aux_sym_833 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ aux_sym_833 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ aux_sym_833 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have aux_sym_5270 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (MatrixTraceNs9.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective aux_sym_5270
  have aux_sym_6786 : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 aux_sym_5270)
  rw [aux_sym_6786, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := aux_sym_6786.ge m
  obtain ⟨p', rfl⟩ := aux_sym_6786.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem aux_sym_8191 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (aux_sym_1032 : auxDef_13518) (aux_sym_10256 : F.aux_sym_3740) : aux_sym_10665.complexEventuallyNhdsDef_4 := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := aux_sym_10256 D U x₀ hn
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := proj hn
  have aux_sym_7014 : ∀ z, aux_sym_833 a ℂ z ∈ aux_sym_13 U := fun z => sum_eq_lem_858 a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]⟩)
  have aux_sym_619 : ∀ Z ∈ aux_sym_13 U, D.aux_sym_905 x₀ *ᵥ Z ∈ aux_sym_13 U := fun Z aux_sym_5944 =>
    (Submodule.span_le (p := (aux_sym_13 U).comap (D.aux_sym_905 x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (aux_sym_135 x₀) *ᵥ aux_sym_135 (aux_sym_8218 u) ∈ aux_sym_13 U
      rw [complex_eq_lem_106, ← eq_of_matrix_lem_759]
      exact aux_sym_3800 (hn.2.2 u hu)) aux_sym_5944
  obtain ⟨k, ξ, l, hk, h_step_26704, hl, aux_sym_3428⟩ := aux_sym_292 a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (aux_sym_619 _ (aux_sym_7014 z))) (aux_sym_619 _ (aux_sym_619 _ (aux_sym_7014 z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (h_step_26704 i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from MatrixDetNs5.aux_eq_lem_10830 (MatrixDetNs5.aux_sym_8728 h)]
  have c0 := aux_decl_411 (aux_sym_1492 _ (aux_sym_8541 hn))
  refine ⟨k, ξ, hk.trans s2, h_step_26704, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := aux_decl_411 (aux_sym_1492 x fun u hu => by
      rw [← sub_add_cancel x x₀, aux_sym_5935, add_mulVec]
      exact add_mem (aux_sym_1292 hn hx.2 u hu) (aux_sym_8541 hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((aux_sym_1323 _).1 (aux_sym_4038 aux_sym_1524 hx.1 c (of_complex_lem_183 a aux_sym_1524 z)
      (of_complex_lem_186 hn aux_sym_1323 aux_sym_1492 c (eq_of_complex_lem_381 a z ▸ aux_sym_7014 z)) t)) hx.2
  obtain ⟨Φ, aux_sym_1240, aux_sym_10781, aux_sym_3847⟩ := aux_sym_1032 D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (aux_sym_1524 D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, complexDef_122 D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_nhds_lem_18 a ξ).eventually (aux_sym_3847 _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (aux_lem_22736 a aux_sym_1524 h hξ p)
      ⟨y, e'⟩
  rw [← aux_sym_478 a ξ] at aux_sym_1240 aux_sym_10781
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (aux_sym_1240.hasStrictFDerivAt.comp 0 (aux_lem_6033 a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := aux_sym_6047 D.n) (G a ξ) 0 p)) = p
    rw [complex_deriv_eq_lem_29, aux_sym_10781 _ rfl, mulVec_add, sum_eq_of_complex_lem hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [aux_sym_478] at t
  rw [(c _ _ MatrixDetNs5.aux_lem_2885 (MatrixDetNs5.aux_lem_778 h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.aux_sym_179 U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.aux_sym_179 U x₀ := ⟨t.1, (aux_sym_1323 _).1 (aux_sym_4038 aux_sym_1524 h c0 (aux_lem_22736 a aux_sym_1524 h hξ p) ((of_complex_lem_186 hn aux_sym_1323 aux_sym_1492 c0
    (eq_of_complex_lem_381 a p.1 ▸ aux_sym_7014 p.1)).mul (of_complex_lem_186 hn aux_sym_1323 aux_sym_1492 c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (h_step_26704 i).1))) t)⟩
  have := aux_sym_3428 ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((aux_sym_1524 D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end aux_sym_6671.N.MatrixFinrankNs3
