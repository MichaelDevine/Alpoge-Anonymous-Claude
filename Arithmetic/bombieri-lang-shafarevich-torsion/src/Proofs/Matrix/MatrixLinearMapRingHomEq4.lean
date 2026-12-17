import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.NumberField.NumberFieldMod18
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.Matrix.MatrixLinearMapComplex10
import Proofs.Scheme.SchemeMvpolyPolyEq2
import Proofs.Scheme.SchemeMvpolyMatrixEq

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
  {j' : V (Fin g') →+ AuxStruct232 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {π' : aux_sym_9092 (Fin g') →+ AuxNs372.AuxStruct92 B}

theorem eq_of_complex_lem_981 {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : AuxStruct232 A e} (h : IsOfFinAddOrder Q) :
    aux_sym_4629 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := eq_of_ring_hom_alg_hom_lem_50 (aux_lem_16877 aux_sym_1701.aux_sym_199) rfl m₀.ne' q
  exact aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext k) _ _ rfl P

theorem aux_sym_1065.tor (h : aux_sym_1065 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ aux_sym_5109 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem aux_sym_1065.aux_sym_9681 (h : aux_sym_1065 A Ω j) {c : ℂ} {θ : aux_sym_9092 (Fin g) → aux_sym_4014} (m : aux_sym_6412 e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : aux_sym_4629 A (fun z _ => k z) (j a) = j a') :
    aux_sym_4191.complexDef_566 (σ ∘ aux_sym_7047 4 Ω (aux_sym_5201 Ω a)) (aux_sym_7047 4 Ω (aux_sym_5201 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, aux_sym_4982⟩ := ring_hom_complex_iff_lem_7 s
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨q, hq⟩ := h.aux_decl_295 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (aux_sym_317 4 Ω b i)) ≠ 0 := (of_complex_lem_663 (aux_lem_33308 s) σ).ne
  have key : ∀ i l, q (P a') i * aux_sym_7047 4 Ω (P a') l = q (P a') l * aux_sym_7047 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (aux_sym_4982.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (aux_lem_20540 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := AuxNs4764.aux_eq_lem_13947 r
    obtain ⟨n, n1, aux_sym_6544⟩ := AuxNs4764.aux_lem_29426 b
    obtain ⟨d, hd⟩ := w _ _ (eq_of_complex_lem_981 k (h.tor n1 (aux_iff_lem_1845.2 aux_sym_6544))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, aux_sym_317 4 Ω (aux_sym_152 b) i = c * e (aux_sym_10744 4 ε θ b i) := fun i => by
      rw [← aux_sym_4814.aux_eq_lem_11672, aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, m.ex, m.aux_sym_5344, mul_left_comm]
    have v' := s.aux_eq_lem_3278 4 (aux_sym_152 b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ aux_sym_6445.aux_ne_zero_lem_866 _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (aux_sym_4982.ne (P a'))
  replace hl : aux_sym_7047 4 Ω (P a') l ≠ 0 := hl
  have v' := s.aux_eq_lem_3278 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ aux_sym_6445.aux_ne_zero_lem_866 _)
  have E : σ ∘ aux_sym_7047 4 Ω (aux_sym_5201 Ω a) =
      (d * q (P a') l / (σ x * aux_sym_7047 4 Ω (P a') l)) • aux_sym_7047 4 Ω (aux_sym_5201 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination aux_sym_7047 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => aux_sym_4982.ne (aux_sym_5201 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem aux_sym_1065.aux_decl_23 (h : aux_sym_1065 A Ω j) (h' : aux_sym_1065 B Ω' j') {c : ℂ} {θ : aux_sym_9092 (Fin g') → aux_sym_4014} (m : aux_sym_6412 e Ω' c ε θ)
    {f : AuxStruct232 A e →+ AuxStruct232 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', aux_sym_5201 Ω' a' = N *ᵥ aux_sym_5201 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (aux_sym_4629 A (fun z _ => k z) Q) = aux_sym_4629 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_step_43083, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  obtain ⟨P', hP'⟩ := h'.sg.aux_lem_29120
  obtain ⟨Λ, l1, aux_sym_4982⟩ := ring_hom_complex_iff_lem_7 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : aux_sym_3715.AuxNs3923.AuxNs79 p (aux_sym_7047 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, aux_sym_4982.diff, aux_sym_4982.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, ne_zero_of_complex_lem_52 aux_sym_4982 e, e⟩⟩
      (aux_sym_4982.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, aux_sym_4982.aux_sym_8220,
    aux_sym_4982.aux_sym_1588.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have aux_sym_874 : ∀ a, p (P' a) = 0 ↔ a ∈ aux_sym_5109 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : AuxStruct232 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.aux_sym_1139)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (aux_sym_874 a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have aux_sym_8706 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.aux_sym_1139 R
    rw [← map_nsmul, hn a ((aux_sym_874 a).1 ((hκ a).symm.trans z))]
  have aux_sym_3011 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.aux_sym_1139 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (aux_sym_4629 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv aux_sym_3011)
      ⟨κ.comp (aux_sym_4629 B fun z _ => k z), fun R z => (congrArg κ (eq_of_complex_lem_981 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, aux_sym_8706 R z⟩))).trans z⟩⟩
  have sp := (aux_lem_14224 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_step_43083.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := aux_sym_4831.matrix_complex_eq_of_submodule_lem hu sp em em kf (ring_hom_alg_hom_eq_lem_28 fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.aux_sym_1139 (aux_sym_4629 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.aux_sym_9681 m k q.symm
    obtain ⟨y, aux_sym_3129, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 aux_sym_3129, by rw [e1, e2, smul_smul]⟩
  have z := aux_sym_4831.aux_lem_11381 sp em.aux_sym_2866 (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (eq_of_complex_lem_981 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, eq_of_complex_lem_981 k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.aux_sym_1139 Q
  obtain ⟨x, hx⟩ := hu.surj (aux_sym_4629 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := aux_sym_8706 _ this
  simp only [smul_sub, ← map_nsmul, J.aux_eq_lem_15454 n0] at this
  exact (sub_eq_zero.1 this).symm

end aux_sym_4240.aux_sym_7528

end
