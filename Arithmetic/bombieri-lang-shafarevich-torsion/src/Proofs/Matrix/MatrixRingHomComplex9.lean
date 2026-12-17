import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixComplexExpEq7
import Proofs.Submodule.SubmoduleComplexDistEq
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq7
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open aux_sym_2950.T AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 aux_sym_9917 Matrix

theorem AuxNs2061.aux_sym_4982 {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : aux_sym_5356 (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : aux_sym_5356 (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.aux_sym_1588, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.aux_sym_8220 z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem AuxNs2061.aux_decl_369 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : aux_sym_4990 W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (aux_sym_822 v.1 ⬝ᵥ aux_sym_5201 W v)) * r (aux_sym_5201 W v))
    (aux_sym_7689 : ∀ l v, R (v + aux_sym_5846 l) = ex ((4 : ℕ) ^ 2 * sym v (aux_sym_5846 l)) * R v) : ∃ γ : aux_sym_6119 (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ aux_sym_317 4 W v := by
  obtain ⟨π, hπ⟩ := s.aux_lem_29120
  have aux_sym_9620 : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.aux_decl_369 (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : aux_sym_5201 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • aux_sym_5201 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : aux_sym_822 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • aux_sym_822 a.1 := funext fun i => by simp [aux_sym_822]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ aux_sym_9620, aux_sym_7689, ← mul_assoc, ← aux_lem_32162, aux_eq_lem_6377, aux_eq_lem_6377, aux_eq_lem_2536 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, aux_eq_lem_5043, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ aux_sym_9620, Finset.sum_apply] at this
  exact this

theorem aux_sym_1283 : aux_sym_3085.auxDef_3631 := by
  intro h e W c₀ ε θ aux_sym_5355 T _ x τ ρ aux_sym_8060
  have s := aux_sym_5355.sg
  obtain ⟨H, hH, k⟩ := MatrixComplexNs14.aux_sym_7531 s.1 s.2
  replace k (a b) : (aux_sym_106 H (aux_sym_5201 W a) (aux_sym_5201 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, aux_sym_2110⟩ := MvpolyMatrixNs57.aux_sym_5811 s hH k
  obtain ⟨Λ, hΛ, t⟩ := ring_hom_complex_iff_lem_7 s
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  have aux_sym_6786 : ∀ z, ∃ a, aux_sym_5201 W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (aux_sym_5201 W a)) • aux_sym_7047 4 W (aux_sym_5201 W a) =
      Complex.exp (Real.pi / 2 * aux_sym_106 H (aux_sym_5201 W a) (aux_sym_5201 W a)) • aux_sym_317 4 W a := by
    rw [aux_sym_2110, MatrixComplexNs14.aux_decl_150, s.aux_eq_lem_3278, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (aux_sym_5201 W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (aux_sym_5109 h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (aux_sym_5201 W a) : V (Fin h)) : V (Fin h) ⧸ aux_sym_5109 h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : aux_sym_5201 W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • aux_sym_7047 4 W z, ⟨⟨AuxNs2061.aux_decl_422 P Λ fun a => ?_,
    ⟨Fintype.card (aux_sym_6119 (Fin h) 4), Λ, _, le_rfl, AuxNs2061.aux_sym_4982 t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F aux_sym_5884 hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans aux_sym_4814.aux_sym_9014
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := aux_sym_6786 z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact aux_sym_8060.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := aux_sym_6786 z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := MvpolyMatrixNs57.aux_sym_9014 m
    obtain ⟨q, rfl⟩ := AuxNs2061.aux_sym_138 n0 hl
    exact ⟨τ q, (hu _ _).2 (aux_sym_8060.tor q)⟩
  · obtain ⟨b, rfl⟩ := aux_sym_6786 l
    obtain ⟨l', rfl⟩ := MvpolyMatrixNs57.aux_sym_9014 ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := aux_sym_6786 z
    beta_reduce
    rw [v a, ← aux_eq_lem_8190, v, s.aux_eq_lem_8871 (by decide), aux_eq_lem_8190, MvpolyMatrixNs57.eq_of_complex_lem_586, MvpolyMatrixNs57.complex_eq_lem_631 hH (aux_sym_5201 W a) (aux_sym_5201 W (aux_sym_5846 l')),
      smul_smul, smul_smul, ex, MatrixComplexNs14.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := aux_sym_6786 z
    obtain ⟨c, hc⟩ := aux_sym_8060.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := aux_sym_6786 z
    exact (aux_sym_8060.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := AuxNs2061.aux_decl_369 s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul aux_sym_5884)
      (R := fun a => (Complex.exp (Real.pi / 2 * aux_sym_106 H (aux_sym_5201 W a) (aux_sym_5201 W a)))⁻¹ * F (aux_sym_5201 W a))
      (fun a => by
        beta_reduce
        rw [aux_sym_2110, MatrixComplexNs14.aux_decl_150]
        exact (AuxNs2061.aux_sym_7668 _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [aux_eq_lem_8190, hF _ ((hΛ _).2 (aux_sym_4814.aux_sym_9014.2 ⟨l, rfl⟩)), MvpolyMatrixNs57.eq_of_complex_lem_586, MvpolyMatrixNs57.complex_eq_lem_631 hH (aux_sym_5201 W a) (aux_sym_5201 W (aux_sym_5846 l))]
        exact AuxNs2061.aux_sym_299 _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (MatrixComplexNs14.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := aux_sym_6786 z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end aux_sym_3085.P
