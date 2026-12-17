module
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.AuxNs6103.AuxNs377

theorem aux_lem_5733 : numberFieldPlaceFinsetDef_6 := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, aux_sym_1391⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := number_field_place_le_of_mvpoly_lem_2 C.r
  obtain ⟨aux_sym_9593, hLc⟩ := number_field_place_le_of_mvpoly_lem_2 fun q : Fin C.aux_sym_5798 × Fin N × Fin C.aux_sym_10853 => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m // P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m) ⊕ (Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m)) ⊕
      ((Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m × Fin P.n) ⊕ (Fin C.aux_sym_5798 × Fin C.aux_sym_10853 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.aux_sym_10671 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.aux_sym_5798 * C.aux_sym_10853 * Lr * aux_sym_9593 + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have aux_sym_5952 : ∀ t a l, P.aux_sym_10671 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.aux_sym_10671 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (aux_sym_63 z (hf i₀) hfi hi₀).2
  choose aux_sym_410 aux_sym_624 aux_sym_3576 hbF huF using fun w : FinitePlace F =>
    i_sup_prod_ne_zero_of_place_lem_2 P C z hx hxi hf aux_sym_5952 hu hui hy (R := C.den * (C.aux_sym_5798 * C.aux_sym_10853 * Lr * aux_sym_9593 + 1))
      (Dvd.intro _ rfl) w
  choose aux_sym_2576 aI h_step_13974 h_step_32617 using fun w : InfinitePlace F =>
    i_sup_prod_ne_zero_of_place_lem P C z hx hxi hf aux_sym_5952 hy (R := C.den * (C.aux_sym_5798 * C.aux_sym_10853 * Lr * aux_sym_9593 + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (aux_sym_63 z (aux_sym_5952 _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (aux_sym_63 z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(aux_sym_2576 w, aI w, l), h_step_13974 w l⟩, fun l w => e.symm ⟨(aux_sym_410 w, aux_sym_624 w, l), aux_sym_3576 w l⟩, ?_, ?_, ?_⟩
  · rw [← (aux_sym_10227 z P.x hx (P.g j₀)).2]
    exact (aux_sym_63 z (aux_sym_10227 z P.x hx (P.g j₀)).1 hgi aux_sym_1391).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using h_step_32617 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end aux_sym_5167.V.AuxNs6103
