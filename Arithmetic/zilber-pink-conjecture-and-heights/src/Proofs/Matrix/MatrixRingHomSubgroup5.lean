import Proofs.Matrix.MatrixLinearMapRingHomIff3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Module aux_sym_6671.L
variable {D : AuxStruct54} (T : AuxNs3698 D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : aux_sym_3583 D.n ℝ} {u u' : ℕ → aux_sym_5046 D.n ℤ} {N : ℕ}

theorem aux_lem_21845 {n : ℕ} {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 N (A * B) 1) : aux_sym_2711 N (B * A) 1 := by
  rw [aux_lem_1067, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem aux_sym_3653 {n : ℕ} (γ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by
  rw [aux_sym_47, aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 γ).2, one_mulVec]
theorem aux_sym_10111 {M : ℕ} (d : N ∣ M) : D.aux_sym_5807 M ≤ D.aux_sym_5807 N := Subgroup.closure_mono fun _ h => ⟨h.1, aux_sym_9260 d h.2⟩
namespace AuxNs3698
theorem one' (h : y ∈ D.X) {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 3) : T.AuxNs1714 (.refl ℂ) y (aux_sym_47 γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => aux_sym_6933⟩
theorem aux_sym_9941 (p : 0 < N) (e : aux_sym_2711 N (u N * u' N) 1) (h : T.aux_sym_2561 σ u N x x') : T.aux_sym_2561 σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := aux_sym_6724 (aux_sym_6933 (A := v' N)) (aux_lem_30736 (aux_sym_6724 c aux_sym_6933) e)
  have b := aux_sym_6724 (c' N p) (aux_sym_6933 (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', aux_lem_30736 (aux_lem_4726 a) b⟩
theorem aux_sym_192 (m : T.AuxNs1714 σ y y' u) {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 3) (m' : T.AuxNs1714 σ (aux_sym_47 γ y) z u') :
    ∃ β ∈ D.aux_sym_5807 3, z = aux_sym_47 β y' ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => aux_lem_30736 ?_ (aux_sym_6724 (f N p) aux_sym_6933)⟩
  have := aux_sym_6724 (aux_sym_6933 (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact aux_lem_4726 this
theorem aux_mem_lem_869 (p : 0 < N) (d : 3 ∣ N) (e : aux_sym_2711 N (u N * u' N) 1) (h : T.aux_sym_2561 σ u N x x') (h' : T.aux_sym_2561 σ u N z z')
    (o : z ∈ aux_sym_1032 (D.aux_sym_5807 N) {x}) : z' ∈ aux_sym_1032 (D.aux_sym_5807 N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.aux_sym_192 m (aux_sym_10111 d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((aux_lem_8125 D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := aux_sym_6724 (aux_lem_30736 (aux_lem_4726 (aux_lem_30736 (f N p) (aux_sym_6724 aux_sym_6933 c))) (aux_sym_6724 c' (((aux_lem_8125 D N).1 γ).1 g).2))
    (aux_sym_6933 (A := u' N))
  have a' := aux_sym_6724 (aux_sym_6933 (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact aux_lem_30736 (aux_lem_4726 a') (aux_lem_30736 a e)
end AuxNs3698

theorem aux_lem_419 : aux_sym_67 := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, aux_lem_21845 (c N p)⟩⟩, m', fun N p x x' => ⟨T.aux_sym_9941 p (aux_lem_21845 (c N p)), T.aux_sym_9941 p (c N p)⟩⟩,
    fun γ g _ _ => T.aux_sym_192 m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.aux_mem_lem_869 p d (aux_lem_21845 (c M p)) h h',
        T.aux_mem_lem_869 p d (c M p) (T.aux_sym_9941 p (aux_lem_21845 (c M p)) h) (T.aux_sym_9941 p (aux_lem_21845 (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [aux_sym_3653] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, aux_lem_30736 ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (aux_lem_30736 (aux_sym_9260 e b) (aux_lem_4726 (w.2.2.2.1 N M p e)))⟩

end aux_sym_6671.aux_sym_2902
