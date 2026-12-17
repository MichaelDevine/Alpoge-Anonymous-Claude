import Proofs.Matrix.MatrixFinrankSubmodule26
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq16
import Proofs.MvPolynomial.MvpolyMatrixFinrank40

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U
open aux_sym_6671 aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_6671.aux_sym_9538 Matrix

theorem aux_eq_lem_12098 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    aux_sym_5035 ((Equiv.sumComm _ _).trans e) y x = aux_sym_5035 e x y :=
  aux_eq_lem_13111 e (fun a => (aux_eq_lem_15578 y x (.inr a)).trans (aux_eq_lem_15578 x y (.inl a)).symm) fun a => (aux_eq_lem_15578 y x (.inl a)).trans (aux_eq_lem_15578 x y (.inr a)).symm
theorem aux_lem_29736 {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) : auxDef_688 ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := aux_sym_1815 ((Equiv.sumComm _ _).trans e) z
    rw [aux_lem_780, aux_eq_lem_1738, aux_eq_lem_2886, aux_eq_lem_12098, aux_eq_lem_12098, aux_eq_lem_12098, aux_eq_lem_15649 h], fun y x => by rw [aux_lem_780, aux_eq_lem_12098, aux_iff_lem_1557 h, and_comm],
    (aux_eq_lem_15168 h).trans (aux_eq_lem_12098 e _ _).symm⟩
theorem low (v : aux_sym_6649) : auxDef_9967 := fun D E j e C h V p k w m l => by
  have a' := aux_sym_862 v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := AuxNs3972.aux_sym_9569 D j
    have s := aux_lem_29736 (h₀.aux_sym_10405.2 h)
    have b := aux_sym_5190 v (aux_sym_4329 v.lv ((v.aux_sym_9982 E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → aux_sym_3583 D.n ℝ, aux_sym_3452 e q = aux_sym_5035 ((Equiv.sumComm _ _).trans ((AuxNs3972.aux_sym_13 e₀).trans e)) (aux_sym_3452 e₀ (Fin.tail q)) (q 0) :=
      fun q => (AuxNs3972.aux_eq_lem_11025 e₀ e q).trans (aux_eq_lem_12098 _ _ _).symm
    have z := (h.2.1 p).2 fun i => AuxNs383.aux_sym_5238.aux_subset_lem_65 w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.aux_lem_32166 z
    obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_sym_110 s v (aux_lem_18236 s v) a' b (aux_lem_29455 f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have aux_sym_5336 : E.sd _ = _ := (b.aux_sym_4565 _ _ (L.aux_lem_4423 f)).2.symm.trans ((congrArg _ g2).trans ((b.aux_sym_4565 _ _ (L.aux_lem_4423 g1)).2.trans (aux_eq_lem_15062 s g1)))
    have aux_sym_5555 : E₀.sd _ ≤ _ := aux_le_lem_9829 (aux_le_lem_7911 (aux_lem_18702 s g1))
    have aux_sym_3657 := l _ _ (aux_eq_lem_11792 s g1).1 aux_sym_8244
    obtain ⟨x1, aux_sym_9368⟩ := (aux_iff_lem_1557 s _ _).1 z
    have aux_sym_9236 := aux_le_lem_7911 (U := ((E₀.aux_decl_364 (aux_sym_3452 e₀ (Fin.tail p))).prod ⊤).map (linearMapDef_122 ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.aux_lem_32166 x1).2.1 _ u.1 _ u'.1, trivial⟩, (aux_eq_lem_15649 s _ _ _ _).symm⟩,
      L.aux_lem_33201.2 fun φ => ⟨(_, _), ⟨L.aux_lem_33201.1 (L.aux_lem_32166 x1).2.2 φ, trivial⟩, (eq_of_linear_map_lem_25 φ).symm⟩⟩
    have aux_sym_4183 := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (aux_lem_18236 s v γ).1 i
      obtain ⟨y, y', rfl⟩ := aux_sym_1815 ((Equiv.sumComm _ _).trans ((AuxNs3972.aux_sym_13 e₀).trans e)) y
      rw [aux_eq_lem_1239] at r
      exact ⟨α, i', y, ⟨((aux_iff_lem_1557 s _ _).1 o.1).1, L.aux_sym_2070.2 (fun a u => (aux_lem_3240.1 u).elim fun _ u => (aux_sym_9236 u).elim fun _ u =>
        ((aux_iff_lem_1301 _ _ _ _).1 u.2).1 ▸ u.1.1) (aux_iff_lem_412.2 ⟨_, (congrArg (· ∈ aux_sym_4713 _) (aux_eq_lem_2964 _ _ _ _)).mp o.2⟩)⟩, ((aux_iff_lem_1301 _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (aux_sym_4183.trans aux_sym_5555) aux_sym_3657).trans aux_sym_5336.ge)

end aux_sym_4729.U
