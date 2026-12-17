import Proofs.General.AuxLemmas1024
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation78

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs4492.Y
open MvPolynomial IntermediateField Set GT aux_sym_9017 Module NumberField aux_sym_5167.AuxNs228
theorem le_of_number_field_finrank_lem_6 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (sub : auxDef_6731) (V : AuxNs6091.auxDef_5693) {G : ℕ → ℕ} (mono : Monotone G) (Lv : aux_sym_5167.AuxNs4873.LevelWithInternal G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (aux_sym_7326 : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, aux_sym_1217.aux_sym_7037.aux_sym_9536 g (x ∘ T) (x b)) (gt : auxDef_13048 ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (aux_sym_4711 : (discr F).natAbs ≤ g) (sp : aux_sym_10583.aux_sym_407 ℚ x ≤ aux_sym_10583.aux_sym_407 ℚ y) :
    aux_sym_1217.aux_sym_7037.aux_sym_6190 (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have aux_sym_9297 : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (aux_sym_9297.trans aux_sym_7326) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, aux_sym_4243, f, r, ind⟩ := aux_lem_8141 aux_sym_7649 sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := aux_lem_9074 aux_sym_4243
  let X : AuxNs2966 M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact aux_sym_4243.dual i j }
  have size : X.AuxNs32 (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact aux_lem_8371 (aux_lem_27859 (x ∘ T)) (by omega)
    · exact aux_lem_8371 (sz b) (by omega)
  have sec : ∀ i, X.AuxNs6166 (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b aux_sym_3308 _ _ => by
    obtain ⟨-, aux_sym_4826, w, -, h⟩ := aux_sym_3308
    obtain ⟨u, p, q, c⟩ := aux_ne_zero_lem_828 (r i).2 (r i).1 m0 (of_mvpoly_aeval_lem_15 aux_sym_1466 gt.1 (r := n - 1) w tb (by omega) aux_sym_4826 h)
    have e : X.aux_sym_219 u = aux_sym_10583.auxDef_7729 D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : aux_decl_297 (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold aux_sym_5167.AuxNs228.aux_decl_297
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine aux_sym_403 fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, aux_lem_5066 _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (aux_sym_8476 y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((aux_sym_8476 x P).trans e))))).imp (fun h => ?_) fun h i => aux_le_lem_10215 aux_sym_4711 ((aux_sym_2116 y i).trans (h.trans ?_))
  · exact aux_lem_8371 (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem aux_lem_29013 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (sub : aux_sym_9017.auxDef_6731) : AuxNs2186.Y.auxDef_4818 := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ aux_sym_7326 _ x T top tb sz gt F _ _ y dg aux_sym_4711 sp =>
    le_of_number_field_finrank_lem_6 aux_sym_7649 aux_sym_1466 sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl aux_sym_7326 x T top tb sz gt F y dg aux_sym_4711 sp⟩
end AuxNs2186.AuxNs4492.Y
