import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Matrix.MatrixDetLinearMapLe9
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs6154
open aux_sym_6671 Matrix aux_sym_4729.AuxNs924
open aux_sym_4729.K (aux_sym_6872 aux_sym_2733 aux_sym_8737 aux_sym_10488 aux_sym_5)
open aux_sym_6671.LT.M (aux_sym_96 aux_sym_9407 complex_finset_iff_lem aux_eq_lem_4576 sum_eq_lem_186)
variable {F G : Sc} {R n r : ℕ} {L : MatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_sym_7314 (g : AuxStruct114 F) {β : Type} [AuxNs165 ℂ β] {S : Unit × β → Prop} (b : aux_sym_6058 R) (c : aux_decl_368 ℂ β ≤ R ∧ aux_sym_7604 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ auxDef_6426 ℂ (F R) y :=
  have z : ∀ R, aux_decl_368 ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.AuxNs366.aux_lem_6471 Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => aux_sym_8505 (K.AuxNs366.aux_sym_8548.1 Unit β _ (AuxNs4961.aux_sym_7269 b) (z _) (AuxNs4961.aux_sym_151 c.1) () y (fun j => j.elim) q j) (AuxNs4961.aux_eq_lem_6854.le.trans (aux_sym_5572 (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem matrix_complex_eq_zero_of_card_lem (g : AuxStruct114 F) (s : aux_sym_9112 R L) (c : Fintype.card ι ≤ R) {e f : Fin r → aux_sym_3583 n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, aux_sym_8288 R (e i) ∧ aux_sym_8288 R (f i)) (h' : ∀ i, aux_sym_10453 R (X i) ∧ aux_sym_10453 R (Y i)) :
    aux_decl_368 ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ aux_sym_7604 (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : aux_sym_3583 n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : aux_sym_3583 n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.AuxNs366.aux_lem_10622.aux_sym_6872 g b
  have : aux_sym_2733 (aux_sym_6872 g b) n 0 := ⟨s.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, aux_sym_8737 ℂ (aux_sym_6872 g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => aux_lem_17504 (s.2.2 k y.1 y.2.1) (aux_sym_6691 b)⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_6872 g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_6872 g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_6872 g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_6872 g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨aux_sym_5 (aux_sym_6872 g b) _ 30, aux_sym_10488 (aux_sym_6872 g b) 30⟩
omit [DecidableEq ι] in
theorem complex_le_of_card_lem_5 (g : AuxStruct114 F) (b : aux_sym_6058 R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : aux_sym_8288 R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    aux_decl_368 ℂ (ι → ℂ) ≤ F^[30] R ∧ aux_sym_7604 (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.AuxNs366.aux_lem_10622.aux_sym_6872 g b
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_6872 g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨aux_sym_5 (aux_sym_6872 g b) _ 30, aux_sym_10488 (aux_sym_6872 g b) 30⟩
end
theorem aux_sym_5381 (h : aux_sym_10637 F G) (pj : aux_sym_8800 F) : aux_sym_10158 G := fun D E r A P R s cm sp aux_sym_1303 => by
  have g := h.1
  have sl := (aux_iff_lem_965.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, aux_sym_1771, Q, val, z, hh⟩ := complex_finset_iff_lem P D.mem cm aux_sym_1303
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (aux_sym_1771.trans ((AuxNs4961.aux_sym_9569 (j := 0) s.1 (aux_sym_6691 s.1) (r1.trans sl.2.1)).trans (aux_sym_5572 (F := F) g R)))
  have em : ∀ i, aux_sym_10453 (F R) (aux_sym_9407 t i) := fun i p q => by
    rw [aux_sym_9407, of_apply]; split_ifs; exacts [aux_lem_14744 (aux_sym_8675 (F := F) g s.1), aux_sym_738 (aux_sym_6691 (aux_sym_8675 (F := F) g s.1))]
  obtain ⟨X, ⟨x1, aux_sym_9368, aux_sym_9616⟩, aux_sym_647⟩ := aux_sym_7314 g (aux_sym_3013 g s.1 31) (matrix_complex_eq_zero_of_card_lem g (sl.mono (aux_sym_4613 (F := F) g R)) c (Y := fun i => (aux_sym_9407 t i)ᵀ) (sp.mono (aux_sym_4613 (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← sum_eq_lem_186 Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_7314 g (aux_sym_3013 g s.1 32) (complex_le_of_card_lem_5 g (aux_sym_3013 g s.1 2) (c.trans (aux_sym_4613 (F := F) g _)) (a := fun i => -P.c i)
    (fun i => aux_lem_2588 (F := F) g (aux_sym_8675 (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.aux_sym_333 R 1), fun m => (hh y).1 aux_sym_2778 ▸ aux_sym_8505 (y2 (m, ())) ((u 32).trans_le (h.aux_sym_333 R 33)), fun k p q => ?_⟩
  rw [← aux_eq_lem_4576 P D.mem cm (ρ := Fintype.linearCombination ℂ X) aux_sym_9368 Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (aux_sym_9616 x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact aux_sym_8505 (aux_sym_647 (k, p, q, ())) ((u 31).trans_le (h.aux_sym_333 R 32))

end aux_sym_4729.aux_sym_5021.AuxNs6154
