import Proofs.MvPolynomial.MvpolyPolyRingHomLe13

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4729.AuxNs2420
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H aux_sym_6671.H.AuxNs6496
open aux_sym_3620 hiding aux_sym_2248
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800 aux_sym_5629 mvpoly_aeval_eq_lem_44 mem_of_mvpoly_lem_2
attribute [local irreducible] aux_sym_3620.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : aux_sym_4464 T →+* ℂ} {S : Fin m → ℂ}

theorem aux_sym_5441 {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem aux_sym_4482 (hX : aux_sym_3620.aux_sym_6058 X) : (X + 1) * X ≤ E 1 X := aux_decl_150 hX
theorem intermediate_field_finrank_le_lem_2 (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    aux_sym_377 T (N * ξ i) ≤ Module.finrank (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := intermediate_field_lem_11 (K := AuxNs187 T) ξ
  have q := IntermediateField.subset_adjoin (AuxNs187 T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (AuxNs187 T) (Set.range ξ) = F at *
  exact aux_sym_5441 (K := AuxNs187 T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem aux_lem_12119 (hX : aux_sym_3620.aux_sym_6058 X) (M : AuxNs400 S X Z T ξ ev N) (i : Fin m) : aux_sym_10453 T (N * ξ i) (E 1 X) :=
  aux_sym_10453.mono (aux_lem_5333 (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (intermediate_field_finrank_le_lem_2 M.basis i) M.rank)) (aux_sym_4482 hX)
theorem mvpoly_aeval_eq_lem_25 (M : AuxNs400 S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, aux_sym_787.AuxNs30 f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, aux_lem_27216 _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem aux_le_lem_7754 {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (aux_le_lem_7464 1 h).trans ((aux_eq_lem_9873 _ _ _).trans_le (aux_le_lem_9176 ?_ _))
  rw [mul_add_one]; omega
theorem aux_eq_zero_lem_554 {k : ℕ} (hX : aux_sym_3620.aux_sym_6058 X) (M : AuxNs400 S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : aux_sym_10453 T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  aux_lem_22422 ((hX.E 1).E i) (aux_lem_28818 M.indep (by rw [aux_eq_lem_9873, aux_eq_lem_9873]; exact aux_le_lem_9176 (by omega) _)) a h
theorem eq_of_mvpoly_complex_lem_10 {s : κ → ℂ} {ξ : κ → L} (hX : aux_sym_3620.aux_sym_6058 X) (hT : IsTranscendenceBasis ℚ T) (aux_sym_3759 : 0 < N) (aux_sym_10678 : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, aux_sym_10453 T (N * ξ i) X) (aux_sym_5331 : ∀ i, ∃ f : MvPolynomial κ ℤ, aux_sym_787.AuxNs30 f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, aux_sym_10453 T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, aux_sym_10453 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ AuxNs4035 s G pt X Z := by
  obtain ⟨j, hj⟩ := aux_sym_6622 hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (aux_sym_1037 ξ).range := fun i => let ⟨f, _, b⟩ := aux_sym_5331 i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, aux_sym_10453 ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := aux_sym_5331 i
    rw [← b]; exact aeval_lem_75 hX a
  have rel : ∀ f : MvPolynomial κ ℤ, aux_sym_787.AuxNs30 f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    aux_sym_110 hX (fun a h => g' a (((h.up 1).up 1).up 1)) c aux_sym_3759 aux_sym_10678 int
  have alg : ∀ P : MvPolynomial κ ℂ, AuxNs30 X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    aux_sym_8739 hX c aux_sym_3759 aux_sym_10678 int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, aux_sym_3759, fun i => (int i).aux_decl_318, p1⟩, ev, rfl, ⟨r1, aux_sym_10678⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem aux_sym_10411 : auxDef_3883 := by
  intro κ _ s k R hR c
  replace hR : aux_sym_3620.aux_sym_6058 R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, aux_sym_5985, h_step_14187, aux_sym_10361, M⟩ := ring_hom_complex_le_lem_4 _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono h_step_14187
  have b : 2 ^ X ≤ E 1 X := aux_sym_10407 h₀ (Le.pow (j := 97) .aux_sym_373 (.aux_decl_256 le_rfl))
  have l := h_step_14187.trans (aux_le_lem_6896 1 X)
  have aux_sym_6929 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [aux_eq_lem_9873]
  obtain ⟨G, pt, q, g⟩ := eq_of_mvpoly_complex_lem_10 (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (aux_sym_5985.trans (c.trans l))
    (c.trans l) (fun i => aux_lem_12119 h₀ M (e i)) (fun i => (mvpoly_aeval_eq_lem_25 M e i).imp fun _ h => ⟨aux_sym_2248 h.1 (aux_le_lem_6896 1 X), h.2⟩)
    (_root_.funext fun i => (M.aux_sym_4299 (e i)).trans (congrArg s (e.symm_apply_apply i))) (aux_eq_zero_lem_554 h₀ M (Nat.le_add_right k 5))
    fun a h => aux_eq_zero_lem_554 h₀ M (i := 4) (by omega) a (h.mono aux_sym_6929.le)
  exact ⟨G, pt, _, l, aux_le_lem_7754 c aux_sym_10361, q.le.trans (aux_sym_5985.trans c), g⟩

end aux_sym_4729.AuxNs2420
