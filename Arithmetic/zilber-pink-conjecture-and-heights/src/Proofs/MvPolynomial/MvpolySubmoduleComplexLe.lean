import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs924
open MvPolynomial

theorem aux_le_lem_2368 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem aux_lem_29977 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R :=
  Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem aux_eq_lem_6854 (k l R : ℕ) : A k (A l R) = A (k + l) R := (Function.iterate_add_apply _ k l R).symm
theorem of_mvpoly_lem_49 {K σ τ : Type} [CommRing K] {R : ℕ} {P : MvPolynomial σ K} {f : σ → τ} (i : Function.Injective f) (h : AuxNs30 R P) :
    AuxNs30 R (rename f P) := ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
  by_cases c : ∃ u : σ →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := c
    rw [coeff_rename_mapDomain f i]; exact h.2 u
  · rw [coeff_rename_eq_zero f P m fun u e => (c ⟨u, e⟩).elim]; exact aux_sym_738 (aux_lem_863 (h.2 0))⟩
theorem aux_lem_27983 {K α β : Type} [Field K] [AuxNs165 K α] [AuxNs165 K β] {T : aux_sym_4578 K} {R : ℕ} {w w' : T.W} {a a' : α × β}
    (h : Eqv T R w a w' a') : Eqv T R w a.2 w' a'.2 := fun P Q p q => by
  have e : ∀ (a : α × β) (P : MvPolynomial (AuxNs165.ι K β) K), ev a.2 P = ev (K := K) a (rename Sum.inr P) := fun a P =>
    (eval_rename (Sum.inr : AuxNs165.ι K β → AuxNs165.ι K α ⊕ AuxNs165.ι K β) (AuxNs165.e (K := K) a) P).symm
  rw [e, e, e a', e a']
  exact h _ _ (of_mvpoly_lem_49 Sum.inr_injective p) (of_mvpoly_lem_49 Sum.inr_injective q)
theorem eq_of_complex_lem_939 {σ : Type} [Fintype σ] {R : ℕ} {w w' : auxDef_12410.W} {a a' : σ → ℂ} (h : Eqv auxDef_12410 R w a w' a') {c : ℂ} (k : aux_sym_1701 R c) {i : σ}
    (e : a i = c) : a' i = c :=
  ((eval_X (f := AuxNs165.e (K := ℂ) a') (i, ())).symm.trans ((h (X (i, ())) (C c) (aux_sym_10128 (aux_lem_863 k) _) (mvpoly_lem_295 k)).1
    (((eval_X (f := AuxNs165.e (K := ℂ) a) (i, ())).trans e).trans (eval_C c).symm))).trans (eval_C c)

theorem aux_lem_30067 (aux_sym_1733 : K.auxDef_5996) (aux_sym_638 : K.complexDef_149) : K.submoduleComplexCardDef := fun σ _ R U b n d => by
  classical
  have r1 : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have n0 : ∀ R, aux_decl_368 ℂ Unit ≤ R := fun R => (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  have n1 : aux_decl_368 ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => m.1)
  generalize e : (Finset.univ.filter fun j => x j ≠ 0) = s
  induction s using Finset.strongInduction generalizing x with | _ s ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨aux_sym_2778, y2, h_step_28263⟩, aux_sym_9215⟩ := (aux_sym_1733 Unit (σ → ℂ) R b (n0 R) n1 (fun _ p => p.2 ∈ U ∧ p.2 i = 1 ∧ ∀ j, x j = 0 → p.2 j = 0)
    (fun w a w' a' q h => ⟨d w _ w' _ (aux_lem_27983 q) h.1,
      eq_of_complex_lem_939 (aux_lem_27983 q) (by simpa using aux_lem_17504 (K := ℂ) (c := 1) (by simpa using r1) r1) h.2.1,
      fun j k => eq_of_complex_lem_939 (aux_lem_27983 q) (aux_sym_738 r1) (h.2.2 j k)⟩) () () ((x i)⁻¹ • x)
    ⟨U.smul_mem _ m, inv_mul_cancel₀ hi, fun j k => mul_eq_zero_of_right _ k⟩).1
  have y2 : y i = 1 := y2
  have h_step_28263 : ∀ j, x j = 0 → y j = 0 := h_step_28263
  have h_step_20990 : auxDef_6426 ℂ (A 5 R) y := fun j => aux_sym_8505 (aux_sym_638.1 Unit (σ → ℂ) (A 2 R) (le_trans b (aux_le_lem_2368 2 R)) (n0 _) (n1.trans (aux_le_lem_2368 2 R)) () y
    (fun j => Empty.elim j) aux_sym_9215 j) ((aux_eq_lem_6854 1 2 R).trans_le (aux_lem_29977 (by omega) R))
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ ?_ _ (sub_mem m (U.smul_mem _ aux_sym_2778)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨aux_sym_2778, h_step_20990⟩))
  subst e
  refine (Finset.ssubset_iff_of_subset fun j k => ?_).2 ⟨i, by simpa using hi, by simp [y2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k ⊢
  exact fun c => k (by simp [c, h_step_28263 j c])

end aux_sym_4729.AuxNs924
