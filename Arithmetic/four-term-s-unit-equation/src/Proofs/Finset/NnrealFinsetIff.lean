import Proofs.Finset.NnrealFinsetEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem iff_of_nnreal_lem_13 (h_step_1034 : expNnrealDef_9) {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : AuxNs163 top bot)
    (h_step_21305 : ∀ β, c β = 0 ∨ ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤ aux_sym_5807 (fun j => a (bot β, j)) l) :
    AuxNs5071 S (aux_sym_387 (aux_sym_7135 top bot c) Z) a y e p m ↔ AuxNs5071 S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      AuxNs5071 S (aux_sym_387 (aux_sym_7135 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ AuxNs5071 S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [aux_eq_lem_9617 top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [mem_of_finset_lem_44 top bot hs c Z hb, ← ih]
      rcases h_step_21305 b with h0 | hl
      · rw [h0, aux_eq_lem_9186]
      · have h := h_step_1034 S (aux_sym_387 (aux_sym_7135 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [finset_eq_lem_85] using key Finset.univ

theorem aux_lem_13078 : auxDef_8479 := by
  intro aux_sym_8572 A d n K σ _ _ B _ top bot c Z a y e i m hs h_step_21305
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_1034, -⟩ := aux_sym_8572.rep
  exact and_congr_right' (iff_of_nnreal_lem_13 h_step_1034 K.S top bot c Z a y e _ _ hs h_step_21305)

end aux_sym_5167.E.AuxStruct286
