import Proofs.General.Sum
import Proofs.Finset.FinsetLe

namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.E aux_sym_5167.V.aux_sym_7037

def auxDef_10187 : ℕ → ℕ := aux_sym_1727^[9] fun b => ack (4 * b + 21) (b + 5)

theorem computable_lem_288 (h : computableDef_3) : Computable auxDef_10187 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (aux_sym_1727^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem aux_le_lem_3094 (b : ℕ) : aux_sym_9406 (aux_sym_1727^[4] (aux_sym_1727^[4] (finsetSumDef_54 aux_sym_9577 aux_sym_10515))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [aux_sym_9406, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((aux_le_lem_872 aux_le_lem_1323 _ b).trans (aux_le_lem_1409 _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem aux_lem_4020 (k : AuxStruct341) (s : SumStruct2) (t : AuxStruct89) (base : AuxNs4113) (aux_sym_5867 : auxDef_8026)
    (aux_sym_2185 : cardDef_25 aux_sym_9577) (pass : cardDef_132 aux_sym_10515) : auxDef_3679 auxDef_10187 := by
  obtain ⟨h₀, hc⟩ := base aux_sym_9577 aux_sym_10515 aux_sym_2185 pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := aux_le_lem_3094
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [auxDef_10187, nine]
  generalize finsetSumDef_54 aux_sym_9577 aux_sym_10515 = G at h₀ hc hA
  have aux_sym_4897 : AuxNs5983 (aux_sym_1727^[4] G) AuxStruct276 := fun _ h => aux_sym_5867 _ _ ⟨h₀, h⟩ hc
  have loc := aux_lem_29972 k s (h₀.aux_sym_9103 4) (aux_lem_2562 aux_sym_4897)
  have h₈ := (h₀.aux_sym_9103 4).aux_sym_9103 4
  obtain ⟨hC, hle, -⟩ := t.aux_sym_9406 s.mono _ h₈
  have good : aux_sym_8606 fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := aux_lem_10813 k s t h₈ loc _ hA
  replace loc : AuxNs5983 (fun b => ack (4 * b + 21) (b + 5)) aux_sym_141 :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact aux_lem_28438 k t ((good.aux_sym_9103 _).aux_sym_9103 _) (aux_lem_19701 (good.aux_sym_9103 _) (aux_lem_19701 good loc _) _)
    (aux_lem_27863 k s t (good.aux_sym_9103 _) (aux_lem_19701 good loc _) (aux_lem_17463 k s t good loc free))

end aux_sym_5167.V.AuxNs1934
