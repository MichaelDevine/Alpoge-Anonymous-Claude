module

public import Proofs.Finset.FinsetCardOptionDefs2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace aux_sym_4874
variable (𝓛 : aux_sym_4874)

def aux_decl_49 (A B : 𝓛.aux_sym_4990) (t : Fin (𝓛.H + 2)) : 𝓛.aux_sym_4990 := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma aux_iff_lem_1577 (c : Fin (𝓛.H + 1)) (s s' : 𝓛.aux_sym_4990) :
    (𝓛.aux_sym_10196 c s).2 = (𝓛.aux_sym_10196 c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma aux_iff_lem_903 (A B : 𝓛.aux_sym_4990) (sg : Fin (𝓛.H + 2) → 𝓛.aux_sym_4990) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.aux_sym_10196 c (sg c.castSucc)).2 = (𝓛.aux_sym_10196 c (sg c.succ)).2) ↔ sg = 𝓛.aux_decl_49 A B := by
  simp only [aux_iff_lem_1577]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold aux_decl_49
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [aux_decl_49]
    · funext g p; simp [aux_decl_49, p.1.1.2]
    · have aux_sym_8036 := Fin.val_ne_of_ne hp
      simp only [aux_decl_49, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma aux_eq_lem_11781 (A B : 𝓛.aux_sym_4990) (c : Fin (𝓛.H + 1)) :
    (𝓛.aux_sym_10196 c (𝓛.aux_decl_49 A B c.castSucc)).1 = (𝓛.aux_sym_10196 c A).1 := by
  funext g p; simp [aux_sym_10196, aux_decl_49]

lemma aux_eq_lem_6548 (A B : 𝓛.aux_sym_4990) (c : Fin (𝓛.H + 1)) :
    (𝓛.aux_sym_10196 c (𝓛.aux_decl_49 A B c.succ)).1 = (𝓛.aux_sym_10196 c B).1 := by
  funext g p; simp [aux_sym_10196, aux_decl_49]

lemma sum_prod_eq_lem_15 (A B : 𝓛.aux_sym_4990) (G : Fin (𝓛.H + 1) → 𝓛.auxDef_8529 → 𝓛.auxDef_8529 → aux_sym_7418) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.aux_sym_4990, aux_sym_294 (sg 0 = A) * aux_sym_294 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.aux_sym_10196 c (sg c.castSucc)).1 (𝓛.aux_sym_10196 c (sg c.succ)).1 *
        aux_sym_294 ((𝓛.aux_sym_10196 c (sg c.castSucc)).2 = (𝓛.aux_sym_10196 c (sg c.succ)).2) =
      ∏ c, G c (𝓛.aux_sym_10196 c A).1 (𝓛.aux_sym_10196 c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.aux_sym_4990, aux_sym_294 (sg 0 = A) * aux_sym_294 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.aux_sym_10196 c (sg c.castSucc)).1 (𝓛.aux_sym_10196 c (sg c.succ)).1 *
        aux_sym_294 ((𝓛.aux_sym_10196 c (sg c.castSucc)).2 = (𝓛.aux_sym_10196 c (sg c.succ)).2) =
      aux_sym_294 (sg = 𝓛.aux_decl_49 A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.aux_sym_10196 c (sg c.castSucc)).1 (𝓛.aux_sym_10196 c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_eq_lem_128, aux_eq_lem_2442, mul_comm (∏ c, _), ← mul_assoc, aux_eq_lem_2442,
      aux_eq_lem_4920 (𝓛.aux_iff_lem_903 A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_eq_lem_921]
  simp only [aux_eq_lem_11781, aux_eq_lem_6548]
end aux_sym_4874

end
end aux_sym_4249.AuxNs385
