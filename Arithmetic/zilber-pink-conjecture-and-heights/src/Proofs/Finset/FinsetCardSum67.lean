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

def aux_decl_49 (A B : 𝓛.aux_sym_4990) (t : Fin (𝓛.H + 2)) : 𝓛.aux_sym_4990 :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma aux_iff_lem_1577 (c : Fin (𝓛.H + 1)) (s s' : 𝓛.aux_sym_4990) :
    (𝓛.aux_sym_10196 c s).2 = (𝓛.aux_sym_10196 c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [aux_sym_10196, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma aux_iff_lem_903 (A B : 𝓛.aux_sym_4990) (sg : Fin (𝓛.H + 2) → 𝓛.aux_sym_4990) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.aux_sym_10196 c (sg c.castSucc)).2 = (𝓛.aux_sym_10196 c (sg c.succ)).2) ↔
    sg = 𝓛.aux_decl_49 A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.aux_iff_lem_1577 c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [aux_decl_49]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.aux_iff_lem_1577 c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [aux_decl_49]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [aux_decl_49, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma sum_prod_eq_lem_15 (A B : 𝓛.aux_sym_4990) (G : Fin (𝓛.H + 1) → 𝓛.auxDef_8529 → 𝓛.auxDef_8529 → aux_sym_7418) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.aux_sym_4990, aux_sym_294 (sg 0 = A) * aux_sym_294 (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.aux_sym_10196 c (sg c.castSucc)).1 (𝓛.aux_sym_10196 c (sg c.succ)).1 *
        aux_sym_294 ((𝓛.aux_sym_10196 c (sg c.castSucc)).2 = (𝓛.aux_sym_10196 c (sg c.succ)).2) =
      ∏ c, G c (𝓛.aux_sym_10196 c A).1 (𝓛.aux_sym_10196 c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, prod_eq_lem_128, ← mul_assoc, mul_right_comm,
    aux_eq_lem_2442, aux_eq_lem_2442, aux_eq_lem_4920 (𝓛.aux_iff_lem_903 A B sg)]
  rw [sum_eq_lem_921]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [aux_sym_10196, aux_decl_49]
end aux_sym_4874

end
end aux_sym_4249.AuxNs385
