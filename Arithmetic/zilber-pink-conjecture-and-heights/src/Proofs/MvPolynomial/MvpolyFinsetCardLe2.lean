module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq7

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs417 aux_sym_5167.V.AuxNs417.AuxNs995 AuxNs2565 MvPolynomial

namespace aux_sym_8613

theorem aux_le_lem_2773 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem aux_le_lem_2519 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((aux_le_lem_2773 h.1 g 98).trans (h.2 g))

theorem aux_le_lem_10504 (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem card_le_lem_97 (D : ℕ) (α : S.σ →₀ ℕ) :
    (finsuppSumDef_11 S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [finsuppSumDef_11, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ finsetDef_32 S, (D - Finsupp.weight (auxDef_405 S) α b) ≤ ∑ _b ∈ finsetDef_32 S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (finsetDef_32 S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem mvpoly_le_lem_86 (p : MvPolynomial S.σ ℤ) :
    (aux_sym_45 S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [aux_sym_45]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + finsuppSumDef_11 S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (card_le_lem_97 _ α)

theorem coeff_sum_le_of_mvpoly_lem_9 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((aux_sym_45 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [aux_sym_45, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem coeff_sum_of_mvpoly_lem_4 {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def aux_sym_3584 (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.aux_sym_311 lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem aeval_of_mvpoly_lem_70 (hl : S.auxDef_12805 lead) (H : MvPolynomial (S.aux_sym_311 lead) ℤ) :
    aeval (aux_sym_3584 S lead) (aux_sym_45 S lead (rename Subtype.val H)) = H := by
  erw [aeval_eq_lem_106 (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [aux_sym_3584, t.2]
  · intro s
    simp [aux_sym_3584, hl s]

end aux_sym_8613

open aux_sym_8613 in
theorem aux_lem_2020 : auxDef_11156 := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, h_step_8519, h_step_53716, h_step_39941⟩
  have aux_sym_5406 := aux_le_lem_2519 hGG' g
  have h_step_41736 := aux_le_lem_10504 g
  refine ⟨aux_sym_45 S lead (rename Subtype.val H), ?_, ⟨⟨_, mvpoly_mem_lem_3 hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h_step_8519
    rw [← aeval_of_mvpoly_lem_70 hl H, h0, map_zero]
  · refine (mvpoly_le_lem_86 _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans h_step_53716.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := h_step_41736.1.trans aux_sym_5406
  · intro γ
    refine (coeff_sum_le_of_mvpoly_lem_9 _ γ).trans ?_
    rw [coeff_sum_of_mvpoly_lem_4 Subtype.val_injective]
    exact h_step_53716.2.trans (h_step_41736.2.trans aux_sym_5406)
  · rw [aeval_eq_lem_106 (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact h_step_39941

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
