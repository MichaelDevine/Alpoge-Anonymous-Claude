module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq7

public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open MvPolynomial aux_sym_5167.V.AuxNs417 aux_sym_5167.V.AuxNs417.AuxNs995

variable {S : System} {lead : S.B → S.σ}

private def mvpolyDef_106 (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem ne_zero_of_mvpoly_lem_30 (hl : S.auxDef_12805 lead) {H : MvPolynomial (S.aux_sym_311 lead) ℤ}
    (hH : H ≠ 0) : aux_sym_45 S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, mvpolyDef_106 S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [mvpolyDef_106, hl s]
  have key := aeval_eq_lem_106 (mvpolyDef_106 S lead) hy (rename Subtype.val H)
  have aux_sym_1515 : (mvpolyDef_106 S lead ∘ Subtype.val : S.aux_sym_311 lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [mvpolyDef_106, t.2]
  rw [h0, map_zero, aeval_rename, aux_sym_1515] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem mvpoly_le_lem_86 (p : MvPolynomial S.σ ℤ) :
    (aux_sym_45 S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + finsuppSumDef_11 S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (finsetDef_32 S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, finsuppSumDef_11, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ finsetDef_32 S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem coeff_sum_le_of_mvpoly_lem_9 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((aux_sym_45 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [aux_sym_45, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem coeff_sum_mem_of_mvpoly_lem_8 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem aux_le_lem_2519 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem aux_lem_2020 : auxDef_11156 := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, h_step_8519, h_step_53716, h_step_39941⟩
  have aux_sym_5406 := aux_le_lem_2519 hG g
  refine ⟨aux_sym_45 S lead (rename Subtype.val H), ne_zero_of_mvpoly_lem_30 hl h_step_8519,
    ⟨⟨_, mvpoly_mem_lem_3 hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          mvpoly_le_lem_86 _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans h_step_53716.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans aux_sym_5406
  · refine (coeff_sum_le_of_mvpoly_lem_9 _ γ).trans ?_
    rw [coeff_sum_mem_of_mvpoly_lem_8 Subtype.val_injective]
    calc _ ≤ 2 ^ g := h_step_53716.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans aux_sym_5406
  · rw [aeval_eq_lem_106 _ (fun s => hx.2 s), aeval_rename]
    exact h_step_39941

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
