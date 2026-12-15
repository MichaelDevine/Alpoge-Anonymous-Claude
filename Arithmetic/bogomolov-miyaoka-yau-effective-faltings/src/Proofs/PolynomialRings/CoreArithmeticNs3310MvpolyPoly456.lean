module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.ArtinGalois.PolynomialRingsNs106PolynomialRingsEq

public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open MvPolynomial Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.PolynomialRingsNs106.ArtinGaloisNs346

variable {S : System} {lead : S.B → S.σ}

private def mvpolyPolyDef_456 (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_118 (hl : S.IsWittSubspaceEqPred1426 lead) {H : MvPolynomial (S.WittSubspaceNs64 lead) ℤ}
    (hH : H ≠ 0) : mvpolyPolyDef_10 S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, mvpolyPolyDef_456 S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [mvpolyPolyDef_456, hl s]
  have key := artin_galois_eq_of_mvpoly_poly_lem_270 (mvpolyPolyDef_456 S lead) hy (rename Subtype.val H)
  have zmodDef_48 : (mvpolyPolyDef_456 S lead ∘ Subtype.val : S.WittSubspaceNs64 lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [mvpolyPolyDef_456, t.2]
  rw [h0, map_zero, aeval_rename, zmodDef_48] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem card_tot_deg_le_of_mvpoly_poly_lem_2 (p : MvPolynomial S.σ ℤ) :
    (mvpolyPolyDef_10 S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + mvpolyPolySumDef_90 S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (artinGaloisDef_134 S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, mvpolyPolySumDef_90, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ artinGaloisDef_134 S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem supp_coeff_le_of_mvpoly_poly_lem_46 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((mvpolyPolyDef_10 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [mvpolyPolyDef_10, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem supp_coeff_mem_of_mvpoly_poly_lem_74 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem polynomial_rings_le_lem_454 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem polynomial_rings_eq_lem_416 : IsWittSubspaceEqPred1250 := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩
  have deriv_coeff_nat_deg_le_lem_6 := polynomial_rings_le_lem_454 hG g
  refine ⟨mvpolyPolyDef_10 S lead (rename Subtype.val H), polynomial_rings_ne_zero_of_mvpoly_poly_lem_118 hl h_ne_zero_hyp_280,
    ⟨⟨_, weighted_homog_tot_deg_mem_of_mvpoly_poly_lem hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          card_tot_deg_le_of_mvpoly_poly_lem_2 _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans h_step_hyp_60686.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans deriv_coeff_nat_deg_le_lem_6
  · refine (supp_coeff_le_of_mvpoly_poly_lem_46 _ γ).trans ?_
    rw [supp_coeff_mem_of_mvpoly_poly_lem_74 Subtype.val_injective]
    calc _ ≤ 2 ^ g := h_step_hyp_60686.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans deriv_coeff_nat_deg_le_lem_6
  · rw [artin_galois_eq_of_mvpoly_poly_lem_270 _ (fun s => hx.2 s), aeval_rename]
    exact h_step_hyp_45232

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
