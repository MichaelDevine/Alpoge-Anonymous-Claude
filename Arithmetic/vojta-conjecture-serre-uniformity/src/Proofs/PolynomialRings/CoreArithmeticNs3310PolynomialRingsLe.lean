module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.ArtinGalois.PolynomialRingsNs106PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open Arithmetic2.V.EffectiveForm Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.PolynomialRingsNs106.ArtinGaloisNs346 WittSubspaceNs424 MvPolynomial

namespace PolynomialRingsNs1824

theorem polynomial_rings_le_lem_506 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem polynomial_rings_le_lem_454 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((polynomial_rings_le_lem_506 h.1 g 98).trans (h.2 g))

theorem polynomial_rings_le_lem_1922 (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem card_deg_le_lem_4 (D : ℕ) (α : S.σ →₀ ℕ) :
    (mvpolyPolySumDef_90 S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [mvpolyPolySumDef_90, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ artinGaloisDef_134 S, (D - Finsupp.weight (artinGaloisDef_90 S) α b) ≤ ∑ _b ∈ artinGaloisDef_134 S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (artinGaloisDef_134 S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem card_tot_deg_le_of_mvpoly_poly_lem_2 (p : MvPolynomial S.σ ℤ) :
    (mvpolyPolyDef_10 S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [mvpolyPolyDef_10]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + mvpolyPolySumDef_90 S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (card_deg_le_lem_4 _ α)

theorem supp_coeff_le_of_mvpoly_poly_lem_46 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((mvpolyPolyDef_10 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [mvpolyPolyDef_10, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem supp_coeff_mem_of_mvpoly_poly_lem_152 {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def mvpolyPolyDef_462 (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.WittSubspaceNs64 lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem mvpoly_poly_eq_lem_1836 (hl : S.IsWittSubspaceEqPred1426 lead) (H : MvPolynomial (S.WittSubspaceNs64 lead) ℤ) :
    aeval (mvpolyPolyDef_462 S lead) (mvpolyPolyDef_10 S lead (rename Subtype.val H)) = H := by
  erw [artin_galois_eq_of_mvpoly_poly_lem_270 (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [mvpolyPolyDef_462, t.2]
  · intro s
    simp [mvpolyPolyDef_462, hl s]

end PolynomialRingsNs1824

open PolynomialRingsNs1824 in
theorem polynomial_rings_eq_lem_416 : IsWittSubspaceEqPred1250 := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩
  have deriv_coeff_nat_deg_le_lem_6 := polynomial_rings_le_lem_454 hGG' g
  have h_step_hyp_47216 := polynomial_rings_le_lem_1922 g
  refine ⟨mvpolyPolyDef_10 S lead (rename Subtype.val H), ?_, ⟨⟨_, weighted_homog_tot_deg_mem_of_mvpoly_poly_lem hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h_ne_zero_hyp_280
    rw [← mvpoly_poly_eq_lem_1836 hl H, h0, map_zero]
  · refine (card_tot_deg_le_of_mvpoly_poly_lem_2 _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans h_step_hyp_60686.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := h_step_hyp_47216.1.trans deriv_coeff_nat_deg_le_lem_6
  · intro γ
    refine (supp_coeff_le_of_mvpoly_poly_lem_46 _ γ).trans ?_
    rw [supp_coeff_mem_of_mvpoly_poly_lem_152 Subtype.val_injective]
    exact h_step_hyp_60686.2.trans (h_step_hyp_47216.2.trans deriv_coeff_nat_deg_le_lem_6)
  · rw [artin_galois_eq_of_mvpoly_poly_lem_270 (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact h_step_hyp_45232

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
