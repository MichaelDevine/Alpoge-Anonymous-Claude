module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Polynomial

theorem poly_nat_deg_exists_lem (s : ℕ) (χ : artinGaloisDef_1112 s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (artinGaloisDef_1112 s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q IsPolyCoeffNatDegLePred6 hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq IsPolyCoeffNatDegLePred6, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q IsPolyCoeffNatDegLePred6 hq hc
    set ι := algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s)
    have h_finrank_le_hyp_42 : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, IsPolyCoeffNatDegLePred6]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have h_mem_hyp_1534 : IsIntegral (artinGaloisDef_1112 s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have h_mem_hyp_2100 : IsIntegral (mvpolyPolyDef_380 s) z := isIntegral_trans z h_mem_hyp_1534
    let y₁ : artinGaloisDef_1112 s := ⟨z, h_mem_hyp_2100⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have h_nat_deg_hyp_24 : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), IsPolyCoeffNatDegLePred6, Polynomial.natDegree_X_sub_C]
      omega
    have mvpoly_poly_coeff_eq_lem_106 : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, mvpoly_poly_coeff_eq_lem_106] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ h_nat_deg_hyp_24 hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]

theorem nat_deg_eq_lem_72 : WittSubspaceNs704 := fun s q χ c hq hc =>
  poly_nat_deg_exists_lem s χ c q.natDegree q rfl hq hc

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
