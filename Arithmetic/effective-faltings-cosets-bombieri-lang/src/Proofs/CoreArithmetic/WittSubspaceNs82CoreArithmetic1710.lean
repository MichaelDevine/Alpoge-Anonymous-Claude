module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open Arithmetic2.WittSubspaceNs70

def coreArithmeticDef_1710 (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  matrixLinearDef_290 s (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q t)) (kf (wittSubspaceDef_312 s q t)) d q t

def coreArithmeticDef_1474 (cF : ℕ → ℕ → ℕ → ℕ) (B blockSize : ℕ → ℕ) (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  artinGaloisDef_10 cF s (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q t)) d q t (B (blockSize (coreArithmeticDef_1710 s supp_coeff_eq_lem_2 kf d q t)))
    ((B (blockSize (coreArithmeticDef_1710 s supp_coeff_eq_lem_2 kf d q t)) + 1) * blockSize (coreArithmeticDef_1710 s supp_coeff_eq_lem_2 kf d q t))

theorem finrank_le_lem_70 (q : ℕ) (δ A : ℝ) : MvpolyPolyFinrankStruct38 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem core_arithmetic_prop_lem_174 {cF : ℕ → ℕ → ℕ → ℕ} {B blockSize supp_coeff_eq_lem_2 kf : ℕ → ℕ} {s q : ℕ} (hG : ArtinGaloisNs760) (hF : IsFinrankLePred54 cF)
    (hA : MvpolyPolyPrimeStruct16) (hR : WittSubspaceWittNs4) (hS : CoreArithmeticNs2504) (hB : IsCardLePred14 B) (hO : IsCardLePred122 blockSize) (hc : IsPrimeEqPred40 q s supp_coeff_eq_lem_2 kf)
    (hq : 3 ≤ q) (d t : ℕ) : MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (coreArithmeticDef_1474 cF B blockSize s supp_coeff_eq_lem_2 kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact finrank_le_lem_70 _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q t)) (kf (wittSubspaceDef_312 s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold coreArithmeticDef_1710
  generalize matrixLinearDef_290 s (supp_coeff_eq_lem_2 (wittSubspaceDef_312 s q t)) (kf (wittSubspaceDef_312 s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans h_le_hyp_916) (h4.trans h_le_hyp_916))

end Arithmetic2.WittSubspaceNs82
