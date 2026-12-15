module
public import Proofs.WittSubspace.WittSubspaceNs70CoeffEq564
public import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDeriv

@[expose] public section

namespace Arithmetic2
open WittSubspaceNs70

def polynomialRingsDef_1122 (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (d t : ℕ) : ℕ := polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t))
def polynomialRingsDef_700 (B blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  coreArithmeticDef_1432 cF d t (B (blockSize (polynomialRingsDef_1122 s supp_coeff_eq_lem_2 kf d t))) ((B (blockSize (polynomialRingsDef_1122 s supp_coeff_eq_lem_2 kf d t)) + 1) * blockSize (polynomialRingsDef_1122 s supp_coeff_eq_lem_2 kf d t))
def polynomialRingsDef_616 (B constantSizeC : ℕ → ℕ) (k : ℕ) : ℕ := (B (constantSizeC k) + B (constantSizeC k) + 1) * constantSizeC k
def polynomialRingsDef_1038 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def WittSubspaceStruct128 (B : ℕ → ℕ) : Prop := ∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → T.MatrixLinearNs622 (B T.k) (B T.k)
def IsCardLePred14 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PolynomialRingsNs32 ι κ φ n s k (B k) (B k)
def IsMvpolyPolyCardExistsPred34 (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) : Prop := ∀ l, IsArtinGaloisPropPred28 s l (supp_coeff_eq_lem_2 l) (kf l)

theorem PolynomialRingsNs32.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : PolynomialRingsNs32 ι κ φ n s k J₀ Q) (matrix_eq_zero_lem_168 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : PolynomialRingsNs32 ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  have witt_subspace_prop_of_exp_tot_deg_lem : ∀ {f : MvPolynomial ι ℤ}, ArtinGaloisNs60 k Q₁ J f → ArtinGaloisNs60 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (log_le_lem_1324 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 matrix_eq_zero_lem_168).trans h1) h2 (fun i => ⟨witt_subspace_prop_of_exp_tot_deg_lem (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨witt_subspace_prop_of_exp_tot_deg_lem ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 core_arithmetic_eq_lem_23628

theorem polynomial_rings_prop_of_mono_lem {B constantSizeC : ℕ → ℕ} (coreArithmeticDef_2210 : Monotone B) (hM : WittSubspaceStruct128 B) (hC : IsCardExistsPred90 constantSizeC) :
    IsCardLePred14 (polynomialRingsDef_616 B constantSizeC) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (coreArithmeticDef_2210 (hT T hT').2) (coreArithmeticDef_2210 (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem polynomial_rings_prop_lem_746 {B blockSize supp_coeff_eq_lem_2 kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : IsCardLePred14 B) (hO : IsCardLePred122 blockSize)
    (hF : IsFinrankLePred54 cF) (hA : MvpolyPolyPrimeStruct16) (hc : IsMvpolyPolyCardExistsPred34 s supp_coeff_eq_lem_2 kf) (d t : ℕ) :
    AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (polynomialRingsDef_700 B blockSize cF s supp_coeff_eq_lem_2 kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact core_arithmetic_eq_zero_lem_680 _ _
  refine core_arithmetic_exists_of_log_surj_lem cF hF hA s _ _ d t _ _ hd (hc (idealNormIdealDiscrDef_2 s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_1086 s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)) hd (core_arithmetic_le_lem_4364 d t)
  rw [polynomialRingsDef_1122]
  generalize polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans h_le_hyp_916) (h3.trans h_le_hyp_916))

theorem computable_eq_lem_296 {B constantSizeC : ℕ → ℕ} (artinGaloisDef_92 : Computable B) (mvpoly_poly_coeff_le_lem_92 : Computable constantSizeC) : Computable (polynomialRingsDef_616 B constantSizeC) :=
  matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_92.comp mvpoly_poly_coeff_le_lem_92) (artinGaloisDef_92.comp mvpoly_poly_coeff_le_lem_92)) (computable_eq_lem_58 1)) mvpoly_poly_coeff_le_lem_92

theorem computable_prop_lem_136 {B blockSize supp_coeff_eq_lem_2 kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (artinGaloisDef_92 : Computable B) (h_mem_hyp_3274 : Computable blockSize)
    (cc : Computable₂ cF) (cm : Computable supp_coeff_eq_lem_2) (coreArithmeticDef_926 : Computable kf) : Computable₂ (polynomialRingsDef_700 B blockSize cF s supp_coeff_eq_lem_2 kf) := by
  have cl := computable_eq_lem_800 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => polynomialRingsDef_1122 s supp_coeff_eq_lem_2 kf a.1 a.2 :=
    computable_eq_lem_136 s Computable.fst (computable_eq_lem_1102 Computable.fst Computable.snd) cl (cm.comp cl) (coreArithmeticDef_926.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (polynomialRingsDef_1122 s supp_coeff_eq_lem_2 kf a.1 a.2) := h_mem_hyp_3274.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (blockSize (polynomialRingsDef_1122 s supp_coeff_eq_lem_2 kf a.1 a.2)) := artinGaloisDef_92.comp h1
  exact computable_eq_lem_372 cc Computable.fst Computable.snd h2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 h2 (computable_eq_lem_58 1)) h1)

theorem computable_eq_lem_224 {A : ℕ → ℕ → ℕ} (coreArithmeticDef_2748 : Computable₂ A) : Computable (polynomialRingsDef_1038 A) :=
  computable_eq_lem (computable_eq_lem_58 3) (coreArithmeticDef_2748.comp (computable_eq_lem_58 1) Computable.id)

end Arithmetic2
