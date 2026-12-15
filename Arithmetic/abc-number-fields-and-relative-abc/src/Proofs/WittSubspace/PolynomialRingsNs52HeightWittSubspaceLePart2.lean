import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084Part2
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLePart2
import Proofs.AbelianHeights.PolynomialRingsSubstitutSubstitutionPolynomialRingsE
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
  Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

namespace WittSubspaceNs168

theorem witt_subspace_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem artin_galois_le_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_subspace_le_of_prime_lem_4 h))

theorem witt_subspace_prop_of_witt_mvpoly_lem_92 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : WittSubspaceNs468 p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    WittSubspaceNs468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_subspace_le_of_prime_lem_4 hk), h2, fun Q hQ => ?_, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (artin_galois_le_of_prime_lem_20 _ hk) _) (witt_subspace_le_of_prime_lem_4 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_subspace_le_of_prime_lem_4 hk hB, SetLike.le_def.1
      (mul_le_mul' (artin_galois_le_of_prime_lem_20 _ hk) (witt_subspace_le_of_prime_lem_4 hk)) hB'⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end WittSubspaceNs168

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

end

end

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
  Arithmetic2.V.WittSubspaceNs60 Height
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

namespace WittSubspaceHeightNs2

def IsWittSubspaceLePred62 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {𝒜 : CombinatoricsGraphNs30 γ ι ζ φ} {g g' : ℕ} (h : PolynomialRingsNs1084 g 𝒜)
    (hg : g ≤ g') :
    PolynomialRingsNs1084 g' 𝒜 :=
  ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h.1 hg, ⟨h.2.1.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem abs_le_lem_162 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, WittSubspaceWeightNs6.log_height_log_eq_zero_lem_2, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := WittSubspaceWeightNs6.log_height_le_lem_132 (x ^ i) x
    push_cast
    linarith

theorem log_sum_le_lem_168 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, WittSubspaceWeightNs6.mvpoly_poly_sum_ne_zero_lem_2, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := WittSubspaceWeightNs6.log_le_lem_156 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem sum_le_of_mvpoly_poly_lem_6 {G : ℕ → ℕ} (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (abelianHeightsDef_36 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (abelianHeightsDef_36 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (abelianHeightsDef_36 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1506

theorem log_sum_le_of_mvpoly_poly_lem {G : ℕ → ℕ} (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : PolynomialRingsNs1488 g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (val_fld_2606 : ht ϑ ≤ L) :
    ht (mvpolyPolyDef_1352 c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold mvpolyPolyDef_1352
  rw [Polynomial.eval₂_eq_sum_range]
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (abelianHeightsDef_36 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := WittSubspaceWeightNs6.log_height_le_lem_132 (abelianHeightsDef_36 c t (P.coeff i)) (ϑ ^ i)
    have h2 := abs_le_lem_162 ϑ i
    have h3 := sum_le_of_mvpoly_poly_lem_6 hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have IsPolyCoeffNatDegLePred6 : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), abelianHeightsDef_36 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (abelianHeightsDef_36 c t (P.coeff i) * ϑ ^ i)) :=
        log_sum_le_lem_168 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum h_abs_hyp_36
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 hB0

theorem witt_subspace_le_of_mvpoly_poly_lem_22 {G : ℕ → ℕ} (hQ : IsSumLePred28 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : PolynomialRingsNs1488 g P)
    (hD : Bounded2 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (val_fld_2606 : ht ϑ ≤ (g + 1) * J) :
    ht (mvpolyPolyDef_1352 c t ϑ P / abelianHeightsDef_36 c t D) ≤ IsWittSubspaceLePred62 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := log_sum_le_of_mvpoly_poly_lem hQ hP c t ϑ hL hc ht' val_fld_2606
  have h2 := sum_le_of_mvpoly_poly_lem_6 hQ hD c t hc ht'
  have h3 := WittSubspaceWeightNs6.log_height_le_lem_150 (mvpolyPolyDef_1352 c t ϑ P) (abelianHeightsDef_36 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 h_ne_zero_hyp_1506
    linarith
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold IsWittSubspaceLePred62
  push_cast
  nlinarith

end Height

end WittSubspaceHeightNs2

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

end
