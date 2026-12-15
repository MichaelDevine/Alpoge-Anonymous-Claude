module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart8
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart11
public import Proofs.ArtinGalois.CurveReductionExpLe62
public import Proofs.ArtinGalois.CurveReductionExpLe78
public import Proofs.ArtinGalois.CurveReductionArtinGaloisInfPart2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {Γ : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b m : ℕ}

private theorem artin_galois_le_lem_3270 {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem ArtinGaloisNs388.artin_galois_prop_lem_2838 (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hs : s.MatrixLinearNs220)
    (hb : s.CoreArithmeticNs3446 b) (hd : d ≤ b) {V : ArtinGaloisNs388 hT s d Unit} (hV : V.CoreArithmeticNs3446 b) (hm : 0 < m)
    (hmb : m ≤ b) (matrix_eq_zero_lem_168 : (jump^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (h_step_hyp_22378 : ((2 * V.IsLogPrimeEqPred * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).CoreArithmeticNs76 (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).polynomial_rings_le_lem_1932.trans (V.size_le ()))
  refine V.artin_galois_prop_of_discr_exp_lem () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.discr_exp_le_lem ()).trans (Real.exp_le_exp.2 ?_))
    (hV.exp_le_lem_62 hΓ hs hb hd hm hmb matrix_eq_zero_lem_168) (hV.exp_le_lem_78 hΓ hs hb hd hm hmb matrix_eq_zero_lem_168)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at h_step_hyp_22378
  linarith

theorem artin_galois_prop_lem_3042 {Γ : ℕ → ℕ} (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hT : CoreArithmeticStruct80) :
    CoreArithmeticNs1590 (jump^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he matrix_eq_zero_lem_168
  have hG := hΓ.1
  set K := jump^[8] Γ
  have hK : CoreArithmeticNs3170 K := hG.abs_le_lem_2052 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.polynomial_rings_le_lem_1932
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (jump^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.abs_le_lem_2052 9).core_arithmetic_le_lem_36 b).pos
    nlinarith
  refine X.artin_galois_prop_lem_1806 hG hg hgb hdb hX hJ₀ he fun s hs finrank_le_lem_260 V hV h_mem_hyp_1362 h_le_hyp_10942 => ?_
  set b₁ := jump^[6] Γ b
  have h_le_hyp_10514 : b ≤ b₁ := hG.computable_le_lem_6 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.artin_galois_eq_lem_4386 hG hT finrank_le_lem_260 (hdb.trans h_le_hyp_10514)
  set b₂ := jump^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.computable_le_lem_6 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.core_arithmetic_le_lem_5392 (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.core_arithmetic_le_lem_5392 (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have h_le_hyp_826 : K b₂ ≤ jump^[9] Γ b := by exact hG.core_arithmetic_le_lem_1664 (k := 8) (n := 3) (by norm_num) h₃
  have h_step_hyp_22378 : 2 * W.IsLogPrimeEqPred * m ≤ jump^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (artin_galois_le_lem_3270 hW.IsLogPrimeEqPred (hmb.trans (h_le_hyp_10514.trans hb₁₂))).trans (h2.trans h_le_hyp_826)
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ n : ℕ, n ≤ jump^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [h_mem_hyp_1362, h_le_hyp_10942]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans matrix_eq_zero_lem_168
  have := ArtinGaloisNs388.artin_galois_prop_lem_2838 hΓ hs (finrank_le_lem_260.mono hb₁₂) (hdb.trans (h_le_hyp_10514.trans hb₁₂)) hW hm
    (hmb.trans (h_le_hyp_10514.trans hb₁₂)) (nat_deg_eq_of_mvpoly_poly_lem_12 _ h_le_hyp_826) (nat_deg_eq_of_mvpoly_poly_lem_12 _ h_step_hyp_22378)
  rwa [h_mem_hyp_1362] at this

end Arithmetic2.CurveReduction
