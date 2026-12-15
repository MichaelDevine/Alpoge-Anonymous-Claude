module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLtPart4
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLog

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {Γ : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ}

theorem ArtinGaloisNs388.CoreArithmeticNs3446.exp_le_lem_62 (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hs : s.MatrixLinearNs220) (hb : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Unit} (hV : V.CoreArithmeticNs3446 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (matrix_eq_zero_lem_168 : (jump^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (coreArithmeticDef_1262 s.σ.g 4)) :
    V.lam () ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : CoreArithmeticNs3170 Γ := hΓ.1
  have h_mem_hyp_2858 : b ≤ jump^[7] Γ b := hG.computable_le_lem_6 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (coreArithmeticDef_1262 s.σ.g 4) => V.lam () ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.exp_exists_lem_10 hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have nat_deg_eq_of_mvpoly_poly_lem_12 := h.artin_galois_lt_of_card_lem hΓ hs (hb.mono h_mem_hyp_2858) (hd.trans h_mem_hyp_2858) (hV.mono h_mem_hyp_2858) hm (hmb.trans h_mem_hyp_2858)
    (hG.core_arithmetic_le_lem_5392 hA (by norm_num)) (by exact_mod_cast hG.core_arithmetic_le_lem_5392 hc (by norm_num))
  have hle : (jump^[7] Γ)^[100] (jump^[7] Γ b) ≤ jump^[8] Γ b :=
    hG.core_arithmetic_le_lem_1664 (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).polynomial_rings_le_lem_1932
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end Arithmetic2.CurveReduction
