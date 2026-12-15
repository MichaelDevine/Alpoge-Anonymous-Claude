module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLt
public import Proofs.WittSubspace.CurveReductionWittSubspace1034
public import Proofs.ArtinGalois.CurveReductionCardLeMatrix

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {Γ : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ}

theorem ArtinGaloisNs388.CoreArithmeticNs3446.exp_le_lem_78 (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hs : s.MatrixLinearNs220) (hb : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Unit} (hV : V.CoreArithmeticNs3446 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (matrix_eq_zero_lem_168 : (jump^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (coreArithmeticDef_1262 s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := jump^[7] Γ
  have hH : CoreArithmeticNs3170 H := hG.abs_le_lem_2052 7
  have log_height_finrank_log_le_lem_8 : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).polynomial_rings_le_lem_1932
  by_contra hlt
  obtain ⟨R, A, hR, hA, mvpoly_poly_supp_mem_lem_114⟩ := hV.witt_subspace_prop_lem_1030 hG hb hd hm hmb
  have hJ1 : ((jump Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ log_height_finrank_log_le_lem_8) matrix_eq_zero_lem_168
    exact_mod_cast hG.core_arithmetic_le_lem_5392 (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := mvpoly_poly_supp_mem_lem_114 () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.matrix_linear_ne_of_prime_inj_lem hT (not_le.1 hlt).le root
  have h_mem_hyp_2858 : b ≤ H b := (hH.core_arithmetic_le_lem_36 b).le
  have hb2 : b ≤ H^[2] b := hH.core_arithmetic_le_lem_262 2 b
  have h_step_hyp_3308 : R ≤ H b := hG.core_arithmetic_le_lem_5392 (k := 1) hR (by norm_num)
  have h_le_hyp_2816 : A ≤ H b := hG.core_arithmetic_le_lem_5392 (k := 1) hA (by norm_num)
  have h_exp_le_hyp_142 : s.CoreArithmeticNs3446 (H b) := hb.mono h_mem_hyp_2858
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : ℕ}, x ≤ jump Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.core_arithmetic_le_lem_6656 (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.artin_galois_lt_of_card_lem hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (mvpoly_poly_ideal_exists_lem_42 (τ.card_le_lem_244 hG h_exp_le_hyp_142)) (mvpoly_poly_ideal_exists_lem_42 (τ.card_abs_prod_le_lem_4 hG h_exp_le_hyp_142 h_step_hyp_3308))
    ((τ.artin_galois_prop_lem_2352 hG h_exp_le_hyp_142 h_step_hyp_3308 h_le_hyp_2816 hτ).mono (mvpoly_poly_ideal_exists_lem_42 le_rfl)) rfl (fun _ => rfl)
  have h_step_hyp_6604 : H^[100] (H^[2] b) ≤ jump^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.core_arithmetic_le_lem_1664 (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_6604) log_height_finrank_log_le_lem_8) matrix_eq_zero_lem_168
  exact absurd hlt' (not_lt.2 this)

end Arithmetic2.CurveReduction
