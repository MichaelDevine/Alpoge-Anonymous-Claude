module
public import Proofs.WittSubspace.CurveReductionWittSubspaceInf
public import Proofs.ArtinGalois.CurveReductionArtinGalois2664
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart4
public import Proofs.CoreArithmetic.CurveReductionCardLe828

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {Γ : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ} {ψ φ : Type}

theorem ArtinGaloisNs1470.ArtinGaloisNs3190.artin_galois_lt_of_card_lem [Finite ψ] [Finite φ] (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hs : s.MatrixLinearNs220)
    (hb : s.CoreArithmeticNs3446 b) (hd : d ≤ b) {V : ArtinGaloisNs388 hT s d Unit} (hV : V.CoreArithmeticNs3446 b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : CoreArithmeticNs2900 s ψ φ} (hc : c.CoreArithmeticNs3446 b)
    (hp : c.power = s.artinGaloisDef_754) (hl : ∀ i, c.lines i = ArtinGaloisNs1470.primeSpectrumAbsDef (c.val_fld_848 i))
    (F : (V.C ()).ArtinGaloisNs3190 c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((jump^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := jump^[7] Γ with h_step_hyp_47006
  have hG : CoreArithmeticNs3170 Γ := hΓ.1
  have hH : CoreArithmeticNs3170 H := hG.abs_le_lem_2052 7
  set b' := H^[5] b with h_step_hyp_23218
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.artin_galois_prop_lem_2664 hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨h_eq_hyp_6184, h_eq_hyp_8270, hbase, h_step_hyp_18170, h_step_hyp_63028⟩ := ht ()
  have matrix_eq_zero_lem_168 := V.matrix_linear_le_lem_14 ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have h_le_hyp_8136 : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.matrix_linear_le_lem_2 hB h_le_hyp_8136
  obtain ⟨h_mem_hyp_1784, h_step_hyp_62702, h_step_hyp_6248⟩ := h_eq_hyp_8270.matrix_linear_le_lem_2 hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have core_arithmetic_eq_lem_23628 : jump^[6] Γ b ≤ H b := hG.core_arithmetic_le_lem_2706 6 1 b
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have h_ne_zero_hyp_1932 : b ≤ b' := hH.core_arithmetic_le_lem_78 (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.genus
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.tensor_liouville_le_lem_8 (hH.tensor_liouville_le_lem_8 (hH.combinatorics_graph_le_lem_30 (i := 1) (by norm_num))
      (hH.combinatorics_graph_le_lem_32 (hH.tensor_liouville_le_lem_8 (hH.combinatorics_graph_le_lem_30 (i := 0) (by norm_num)) (hH.core_arithmetic_le_lem_78 2 hg)))) (hH.core_arithmetic_le_lem_78 4 hmb)
  have h_step_hyp_19028 : jump^[3] Γ b' ≤ H^[6] b := hG.core_arithmetic_le_lem_6656 (l := 7) (by norm_num) le_rfl
  have hA : H b * jump^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.tensor_liouville_le_lem_8 (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) h_step_hyp_19028) (by norm_num)
  have h_step_hyp_33426 : jump^[3] Γ b' ≤ H^[100] b := hH.up h_step_hyp_19028 (by norm_num)
  have hSB : s.cardDef_106 ≤ (H b : ℕ) :=
    (ArtinGaloisNs502.CoreArithmeticNs3446.core_arithmetic_le_lem_4852 hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← h_step_hyp_47006] at h_mem_hyp_1784 h_step_hyp_62702 h_step_hyp_6248
  clear_value b' H
  by_contra hlt
  have h_eq_hyp_6070 : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).polynomial_rings_le_lem_1932
  have hpos : (0 : ℝ) < (jump^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.abs_le_lem_2052 3).core_arithmetic_le_lem_36 b').trans_le' (Nat.zero_le _)
  have h_step_hyp_11562 : ((H b : ℕ) : ℝ) * (jump^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have h_le_hyp_1396 : ((jump^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast h_step_hyp_33426
  have hD : (V.X ()).size ≤ V.J () / (jump^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (jump^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h_le_hyp_1396 (by linarith)
      _ ≤ V.J () := h_eq_hyp_6070
  have h_step_hyp_60686 : ((H b : ℕ) : ℝ) ≤ V.J () / (jump^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact h_step_hyp_11562.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans h_eq_hyp_6070)
  have h_step_hyp_34482 := CoreArithmeticNs2456.witt_subspace_prop_of_inf_place_fin_place_lem hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans h_ne_zero_hyp_1932) matrix_eq_zero_lem_168
    (hb.mono h_ne_zero_hyp_1932) (hψ.trans h_ne_zero_hyp_1932) (hφ.trans h_ne_zero_hyp_1932) (hc.mono h_ne_zero_hyp_1932) h_eq_hyp_6184
    ⟨hbase.mono (mvpoly_poly_ideal_exists_lem_42 core_arithmetic_eq_lem_23628), h_mem_hyp_1784.mono (mvpoly_poly_ideal_exists_lem_42 le_rfl), fun p => (h_step_hyp_18170 p).mono (mvpoly_poly_ideal_exists_lem_42 core_arithmetic_eq_lem_23628),
      fun _ _ _ => nat_deg_le_lem_276 _, fun _ _ _ => nat_deg_le_lem_276 _⟩
    (by rintro (p | f) z hz
        · exact mvpoly_poly_ideal_exists_lem_42 (core_arithmetic_eq_lem_23628.trans' (h_step_hyp_63028 p z hz))
        · exact mvpoly_poly_ideal_exists_lem_42 (h_step_hyp_62702 f z hz))
    (fun f => mvpoly_poly_ideal_exists_lem_42 (h_step_hyp_6248 f))
    (fun v => .inr (F.inf_place_fld_6 v)) (fun w => F.prime_spectrum_fld w.maximalIdeal)
    ((V.X ()).artin_galois_le_lem_2236.trans hD)
    (fun w z hz => by
      have := h_eq_hyp_8270.fin_place_le_of_prime_spectrum_lem F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (h_eq_hyp_8270.witt_subspace_le_of_inf_place_lem_32 F hl (V.reduced ()) v z hz).trans
      (hSB.trans (h_step_hyp_60686.trans (by linarith [Real.add_one_le_exp (V.J () / (jump^[3] Γ b' : ℕ))]))))
  rw [h_eq_hyp_8270.ideal_log_eq_lem F] at h_step_hyp_34482
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have h_eq_hyp_9256 : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have h_eq_hyp_1620 := F.wittSubspaceDef_534
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := h_eq_hyp_1620.trans' (div_nonneg hB (by positivity))
  have h_eq_hyp_5164 : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h_eq_hyp_9256
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((h_eq_hyp_1620.trans (le_mul_of_one_le_left hL core_arithmetic_eq_lem_3242)).trans_lt (h_step_hyp_34482.trans_le h_eq_hyp_5164))

end Arithmetic2.CurveReduction
