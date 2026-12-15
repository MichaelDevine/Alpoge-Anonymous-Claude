module
public import Proofs.WittSubspace.CurveReductionWittSubspaceInf
public import Proofs.ArtinGalois.CurveReductionArtinGalois1816
public import Proofs.ArtinGalois.CurveReductionDetEqMatrix
public import Proofs.ArtinGalois.CurveReductionExpLeInf
public import Proofs.ArtinGalois.CurveReductionCardLeMatrix
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {Γ : ℕ → ℕ} {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d b : ℕ}

theorem ArtinGaloisNs2524.artin_galois_lt_of_card_lem (hΓ : IsMvpolyPolyInfPlaceLePred4 Γ) (hs : s.MatrixLinearNs220) (hb : s.CoreArithmeticNs3446 b) (hd : d ≤ b)
    {V : ArtinGaloisNs388 hT s d Unit} (hV : V.CoreArithmeticNs3446 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : ArtinGaloisNs2524 V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((jump^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : CoreArithmeticNs3170 Γ := hΓ.1
  have hH : CoreArithmeticNs3170 (jump^[7] Γ) := hG.abs_le_lem_2052 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := ArtinGaloisNs2524.artin_galois_prop_lem_1816 hG hs hb (fun _ : Unit => h) (Λ := h.IsConvexMeasureExistsPred58)
    (fun _ => rfl)
  obtain ⟨h_eq_hyp_6184, hdesc, hbase⟩ := hD ()
  obtain ⟨h_mem_hyp_1784, h_eq_hyp_5580, h_step_hyp_6248⟩ := hdesc.matrix_linear_le_lem_2 hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := ArtinGaloisNs2524.inf_place_exp_le_lem_2 s c
  have h_step_hyp_888 : ∀ l, h.prime_spectrum_fld_2 l ∈ h.IsConvexMeasureExistsPred58 := fun l => Or.inl ⟨l, rfl⟩
  have h_step_hyp_44910 : ∀ v, h.inf_place_fld_4 v ∈ h.IsConvexMeasureExistsPred58 := fun v => Or.inr ⟨v, rfl⟩
  have h7 : jump^[7] Γ b ≤ (jump^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ jump^[k] Γ b → x ≤ (jump^[7] Γ)^[3] b :=
    fun hk hx => (hG.core_arithmetic_le_lem_5392 hx hk).trans h7
  have hbb' : b ≤ (jump^[7] Γ)^[3] b := hH.core_arithmetic_le_lem_262 3 b
  have h_le_hyp_8742 : 8 * m ≤ (jump^[7] Γ)^[3] b := hH.tensor_liouville_le_lem_8 (show 8 ≤ (jump^[7] Γ)^[2] b from hH.combinatorics_graph_le_lem_30 (by norm_num)) (hH.core_arithmetic_le_lem_78 2 hmb)
  have h3 : jump^[3] Γ ((jump^[7] Γ)^[3] b) ≤ (jump^[7] Γ)^[4] b := hG.core_arithmetic_le_lem_6656 (by norm_num) le_rfl
  have h5 : jump^[5] Γ b ≤ (jump^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.core_arithmetic_le_lem_6656 (k := 5) (i := 0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have h_step_hyp_5782 : jump^[3] Γ ((jump^[7] Γ)^[3] b) ≤ (jump^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have h_le_hyp_9670 : ((jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((jump^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 h_step_hyp_5782
  have h_le_hyp_5668 : ((jump^[5] Γ b : ℕ) : ℝ) * (jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) ≤ ((jump^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.tensor_liouville_le_lem_8 h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).polynomial_rings_le_lem_1932
  have h_mvpoly_poly_eq_hyp_2 : (0 : ℝ) < jump^[3] Γ ((jump^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.abs_le_lem_2052 3).core_arithmetic_le_lem_36 _)
  have hSK : (V.X ()).size * (jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left h_le_hyp_9670 hS).trans ((mul_comm _ _).le.trans hlt)
  have h_step_hyp_5864 : (jump^[5] Γ b : ℕ) * (V.X ()).size * (jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h_le_hyp_5668 hS).trans hlt
  have hlt' := CoreArithmeticNs970.witt_subspace_prop_of_inf_place_fin_place_lem hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.matrix_linear_le_lem_14 ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (ArtinGaloisNs1850.card_le_of_matrix_lem_2 hG hb _))
    ((ArtinGaloisNs1850.artin_galois_prop_lem_2352 hG hb h.IsConvexMeasureExistsPred58 hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) h_eq_hyp_6184
    ⟨hbase.mono (hj (by norm_num) le_rfl), h_mem_hyp_1784.mono h7, fun _ _ => nat_deg_le_lem_276 _, fun _ _ => nat_deg_le_lem_276 _⟩
    (fun f z hz => (h_eq_hyp_5580 f z hz).trans h7) (fun f => (h_step_hyp_6248 f).trans h7)
    (fun v => ⟨_, h_step_hyp_44910 v⟩) (fun w => ⟨_, h_step_hyp_888 w.maximalIdeal⟩)
    ((SchemesCurvesNs262.artin_galois_le_lem_2236 _).trans ((le_div_iff₀ h_mvpoly_poly_eq_hyp_2).2 hSK))
    (fun w z hz => by
      have := (hdesc.core_arithmetic_eq_lem_22520 (h_step_hyp_888 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.exp_le_of_inf_place_lem_14 hG hb hc (h_step_hyp_44910 v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ h_mvpoly_poly_eq_hyp_2).2 h_step_hyp_5864)))
  have hU := h.val_fld_1548
  have hq := h.q_pos
  rw [finrank_log_eq_of_inf_place_fin_place_lem_2 hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.core_arithmetic_eq_lem_22520 (h_step_hyp_888 w.maximalIdeal)).2) (fun v => (hc' hdesc (h_step_hyp_44910 v)).2)] at hlt'
  have diff_on_diff_exists_lem_8 : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [diff_on_diff_exists_lem_8] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have h_le_hyp_10098 : (8 * m : ℝ) ≤ (jump^[7] Γ)^[3] b := by exact_mod_cast h_le_hyp_8742
  have h_abs_hyp_162 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_eq_hyp_5164 : V.J () / ((jump^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((jump^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.matrix_linear_le_lem_14 ()]) (by linarith) h_le_hyp_10098
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((jump^[7] Γ)^[3] b : ℕ) = B at hlt' h_eq_hyp_5164
  linarith only [hlt', h_eq_hyp_5164, mul_le_mul_of_nonneg_right hfr hlq, h.log_le_fld_80]

end Arithmetic2.CurveReduction
