module
public import Proofs.WittSubspace.CurveReductionInfPlaceFin
public import Proofs.WittSubspace.CurveReductionFinrankLogEq
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart12
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart14
public import Proofs.WittSubspace.CurveReductionWittSubspaceLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem ArtinGaloisNs2524.artin_galois_exists_lem_362 (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hs : s.MatrixLinearNs220) {V : ArtinGaloisNs388 hT s d Ω}
    {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (ArtinGaloisNs1850 s)}
    (h : ∀ o, ArtinGaloisNs2524 V pivot A c δ o) (hΛ : ∀ o, (h o).IsConvexMeasureExistsPred58 = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := ArtinGaloisNs2524.artin_galois_prop_lem_190 hs h hΛ
  obtain ⟨c', h_poly_hyp_90, hc'⟩ := ArtinGaloisNs2524.inf_place_exp_le_lem_2 s c
  obtain ⟨ρ₀, h_le_hyp_2296, hρ⟩ := CoreArithmeticNs970.inf_place_fin_place_exists_of_finrank_lem h_step_hyp_56518 (fun o => (V.X o).finrank_eq) V.matrix_linear_le_lem_14
    (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min h_le_hyp_2296 (div_pos h_le_hyp_2296 h_poly_hyp_90), fun o hsize => ?_⟩
  have matrix_eq_zero_lem_168 := V.matrix_linear_le_lem_14 o
  have h_step_hyp_888 : ∀ l, (h o).prime_spectrum_fld_2 l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have h_step_hyp_44910 : ∀ v, (h o).inf_place_fld_4 v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have h_le_hyp_4246 : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have h_step_hyp_32308 : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ h_poly_hyp_90] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, h_step_hyp_44910 v⟩) (fun w => ⟨_, h_step_hyp_888 w.maximalIdeal⟩)
    ((SchemesCurvesNs262.artin_galois_le_lem_2236 _).trans h_le_hyp_4246)
    (fun w z hz => by
      have := ((hD o).2.core_arithmetic_eq_lem_22520 (h_step_hyp_888 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (h_step_hyp_44910 v)).1 z hz).trans (Real.exp_le_exp.2 h_step_hyp_32308))
  have hU := (h o).val_fld_1548
  have hq := (h o).q_pos
  rw [finrank_log_eq_of_inf_place_fin_place_lem_2 hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.core_arithmetic_eq_lem_22520 (h_step_hyp_888 w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (h_step_hyp_44910 v)).2)] at hlt
  have diff_on_diff_exists_lem_8 : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [diff_on_diff_exists_lem_8] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).log_le_fld_80
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def ArtinGaloisNs2524.core_arithmetic_prop_of_inj_lem {V : ArtinGaloisNs388 hT s d Ω} {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : ArtinGaloisNs2524 V pivot A c δ o.1) :
    ArtinGaloisNs2524 (V.tensorLiouvilleDef_10 Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  prime_spectrum_fld_2 := h.prime_spectrum_fld_2
  inf_place_fld_4 := h.inf_place_fld_4
  q_pos := h.q_pos
  val_fld_1548 := h.val_fld_1548
  convex_measure_ne_zero_lem_172 := h.convex_measure_ne_zero_lem_172
  log_eventually_lem_2 := h.log_eventually_lem_2
  log_le_lem_702 := h.log_le_lem_702
  prop_fld_1630 := h.prop_fld_1630
  log_le_fld_80 := h.log_le_fld_80
  matrix_linear_le_lem_1096 := h.matrix_linear_le_lem_1096
  prop_fld_998 := h.prop_fld_998
  prop_fld_1232 := h.prop_fld_1232

theorem ArtinGaloisNs388.exp_exists_lem_8 (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hs : s.MatrixLinearNs220) (V : ArtinGaloisNs388 hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.exp_exists_lem_10 hδ
  obtain ⟨ρ, hρ, hP⟩ := witt_subspace_exists_lem_156 (S := Fin (coreArithmeticDef_1262 s.σ.g 4) × Set (ArtinGaloisNs1850 s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : ArtinGaloisNs2524 V pl.1 A c δ o, h.IsConvexMeasureExistsPred58 = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ h_le_hyp_794 hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right h_le_hyp_794 (by linarith [V.matrix_linear_le_lem_14 o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := ArtinGaloisNs2524.artin_galois_exists_lem_362 h_step_hyp_56518 hs (V := V.tensorLiouvilleDef_10 Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : ArtinGaloisNs2524 V pl.1 A c δ o, h.IsConvexMeasureExistsPred58 = pl.2}) =>
          ArtinGaloisNs2524.core_arithmetic_prop_of_inj_lem (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun IsMvpolyPolyLtPred4 matrix_linear_eq_lem_8968 => by obtain rfl : IsMvpolyPolyLtPred4 = pl := matrix_linear_eq_lem_8968; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.IsConvexMeasureExistsPred58) ⟨o, hc, rfl⟩ hsize

end Arithmetic2.CurveReduction
