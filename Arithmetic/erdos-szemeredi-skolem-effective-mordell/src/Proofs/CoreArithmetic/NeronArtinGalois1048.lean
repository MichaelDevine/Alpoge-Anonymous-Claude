module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron

open NumberField IsDedekindDomain Module CoreArithmeticNs3868
open scoped Nat

namespace CoreArithmeticNs1430

theorem artin_galois_prop_lem_1048 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : AbelianHeightsNs168 L K g} {H H' : ℝ} (h : IsAbelianHeightsEqPred10 m H) (le : H ≤ H') : IsAbelianHeightsEqPred10 m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem core_arithmetic_le_lem_152 (D d : ℕ) :
    0 ≤ logDef_76 D d ∧ logDef_76 D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold logDef_76
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem polynomial_rings_le_lem_68 {h B h_step_hyp_58464 X MatrixLinearNs1104 E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * h_step_hyp_58464 + c₁)
    (hΔ : h_step_hyp_58464 ≤ k * X + MatrixLinearNs1104) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ MatrixLinearNs1104) (hCE : MatrixLinearNs1104 ≤ E) (hc₁ : 0 ≤ c₁) (h_card_hyp_30 : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by positivity
  have hR : 0 ≤ B * MatrixLinearNs1104 + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * MatrixLinearNs1104 + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * MatrixLinearNs1104 + c₁)) * (d * k) = B * X * k + (B * MatrixLinearNs1104 + c₁) * (d * k) := by
      field_simp
    have h₁ : B * h_step_hyp_58464 ≤ B * (k * X + MatrixLinearNs1104) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * MatrixLinearNs1104 + c₁ ≤ (B * MatrixLinearNs1104 + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have h_step_hyp_35208 : B * MatrixLinearNs1104 ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end CoreArithmeticNs1430

open CoreArithmeticNs1430 in
public theorem core_arithmetic_eq_lem_16316 : CoreArithmeticNs1430 := by
  intro h_step_hyp_8128 h_step_hyp_6248 h_step_hyp_33556 h_step_hyp_18522 h_step_hyp_7706 hdisc hrel M₁ M₂ C₁ C₂ hθ polynomial_rings_eq_of_mvpoly_poly_lem_560 n K _ A mvpoly_poly_log_height_exists_lem_14 S hS m hm
  obtain ⟨_, h_step_hyp_27092⟩ := hθ A.dim n
  obtain ⟨_, h_step_hyp_30618⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 A.dim
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← h_step_hyp_22732]; positivity
  have h_dvd_hyp_98 : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← h_step_hyp_22732, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← h_step_hyp_22732]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← h_step_hyp_22732]; ring⟩
  obtain ⟨_, h_step_hyp_24042⟩ := h_step_hyp_33556 M hM h_dvd_hyp_98 A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, h_step_hyp_61992, h_step_hyp_50694⟩ := id mvpoly_poly_log_height_exists_lem_14
  obtain ⟨L, _, _, _, j, i, y, h_step_hyp_49662, IsPolyCoeffNatDegLePred6, hi, hy, hζ, h_exists_hyp_262, hunr⟩ :=
    h_step_hyp_24042 K A σ Ω S rfl rfl h_step_hyp_61992 h_step_hyp_50694 hS
  haveI := h_step_hyp_49662
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := h_step_hyp_18522 M hM h_dvd_hyp_98 K A σ Ω h_step_hyp_61992 h_step_hyp_50694 L j i y hi hy h_exists_hyp_262
  obtain ⟨m', h_step_hyp_46074, hcoeff, h_mem_hyp_368⟩ :=
    h_step_hyp_7706 A.dim K L A.SchemesCurvesStruct8 (mvpolyPolyDef_804 hM ρ) ψ hψ m
  have hm' : m'.Regular2 := fun s => by rw [h_mem_hyp_368]; exact hm _
  have hc : IsAbelianHeightsExistsPred228 m := h_step_hyp_6248 n K A mvpoly_poly_log_height_exists_lem_14 S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    h_step_hyp_8128 A.dim K L A.SchemesCurvesStruct8 (mvpolyPolyDef_804 hM ρ) ψ m m' hψ h_step_hyp_46074 hcoeff h_mem_hyp_368
  obtain ⟨U, t, u, N, h_step_hyp_22250⟩ := id h_step_hyp_50694
  have hr := hrel M hM h_dvd_hyp_98 K A σ Ω U t u N h_step_hyp_61992 h_step_hyp_22250 L j i y hi hy h_exists_hyp_262
  have hst := h_step_hyp_30618 M hM h2 Ω h_step_hyp_61992 L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := h_step_hyp_27092 M hM h1 Ω h_step_hyp_61992 L i y hy
  obtain ⟨D, h_step_hyp_8568⟩ : ∃ D, artinGaloisDef_1314 M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [h_step_hyp_8568] at IsPolyCoeffNatDegLePred6 hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl IsPolyCoeffNatDegLePred6 S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have h_mem_hyp_2086 : 0 < finrank ℚ L := Module.finrank_pos
  have h_lt_hyp_660 : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have h_lt_hyp_842 : 0 < finrank ℚ K := Module.finrank_pos
  have h_le_hyp_1704 : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6
  have h_card_hyp_30 : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_hyp_1704))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := core_arithmetic_le_lem_152 D (finrank ℚ K)
  refine artin_galois_prop_lem_1048 (hdn _ hst) ?_
  simp only [schemesCurvesDef_788, h_step_hyp_22732, h_step_hyp_8568]
  push_cast
  exact polynomial_rings_le_lem_68 hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast h_lt_hyp_842)
    (by exact_mod_cast h_lt_hyp_660) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) h_card_hyp_30

end Arithmetic2.AbelianHeights.Neron
