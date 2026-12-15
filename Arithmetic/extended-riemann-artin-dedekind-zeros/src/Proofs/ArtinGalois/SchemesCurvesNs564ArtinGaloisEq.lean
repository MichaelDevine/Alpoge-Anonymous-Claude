module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs592ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs592ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs592ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_832 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 w) := by
  intro κ k
  obtain ⟨k', c₁, h_step_hyp_18912⟩ := card_le_lem_1156 (L := L) (κ + 1) k
  obtain ⟨c₂, h_step_hyp_33862⟩ := artin_galois_prop_lem_808 hH k'
  obtain ⟨c₃, h_step_hyp_23190⟩ := artin_galois_le_lem_2484 (L := L)
  obtain ⟨c₄, h_le_hyp_8244⟩ := artin_galois_eq_zero_lem_204 (L := L) κ
  obtain ⟨h_step_hyp_20200, h_step_hyp_39358⟩ := ArtinGaloisNs592.card_le_lem_576 (L := L)
  obtain ⟨c₆, h_lt_hyp_576⟩ := ArtinGaloisNs592.artin_galois_eq_zero_lem_1010 hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_step_hyp_20200 c₆)))), ?_⟩
  intro E hE F hM w j hw1 h_eq_hyp_1886
  refine ⟨?_, h_lt_hyp_576 E (ConvexMeasureSitesNs2.mono (by simp) hE) F hM w j hw1 h_eq_hyp_1886⟩
  obtain ⟨h_eq_hyp_5914, h_step_hyp_57970, -, -⟩ := h_step_hyp_23190 E (ConvexMeasureSitesNs2.mono (by simp) hE) F
  obtain ⟨h_step_hyp_43578, -⟩ := h_step_hyp_33862 E (ConvexMeasureSitesNs2.mono (by simp) hE) F
  obtain ⟨h_step_hyp_62602, -, h_step_hyp_16176⟩ := h_le_hyp_8244 E (ConvexMeasureSitesNs2.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, h_step_hyp_34696, h_step_hyp_12768⟩ := h_step_hyp_39358 E (ConvexMeasureSitesNs2.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.prop_fld_1336
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have h_mem_hyp_2948 : (F.m : ℝ) ≤ E.Z := F.prop_fld_72
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have h_le_hyp_5428 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h_le_hyp_14548 : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have h_step_hyp_53842 : E.IsArtinGaloisPropPred54 (fun _ : Unit => E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 ((artin_galois_prop_lem_638 F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := h_step_hyp_18912 E (ConvexMeasureSitesNs2.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω))
    (F.CoreArithmeticNs1612 w) hcard h_mem_hyp_2948 h_le_hyp_5428 (fun _ => h_eq_hyp_5914 F.c (by simp) F.q (by simp)) (fun _ => h_step_hyp_43578)
    (fun _ => h_step_hyp_57970 F.q (by simp)) h_step_hyp_53842 h_step_hyp_34696 (fun _ => h_step_hyp_12768) h_step_hyp_62602 h_step_hyp_16176 (ArtinGaloisNs592.artin_galois_ne_lem_162 E F w j h_eq_hyp_1886)
  have hsum : E.artinGaloisDef_332 (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) = F.coreArithmeticDef_926 j := by
    simp only [artinGaloisDef_332, Finset.univ_unique, convex_measure_mem_lem_64, ArtinGaloisNs3050.coreArithmeticDef_926]
  rw [hsum] at key
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564

end
