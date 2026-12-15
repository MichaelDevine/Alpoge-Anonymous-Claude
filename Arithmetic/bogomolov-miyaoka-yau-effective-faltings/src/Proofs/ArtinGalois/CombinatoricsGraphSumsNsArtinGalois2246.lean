import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.CoreArithmetic.WittSubspaceLawsNs2Done

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial EffectiveForm
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem artin_galois_prop_lem_2246 (h_log_le_hyp_870 : SmoothCurve.SchemesCurvesStruct40) (hPL : WittSubspaceNs188) (h_step_hyp_23044 : IsLinIndepSubmoduleExistsPred2) (h_le_hyp_5486 : IsArtinGaloisExistsPred8)
    (h_step_hyp_15928 : ArtinGaloisDefsNs) : IsFinrankIffPred6 := by
  obtain ⟨c₁, t₁, h_step_hyp_23044⟩ := h_step_hyp_23044
  refine ⟨fun p => c₁ (p.1, (p.1 + 1) ^ 2, 1, p.2.1, p.2.2), by fun_prop, fun N₀ g ε hε => ?_⟩
  obtain ⟨A, e₁, hA⟩ := h_step_hyp_23044 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, e₁, ?_⟩
  clear e₁
  intro F K _ _ _ _ _ _ C j h_step_hyp_54716 n P X s b V h_step_hyp_56674 h_step_hyp_51434 h_step_hyp_49500 h hh
  obtain ⟨f, Z, hf, h_mem_hyp_2074, hV⟩ := h_step_hyp_49500
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f h_step_hyp_51434 hf h_mem_hyp_2074
  obtain ⟨E, _, _, _, hFE, h_step_hyp_29334⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', h_step_hyp_53070, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hZ' E hFE (fun a ha => h_step_hyp_29334 a (by simp [ha])) T
  have mvpoly_poly_ideal_exists_lem_42 := hV E T (fun a ha => h_step_hyp_29334 a (by simp [ha]))
  let _ : Algebra F E := (ArtinGaloisNs884.IsCoreArithmeticEqPred10 hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := ArtinGaloisNs884.artin_galois_eq_lem_1394 hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := h_log_le_hyp_870 F E C
  obtain ⟨j', h_step_hyp_49216, h_le_hyp_5416⟩ := h_step_hyp_15928 F K C j h_step_hyp_54716 n P h_step_hyp_56674 E C' p hcomp hp
  have hXE : P.WittSubspaceNs42 E X.x := by
    intro σ hσ
    apply h_step_hyp_51434.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (h_le_hyp_5416 _).1 hXE
  have hvol := (h_le_hyp_5486 E K C' j' h_step_hyp_49216 X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have h_closed_hyp_32 : {y | P.WittSubspaceNs42 E y} = Set.range j' := Set.ext h_le_hyp_5416
  rw [h_closed_hyp_32] at h_step_hyp_53070
  have hle := hvol g f γ γ' h_step_hyp_53070
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceLawsNs2

theorem artin_galois_eq_lem_5424 : IsWittSubspaceEqPred950 := fun g l =>
  CombinatoricsGraphSumsNs2.artin_galois_prop_lem_2246 g.change g.place l (SchemesCurvesNs336 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.place g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_5086 g.val_fld_4454 g.val_fld_5466
    g.val_fld_6662 (ArtinGaloisNs886 g.scheme_eq_lem_210)) (ArtinGaloisNs2360 g.scheme_eq_lem_210 g.place)

end Arithmetic2.EffectiveForm
