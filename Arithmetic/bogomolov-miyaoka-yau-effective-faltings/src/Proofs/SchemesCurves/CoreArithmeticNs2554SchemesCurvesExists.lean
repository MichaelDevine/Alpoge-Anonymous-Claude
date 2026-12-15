module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AlgebraicGeometry Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs858
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

def IsSchemesCurvesExistsPred112 : V.SchemesCurvesNs790 := fun _ _ _ => 0

theorem schemes_curves_mem_lem_212 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem ideal_iff_lem_38 (x : V.X) (f : V.K) : f ∈ IsAbsExistsPred368 (⊤ : V.X.IdealSheafData) x ↔ PolynomialRingsNs314 x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem schemes_curves_eq_of_ideal_lem_450 (U : V.X.affineOpens) :
    IsSumIffPred4 (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [ideal_iff_lem_38]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem ideal_prop_lem_38 (hPL : WittSubspaceNs188) (hCE : SchemesCurvesNs688) :
    IsLogAbsExistsPred14 (⊤ : V.X.IdealSheafData) (IsSchemesCurvesExistsPred112 (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := schemes_curves_mem_lem_212 x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, schemes_curves_eq_of_ideal_lem_450 U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have core_arithmetic_eq_lem_15176 : P.value_2 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.artin_galois_eq_lem_1346, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [IsSchemesCurvesExistsPred112, Pi.zero_apply, core_arithmetic_eq_lem_15176, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end SchemesCurvesNs858

open SchemesCurvesNs858 in
theorem schemes_curves_eq_lem_610 : SchemesCurvesNs858 := by
  intro hPL hCE h_poly_mem_hyp k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_eq_hyp_1326⟩ := h_poly_mem_hyp k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 => ?_⟩
  obtain ⟨C, hC⟩ := h_eq_hyp_1326 h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 (fun _ => IsSchemesCurvesExistsPred112) h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 fun _ => ideal_prop_lem_38 hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [IsSchemesCurvesExistsPred112] using hC F hr P hP T j

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
