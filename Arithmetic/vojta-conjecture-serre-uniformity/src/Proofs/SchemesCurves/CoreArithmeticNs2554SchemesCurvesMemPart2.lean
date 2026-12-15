module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AlgebraicGeometry CategoryTheory Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs508
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} (Y : V.X.IdealSheafData)

theorem schemes_curves_mem_lem_384 {U U' : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1) (h_eq_hyp_1782 : x ∈ U'.1)
    {a : Γ(V.X, U'.1)} (ha : a ∈ Y.ideal U') :
    V.X.presheaf.germ U'.1 x h_eq_hyp_1782 a ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom := by
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 x ⟨hxU, h_eq_hyp_1782⟩
  have hWU : V.X.affineBasicOpen f ≤ U := V.X.basicOpen_le f
  have h_le_hyp_13874 : V.X.affineBasicOpen f ≤ U' := by
    show V.X.basicOpen f ≤ U'.1
    rw [hfg]
    exact V.X.basicOpen_le g
  have h₁ := Y.ideal_le_comap_ideal h_le_hyp_13874 ha
  rw [Ideal.mem_comap, ← Y.map_ideal hWU] at h₁
  have h₂ := Ideal.mem_map_of_mem (V.X.presheaf.germ (V.X.affineBasicOpen f).1 x hxf).hom h₁
  rw [Ideal.map_map] at h₂
  convert h₂ using 2
  · exact RingHom.ext fun s ↦
      (V.X.presheaf.germ_res_apply (homOfLE (show (V.X.affineBasicOpen f).1 ≤ U.1 from hWU)) x hxf s).symm
  · exact (V.X.presheaf.germ_res_apply (homOfLE (show (V.X.affineBasicOpen f).1 ≤ U'.1 from h_le_hyp_13874)) x hxf a).symm


theorem schemes_curves_exists_lem_274 {U : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1)
    {z : V.X.presheaf.stalk x} (hz : z ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom) :
    ∃ (W : V.X.affineOpens) (hxW : x ∈ W.1), ∃ a ∈ Y.ideal W, V.X.presheaf.germ W.1 x hxW a = z := by
  let _ : Algebra Γ(V.X, U.1) (V.X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (V.X.presheaf.stalk x)).mp hz
  have artin_galois_eq_lem_9628 : IsUnit (V.X.presheaf.germ U.1 x hxU s) :=
    IsLocalization.map_units (V.X.presheaf.stalk x) (⟨s, hs⟩ : (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  have hxs : x ∈ (V.X.affineBasicOpen s).1 := (V.X.mem_basicOpen s x hxU).mpr artin_galois_eq_lem_9628
  have hWU : (V.X.affineBasicOpen s).1 ≤ U.1 := V.X.basicOpen_le s
  have h_step_hyp_13802 : IsUnit (V.X.presheaf.map (homOfLE hWU).op s) := V.X.toRingedSpace.isUnit_res_basicOpen s
  obtain ⟨u, hu⟩ : ∃ u : Γ(V.X, (V.X.affineBasicOpen s).1),
      u * V.X.presheaf.map (homOfLE hWU).op s = 1 := h_step_hyp_13802.exists_left_inv
  refine ⟨V.X.affineBasicOpen s, hxs, u * V.X.presheaf.map (homOfLE hWU).op a,
    Ideal.mul_mem_left _ _ (Y.ideal_le_comap_ideal (U := V.X.affineBasicOpen s) hWU ha), ?_⟩
  have hres : ∀ b : Γ(V.X, U.1), V.X.presheaf.germ (V.X.affineBasicOpen s).1 x hxs
      (V.X.presheaf.map (homOfLE hWU).op b) = V.X.presheaf.germ U.1 x hxU b := fun b ↦
    V.X.presheaf.germ_res_apply (homOfLE hWU) x hxs b
  have h₁ : V.X.presheaf.germ (V.X.affineBasicOpen s).1 x hxs u * V.X.presheaf.germ U.1 x hxU s = 1 := by
    rw [← hres, ← map_mul]
    exact (congrArg _ hu).trans (map_one _)
  have e' : z * V.X.presheaf.germ U.1 x hxU s = V.X.presheaf.germ U.1 x hxU a := e
  rw [map_mul, hres, ← e', mul_left_comm, h₁, mul_one]

theorem schemes_curves_iff_lem_10 {U : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1) {f : V.K} :
    f ∈ IsAbsExistsPred368 Y x ↔ ∃ z ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom,
      algebraMap (V.X.presheaf.stalk x) V.K z = f := by
  constructor
  · rintro ⟨U', h_eq_hyp_1782, a, ha, rfl⟩
    exact ⟨_, schemes_curves_mem_lem_384 Y hxU h_eq_hyp_1782 ha, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨W, hxW, a, ha, rfl⟩ := schemes_curves_exists_lem_274 Y hxU hz
    exact ⟨W, hxW, a, ha, rfl⟩

theorem schemes_curves_prop_of_ideal_lem_290 {U : V.X.affineOpens} [Nonempty U.1] {n : ℕ} {a : Fin n → Γ(V.X, U.1)}
    (ha : Ideal.span (Set.range a) = Y.ideal U) :
    IsSumIffPred4 Y U fun i ↦ V.X.germToFunctionField U.1 (a i) := by
  intro x hxU f
  rw [schemes_curves_iff_lem_10 Y hxU, ← ha, Ideal.map_span, ← Set.range_comp]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    refine ⟨fun i ↦ algebraMap _ V.K (c i), fun i ↦ ⟨c i, rfl⟩, ?_⟩
    simp [map_sum, Scheme.algebraMap_germ_eq_germToFunctionField (hx := hxU)]
  · rintro ⟨c, hc, rfl⟩
    choose s hs using hc
    refine ⟨∑ i, s i * V.X.presheaf.germ U.1 x hxU (a i),
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨s, rfl⟩, ?_⟩
    simp [map_sum, hs, Scheme.algebraMap_germ_eq_germToFunctionField (hx := hxU)]

theorem schemes_curves_eq_lem_3436 (U : V.X.affineOpens) : (Y.ideal U).FG := by
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  have : IsNoetherianRing Γ(V.X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact IsNoetherian.noetherian _

def IsSchemesCurvesLePred26 {n : ℕ} (g : Fin n → V.K) (i : ℕ) : V.K := if hi : i < n then g ⟨i, hi⟩ else 0

theorem schemes_curves_prop_lem_1122 {U : V.X.affineOpens} {n : ℕ} {g : Fin n → V.K}
    (hg : IsSumIffPred4 Y U g) {m : ℕ} (hm : n ≤ m) :
    IsSumIffPred4 Y U fun i : Fin m ↦ IsSchemesCurvesLePred26 g i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro x hxU f
  rw [hg x hxU f]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Fin.append c 0, fun i ↦ Fin.addCases (by simpa using hc) (fun _ ↦ ⟨0, by simp⟩) i, ?_⟩
    simp [Fin.sum_univ_add, IsSchemesCurvesLePred26]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ c (Fin.castAdd d i), fun i ↦ hc _, ?_⟩
    simp [Fin.sum_univ_add, IsSchemesCurvesLePred26]

end SchemesCurvesNs508

open SchemesCurvesNs508 in
theorem ideal_supp_scheme_eq_lem_4 : SchemesCurvesNs508 := by
  intro k _ V Y
  refine ⟨fun hY hs ↦ hY (Scheme.IdealSheafData.support_eq_top_iff.mp hs), fun U ↦ ?_⟩
  by_cases hU : Nonempty U.1
  · obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (schemes_curves_eq_lem_3436 Y U)
    refine ⟨n, IsSchemesCurvesLePred26 fun i ↦ V.X.germToFunctionField U.1 (a i), fun i hi ↦ ?_, fun m hm ↦
      schemes_curves_prop_lem_1122 Y (schemes_curves_prop_of_ideal_lem_290 Y ha) hm⟩
    simp [IsSchemesCurvesLePred26, Nat.not_lt.mpr hi]
  · exact ⟨0, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ x hx ↦ (hU ⟨⟨x, hx⟩⟩).elim⟩
end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
