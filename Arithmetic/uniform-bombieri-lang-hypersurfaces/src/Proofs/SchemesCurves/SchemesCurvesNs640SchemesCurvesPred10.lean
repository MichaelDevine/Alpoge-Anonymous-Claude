import Proofs.SchemesCurves.SchemesCurvesNs640IdealIdeal8
import Proofs.ArtinGalois.SchemesCurvesNs640ArtinGalois688Part2

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def IsSchemesCurvesPropPred10 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (mvpolyPolyDef_1234 π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (mvpolyPolyDef_1234 π ι W hW).hom (am l) ∣ (mvpolyPolyDef_1234 π ι W hW).hom (am m)

theorem schemes_curves_prop_of_ideal_lem_268 {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (h_step_hyp_49882 : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (coreArithmeticDef_2274 : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (core_arithmetic_eq_lem_15176 : (mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882).hom (am l) = v * f) :
    IsSchemesCurvesPropPred10 π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans h_step_hyp_49882) := by
  set val_fld_6330 := mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882 with hθ₀
  have hres := schemes_curves_eq_lem_3064 π ι (X'.basicOpen_le v) h_step_hyp_49882
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with h_step_hyp_5966
  have hθ : ∀ a : A, (mvpolyPolyDef_1234 π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_step_hyp_49882)).hom a =
      res.hom (val_fld_6330.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have h_mem_hyp_3396 : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have h_exists_hyp_276 : ∀ m, ∃ s : Γ(X', W₀), val_fld_6330.hom (am m) = s * f := by
    intro m
    have hmem : val_fld_6330.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [schemes_curves_eq_of_ideal_lem_2 J π ι W₀ h_step_hyp_49882, matrix_eq_zero_lem_168]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [coreArithmeticDef_2274, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (mvpolyPolyDef_1234 π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_step_hyp_49882)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, core_arithmetic_eq_lem_15176, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors h_mem_hyp_3396
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := h_exists_hyp_276 m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem schemes_curves_exists_of_ideal_lem_18 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ IsSchemesCurvesPropPred10 π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, h_step_hyp_17334, h_step_hyp_49882, hf, coreArithmeticDef_2274⟩ := ideal_exists_of_scheme_lem hπ.1 hx
  set val_fld_6330 := mvpolyPolyDef_1234 π ι W₀.1 h_step_hyp_49882 with hθ₀
  have h_step_hyp_44910 : ∀ m, val_fld_6330.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [schemes_curves_eq_of_ideal_lem_2 J π ι W₀ h_step_hyp_49882, matrix_eq_zero_lem_168]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have h_exists_hyp_276 : ∀ m, ∃ s : Γ(X', W₀), val_fld_6330.hom (am m) = s * f := by
    intro m
    have hmem := h_step_hyp_44910 m
    rw [coreArithmeticDef_2274, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using h_exists_hyp_276
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [coreArithmeticDef_2274]
    exact Ideal.mem_span_singleton_self f
  rw [schemes_curves_eq_of_ideal_lem_2 J π ι W₀ h_step_hyp_49882, matrix_eq_zero_lem_168, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have matrix_linear_le_lem_796 : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have h_mem_hyp_2074 : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← matrix_linear_le_lem_796]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) h_mem_hyp_2074
  rw [← hcov] at h_step_hyp_17334
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at h_step_hyp_17334
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := h_step_hyp_17334
  have hN := schemes_curves_prop_of_ideal_lem_268 matrix_eq_zero_lem_168 W₀ h_step_hyp_49882 f hf coreArithmeticDef_2274 l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have h_deriv_hyp_28 := hN.1
  rw [h0, map_zero] at h_deriv_hyp_28
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp h_deriv_hyp_28) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp h_deriv_hyp_28) b (mul_zero b)
    rw [ha, hb]
  have h_step_hyp_48100 : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom h_step_hyp_48100
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
