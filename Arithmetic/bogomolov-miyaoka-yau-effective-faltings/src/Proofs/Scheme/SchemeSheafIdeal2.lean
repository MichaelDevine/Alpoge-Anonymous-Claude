import Proofs.Scheme.SchemeSheafIdeal3
import Proofs.IntermediateField.IntermediateFieldSubmoduleIdeal2

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def schemeDef_35 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (aux_sym_9361 π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (aux_sym_9361 π ι W hW).hom (am l) ∣ (aux_sym_9361 π ι W hW).hom (am m)

theorem of_scheme_sheaf_lem_223 {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (h_step_44149 : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (aux_sym_8526 : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (aux_sym_6589 : (aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l) = v * f) :
    schemeDef_35 π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans h_step_44149) := by
  set aux_sym_10320 := aux_sym_9361 π ι W₀.1 h_step_44149 with hθ₀
  have hres := eq_of_scheme_lem_404 π ι (X'.basicOpen_le v) h_step_44149
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with h_step_5221
  have hθ : ∀ a : A, (aux_sym_9361 π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_step_44149)).hom a =
      res.hom (aux_sym_10320.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have h_step_44254 : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have h_step_32278 : ∀ m, ∃ s : Γ(X', W₀), aux_sym_10320.hom (am m) = s * f := by
    intro m
    have hmem : aux_sym_10320.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [comap_eq_of_scheme_sheaf_lem_3 J π ι W₀ h_step_44149, aux_sym_5952]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [aux_sym_8526, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (aux_sym_9361 π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_step_44149)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, aux_sym_6589, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors h_step_44254
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := h_step_32278 m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem ne_zero_of_scheme_sheaf_lem {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ schemeDef_35 π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, h_step_15301, h_step_44149, hf, aux_sym_8526⟩ := ideal_le_of_scheme_sheaf_lem_3 hπ.1 hx
  set aux_sym_10320 := aux_sym_9361 π ι W₀.1 h_step_44149 with hθ₀
  have h_step_39648 : ∀ m, aux_sym_10320.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [comap_eq_of_scheme_sheaf_lem_3 J π ι W₀ h_step_44149, aux_sym_5952]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have h_step_32278 : ∀ m, ∃ s : Γ(X', W₀), aux_sym_10320.hom (am m) = s * f := by
    intro m
    have hmem := h_step_39648 m
    rw [aux_sym_8526, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using h_step_32278
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [aux_sym_8526]
    exact Ideal.mem_span_singleton_self f
  rw [comap_eq_of_scheme_sheaf_lem_3 J π ι W₀ h_step_44149, aux_sym_5952, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have aux_sym_3753 : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have h_step_26873 : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← aux_sym_3753]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) h_step_26873
  rw [← hcov] at h_step_15301
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at h_step_15301
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := h_step_15301
  have hN := of_scheme_sheaf_lem_223 aux_sym_5952 W₀ h_step_44149 f hf aux_sym_8526 l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have h_step_51736 := hN.1
  rw [h0, map_zero] at h_step_51736
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp h_step_51736) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp h_step_51736) b (mul_zero b)
    rw [ha, hb]
  have h_step_42554 : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom h_step_42554
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end aux_sym_5167.AuxNs5459.AuxNs4539
