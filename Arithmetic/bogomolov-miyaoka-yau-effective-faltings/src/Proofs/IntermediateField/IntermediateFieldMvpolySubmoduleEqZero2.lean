import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs6467

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem eq_zero_of_submodule_lem_13 (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem aux_iff_lem_292 (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [eq_zero_of_submodule_lem_13 e hz hj.le, hj.ne]
    · simp [eq_zero_of_submodule_lem_13 e hz le_rfl]
  · rintro ⟨w, hw, aux_sym_10764, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [aux_sym_10764 j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end AuxNs6467

theorem AuxNs6467 : auxDef_9713 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M h_step_55116
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | aux_sym_8865 o j i} = {j | j < i} := fun i => Set.ext fun j => h_step_55116 j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | aux_sym_8865 o j i}), a • e i + z ∈ aux_sym_208 V 1 (G : Set W)) ↔
        AuxNs5705 G e V i a := by
    intro V i a
    rw [hA i]
    refine (AuxNs6467.aux_iff_lem_292 e (aux_sym_208 V 1 (G : Set W)) i a).trans ?_
    simp only [AuxNs5705, iff_of_finset_lem_33, SetLike.mem_coe]
  have h_step_48985 : ∀ i, e i ∉ Submodule.span K (e '' {j | aux_sym_8865 o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have h_step_2743 : AuxNs423 L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, AuxNs5705 G e V i a ↔ V.valuation a ≤ aux_decl_53 (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨h_step_48985 i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [h_step_2743]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := aux_lem_7490 (M i) V
      have hu0 := aux_ne_zero_lem_173 hu
      have aux_sym_6589 := aux_iff_lem_112.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = aux_decl_53 (M i) V := by rw [one_mul, aux_sym_6589]
      · intro ha
        rw [← aux_sym_6589] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, aux_sym_10764, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, iff_of_finset_lem_33.mpr (aux_lem_607 _ (by simpa using h1) (iff_of_finset_lem_33.mp hw)),
          fun j hj => by simp [aux_sym_10764 j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (aux_iff_lem_112.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← aux_iff_lem_112.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (aux_ne_zero_lem_173 hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have aux_sym_3246 : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := aux_ne_zero_lem_979 (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ aux_lem_4204 u).mpr hu.le
        have h_step_21571 : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((h_step_55116 j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (aux_sym_143 hw) h_step_21571
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact aux_sym_3246 i

end aux_sym_5167.AuxNs6225.AuxNs4727
