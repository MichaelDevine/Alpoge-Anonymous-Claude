import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs1532

theorem core_arithmetic_exists_lem_6 {k K : Type} [Field k] [Field K] [Algebra k K] (h : IsArtinGaloisExistsPred16 k K)
    (P : ValuationSubring K) (hP : P ∈ card_le_lem_860 k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ coeff_ne_zero_of_val_lem)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem abs_le_lem_12 {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra coeff_ne_zero_of_val_lem
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle coeff_ne_zero_of_val_lem))

end CoreArithmeticNs1532

theorem core_arithmetic_eq_lem_13086 : IsCoreArithmeticEqPred1562 := by
  intro hPl h_step_hyp_36616 h_step_hyp_7826 h_le_hyp_10214 h_step_hyp_56674 F _ _ C
  obtain ⟨e, he⟩ := h_step_hyp_56674 F C
  obtain ⟨h_step_hyp_31830, e', matrix_linear_eq_zero_lem_1192⟩ := h_le_hyp_10214 F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field h_step_hyp_31830
  have coeff_ne_zero_of_val_lem : ∀ x : C.CoreArithmeticNs62, (e x).1 ≠ ⊤ := fun x => CoreArithmeticNs1532.core_arithmetic_exists_lem_6 h_step_hyp_31830 _ (e x).2
  have h_step_hyp_14294 : ∀ (x : C.CoreArithmeticNs62) (f : C.field), f ∈ (e x).1 ↔ f ∈ localRing x.polynomial_rings_prop_lem_22 := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (h_step_hyp_36616 F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (coeff_ne_zero_of_val_lem x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (h_step_hyp_14294 x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (h_step_hyp_36616 F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := h_step_hyp_14294 (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.polynomial_rings_prop_lem_22 with h_step_hyp_12596
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((matrix_linear_eq_zero_lem_1192 y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (matrix_linear_eq_zero_lem_1192 y).2 (hy ▸ coeff_ne_zero_of_val_lem x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, h_step_hyp_7254, -⟩ := h_step_hyp_7826 F C.X C.hom U hgU
    have h_step_hyp_59630 : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((h_step_hyp_14294 x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (CoreArithmeticNs1532.abs_le_lem_12 P _ (coeff_ne_zero_of_val_lem x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (h_step_hyp_14294 x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ submoduleDef_2 U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [h_step_hyp_7254]
      constructor
      · intro hf P hP h_eq_hyp_6708
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (h_step_hyp_59630 P hP).1 h_eq_hyp_6708
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (matrix_linear_eq_zero_lem_1192 (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (matrix_linear_eq_zero_lem_1192 z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((h_step_hyp_59630 _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := submoduleDef_2 U
        mul_mem' := fun {a b} ha hb =>
          (h_step_hyp_7254 _).2 fun z hz => mul_mem ((h_step_hyp_7254 a).1 ha z hz) ((h_step_hyp_7254 b).1 hb z hz)
        one_mem' := (h_step_hyp_7254 _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (h_step_hyp_7254 _).2 fun z hz => add_mem ((h_step_hyp_7254 a).1 ha z hz) ((h_step_hyp_7254 b).1 hb z hz)
        zero_mem' := (h_step_hyp_7254 _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have h_closed_hyp_32 : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold regularOff
    rw [h_closed_hyp_32, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end Arithmetic2.SmoothCurve
