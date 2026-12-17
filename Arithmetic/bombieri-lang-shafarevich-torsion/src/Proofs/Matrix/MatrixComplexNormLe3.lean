module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero2
public import Proofs.Measure.MeasureIntegralMatrixLe2
public import Proofs.Matrix.MatrixSubfieldComplexEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex

variable {g M : ℕ}

private theorem aux_le_lem_10526 {m : auxDef_8359 g → ℤ} (hm : AuxNs2141 m) (p : auxDef_8359 g) :
    |m p| ≤ aux_sym_5547 m := by
  have hdiag : ∀ j, 0 ≤ m (auxDef_12882 j) := fun j => by
    have h := hm (auxDef_12882 j)
    change 2 * |m (auxDef_12882 j)| ≤ m (auxDef_12882 j) + m (auxDef_12882 j) at h
    linarith [abs_nonneg (m (auxDef_12882 j)), le_abs_self (m (auxDef_12882 j))]
  have hle : ∀ j, m (auxDef_12882 j) ≤ aux_sym_5547 m := fun j =>
    Finset.single_le_sum (f := fun k => m (auxDef_12882 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem aux_eq_lem_6113 (m m' : auxDef_8359 g → ℤ) :
    aux_sym_5547 (m + m') = aux_sym_5547 m + aux_sym_5547 m' := by
  simp [aux_sym_5547, Finset.sum_add_distrib]

private theorem eq_of_complex_lem_827 (d d' : ℕ) (m m' : auxDef_8359 g → ℤ) (x : optionDef_95 g → ℂ) :
    complexDef_264 M (d + d') (m + m') x = complexDef_264 M d m x * complexDef_264 M d' m' x := by
  simp only [complexDef_264, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem sum_eq_of_finset_lem_33 (hM : 0 < M) {F G : aux_sym_765 g} {d d' : ℕ} (hF : AuxNs3064 ⊤ M F)
    (hG : AuxNs3064 ⊤ M G) (h_step_23571 : AuxNs6355 d F) (h_step_21523 : AuxNs6355 d' G) (m : auxDef_8359 g → ℤ)
    (s : Finset (auxDef_8359 g → ℤ))
    (hs : ∀ m₁, AuxNs2141 m₁ → AuxNs2141 (m - m₁) → m₁ ∈ s) :
    measureIntegralLinearMapDef M (d + d') m (F * G) = ∑ m₁ ∈ s, measureIntegralLinearMapDef M d m₁ F * measureIntegralLinearMapDef M d' (m - m₁) G := by
  let T : Set ((ℕ × (auxDef_8359 g → ℤ)) × (ℕ × (auxDef_8359 g → ℤ))) :=
    {p | AuxNs2141 p.1.2 ∧ AuxNs2141 p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ aux_sym_5547 (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have aux_sym_903 := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : auxDef_8359 g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((aux_sym_903.prod aux_sym_903).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := aux_le_lem_2018 h₁
    have t₂ := aux_le_lem_2018 h₂
    rw [aux_eq_lem_6113] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((aux_le_lem_10526 h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((aux_le_lem_10526 h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : aux_sym_1936 g,
      HasSum (fun i : T => measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * measureIntegralLinearMapDef M i.1.2.1 i.1.2.2 G *
        complexDef_264 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * measureIntegralLinearMapDef M i.1.2.1 i.1.2.2 G *
        complexDef_264 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨h_step_36299, hFn⟩ := hF.norm_of_subfield_complex_lem hM x
    obtain ⟨h_step_48548, h_step_49339⟩ := hG.norm_of_subfield_complex_lem hM x
    let aux_sym_5389 : ℕ × (auxDef_8359 g → ℤ) → ℂ := fun q => measureIntegralLinearMapDef M q.1 q.2 F * complexDef_264 M q.1 q.2 x.1
    let aux_sym_1876 : ℕ × (auxDef_8359 g → ℤ) → ℂ := fun q => measureIntegralLinearMapDef M q.1 q.2 G * complexDef_264 M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (auxDef_8359 g → ℤ)) × (ℕ × (auxDef_8359 g → ℤ)) => aux_sym_5389 p.1 * aux_sym_1876 p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := aux_sym_5389) (g := aux_sym_1876) h_step_36299 h_step_48548 (summable_mul_of_summable_norm (f := aux_sym_5389) (g := aux_sym_1876) hFn h_step_49339)
    have hnorm : Summable fun p : (ℕ × (auxDef_8359 g → ℤ)) × (ℕ × (auxDef_8359 g → ℤ)) => ‖aux_sym_5389 p.1 * aux_sym_1876 p.2‖ :=
      Summable.mul_norm (f := aux_sym_5389) (g := aux_sym_1876) hFn h_step_49339
    have hsupp : Function.support
        (fun p : (ℕ × (auxDef_8359 g → ℤ)) × (ℕ × (auxDef_8359 g → ℤ)) => aux_sym_5389 p.1 * aux_sym_1876 p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change measureIntegralLinearMapDef M p.1.1 p.1.2 F * complexDef_264 M p.1.1 p.1.2 x.1 * aux_sym_1876 p.2 = 0
        rw [hF.eq_zero_of_subfield_complex_lem hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change aux_sym_5389 p.1 * (measureIntegralLinearMapDef M p.2.1 p.2.2 G * complexDef_264 M p.2.1 p.2.2 x.1) = 0
        rw [hG.eq_zero_of_subfield_complex_lem hM _ h, zero_mul, mul_zero]
    have h_step_12338 : ∀ i : T, measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * measureIntegralLinearMapDef M i.1.2.1 i.1.2.2 G *
        complexDef_264 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = aux_sym_5389 i.1.1 * aux_sym_1876 i.1.2 := by
      intro i
      simp only [aux_sym_5389, aux_sym_1876]
      rw [eq_of_complex_lem_827]
      ring
    have aux_sym_6589 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [h_step_12338, aux_sym_6589]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [sum_eq_of_complex_norm_lem (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (auxDef_8359 g → ℤ)) × (ℕ × (auxDef_8359 g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      measureIntegralLinearMapDef M p.1.1 p.1.2 F * measureIntegralLinearMapDef M p.2.1 p.2.2 G else 0
  have h_step_54852 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.eq_zero_of_subfield_complex_lem hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.eq_zero_of_subfield_complex_lem hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : AuxNs2141 m₁
          · by_cases a₂ : AuxNs2141 m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.eq_zero_of_subfield_complex_lem hM _ a₂, mul_zero]
          · rw [hF.eq_zero_of_subfield_complex_lem hM _ a₁, zero_mul]
        · rw [aux_eq_zero_lem_468 hM hG h_step_21523 h₂, mul_zero]
      · rw [aux_eq_zero_lem_468 hM hF h_step_23571 h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          measureIntegralLinearMapDef M i.1.1.1 i.1.1.2 F * measureIntegralLinearMapDef M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset h_step_54852
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end aux_sym_5167.aux_sym_6953.AuxNs110
