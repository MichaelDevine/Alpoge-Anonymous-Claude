module
public import Proofs.ConvexMeasure.AbelianHeightsIntegralEqZero
public import Proofs.ConvexMeasure.AbelianHeightsAbsLe2414
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart50

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex

variable {g M : ℕ}

private theorem abs_le_lem_2414 {m : matrixDef_580 g → ℤ} (hm : ArtinGaloisNs900 m) (p : matrixDef_580 g) :
    |m p| ≤ sumDef_322 m := by
  have hdiag : ∀ j, 0 ≤ m (artinGaloisDef_1484 j) := fun j => by
    have h := hm (artinGaloisDef_1484 j)
    change 2 * |m (artinGaloisDef_1484 j)| ≤ m (artinGaloisDef_1484 j) + m (artinGaloisDef_1484 j) at h
    linarith [abs_nonneg (m (artinGaloisDef_1484 j)), le_abs_self (m (artinGaloisDef_1484 j))]
  have hle : ∀ j, m (artinGaloisDef_1484 j) ≤ sumDef_322 m := fun j =>
    Finset.single_le_sum (f := fun k => m (artinGaloisDef_1484 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem core_arithmetic_eq_lem_9514 (m m' : matrixDef_580 g → ℤ) :
    sumDef_322 (m + m') = sumDef_322 m + sumDef_322 m' := by
  simp [sumDef_322, Finset.sum_add_distrib]

private theorem core_arithmetic_eq_lem_19410 (d d' : ℕ) (m m' : matrixDef_580 g → ℤ) (x : matrixDef_596 g → ℂ) :
    sumDef_284 M (d + d') (m + m') x = sumDef_284 M d m x * sumDef_284 M d' m' x := by
  simp only [sumDef_284, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem sum_mem_lem_504 (hM : 0 < M) {F G : combinatoricsGraphDef_64 g} {d d' : ℕ} (hF : ConvexMeasureNs942 ⊤ M F)
    (hG : ConvexMeasureNs942 ⊤ M G) (h_eq_hyp_4166 : WittSubspaceNs1122 d F) (h_le_hyp_6002 : WittSubspaceNs1122 d' G) (m : matrixDef_580 g → ℤ)
    (s : Finset (matrixDef_580 g → ℤ))
    (hs : ∀ m₁, ArtinGaloisNs900 m₁ → ArtinGaloisNs900 (m - m₁) → m₁ ∈ s) :
    matrixLinearDef_1414 M (d + d') m (F * G) = ∑ m₁ ∈ s, matrixLinearDef_1414 M d m₁ F * matrixLinearDef_1414 M d' (m - m₁) G := by
  let T : Set ((ℕ × (matrixDef_580 g → ℤ)) × (ℕ × (matrixDef_580 g → ℤ))) :=
    {p | ArtinGaloisNs900 p.1.2 ∧ ArtinGaloisNs900 p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ sumDef_322 (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have prod_prop_lem := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : matrixDef_580 g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((prod_prop_lem.prod prod_prop_lem).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := abs_le_lem_448 h₁
    have t₂ := abs_le_lem_448 h₂
    rw [core_arithmetic_eq_lem_9514] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((abs_le_lem_2414 h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((abs_le_lem_2414 h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : absDef_104 g,
      HasSum (fun i : T => matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * matrixLinearDef_1414 M i.1.2.1 i.1.2.2 G *
        sumDef_284 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * matrixLinearDef_1414 M i.1.2.1 i.1.2.2 G *
        sumDef_284 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨h_ne_zero_hyp_1302, hFn⟩ := hF.norm_eq_of_has_sum_lem_2 hM x
    obtain ⟨h_ne_zero_hyp_1812, h_step_hyp_55716⟩ := hG.norm_eq_of_has_sum_lem_2 hM x
    let IsArtinGaloisExistsPred252 : ℕ × (matrixDef_580 g → ℤ) → ℂ := fun q => matrixLinearDef_1414 M q.1 q.2 F * sumDef_284 M q.1 q.2 x.1
    let mvpolyPolyDef_250 : ℕ × (matrixDef_580 g → ℤ) → ℂ := fun q => matrixLinearDef_1414 M q.1 q.2 G * sumDef_284 M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (matrixDef_580 g → ℤ)) × (ℕ × (matrixDef_580 g → ℤ)) => IsArtinGaloisExistsPred252 p.1 * mvpolyPolyDef_250 p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := IsArtinGaloisExistsPred252) (g := mvpolyPolyDef_250) h_ne_zero_hyp_1302 h_ne_zero_hyp_1812 (summable_mul_of_summable_norm (f := IsArtinGaloisExistsPred252) (g := mvpolyPolyDef_250) hFn h_step_hyp_55716)
    have hnorm : Summable fun p : (ℕ × (matrixDef_580 g → ℤ)) × (ℕ × (matrixDef_580 g → ℤ)) => ‖IsArtinGaloisExistsPred252 p.1 * mvpolyPolyDef_250 p.2‖ :=
      Summable.mul_norm (f := IsArtinGaloisExistsPred252) (g := mvpolyPolyDef_250) hFn h_step_hyp_55716
    have hsupp : Function.support
        (fun p : (ℕ × (matrixDef_580 g → ℤ)) × (ℕ × (matrixDef_580 g → ℤ)) => IsArtinGaloisExistsPred252 p.1 * mvpolyPolyDef_250 p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change matrixLinearDef_1414 M p.1.1 p.1.2 F * sumDef_284 M p.1.1 p.1.2 x.1 * mvpolyPolyDef_250 p.2 = 0
        rw [hF.convex_measure_eq_zero_lem_726 hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change IsArtinGaloisExistsPred252 p.1 * (matrixLinearDef_1414 M p.2.1 p.2.2 G * sumDef_284 M p.2.1 p.2.2 x.1) = 0
        rw [hG.convex_measure_eq_zero_lem_726 hM _ h, zero_mul, mul_zero]
    have h_abs_hyp_36 : ∀ i : T, matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * matrixLinearDef_1414 M i.1.2.1 i.1.2.2 G *
        sumDef_284 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = IsArtinGaloisExistsPred252 i.1.1 * mvpolyPolyDef_250 i.1.2 := by
      intro i
      simp only [IsArtinGaloisExistsPred252, mvpolyPolyDef_250]
      rw [core_arithmetic_eq_lem_19410]
      ring
    have core_arithmetic_eq_lem_15176 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [h_abs_hyp_36, core_arithmetic_eq_lem_15176]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [sum_eq_of_has_sum_norm_lem (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (matrixDef_580 g → ℤ)) × (ℕ × (matrixDef_580 g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      matrixLinearDef_1414 M p.1.1 p.1.2 F * matrixLinearDef_1414 M p.2.1 p.2.2 G else 0
  have h_supp_subset_hyp_46 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.convex_measure_eq_zero_lem_726 hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.convex_measure_eq_zero_lem_726 hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : ArtinGaloisNs900 m₁
          · by_cases a₂ : ArtinGaloisNs900 m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.convex_measure_eq_zero_lem_726 hM _ a₂, mul_zero]
          · rw [hF.convex_measure_eq_zero_lem_726 hM _ a₁, zero_mul]
        · rw [convex_measure_eq_zero_lem_248 hM hG h_le_hyp_6002 h₂, mul_zero]
      · rw [convex_measure_eq_zero_lem_248 hM hF h_eq_hyp_4166 h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * matrixLinearDef_1414 M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset h_supp_subset_hyp_46
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
