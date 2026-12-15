import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_18016 : IsArtinGaloisEqPred716 := by
  intro T h_step_hyp_30772 hW h_eq_hyp_8192 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hP := hM.pre
  have sk := T.loc.skel L S
  have matrixLinearDef_1292 := T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t hB X b S M hP
  have matrixLinearDef_486 := (h_step_hyp_30772 L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.coreArithmeticDef_324 ↔ β ∈ S.convexMeasureDef_14 ∧ 0 < S.d β.1 := Finset.mem_filter
  have h_step_hyp_3264 : ∀ (γ : S.CoreArithmeticNs3758) (y : S.K γ.1), y ≠ 0 → γ.2.nat_deg_exists_lem y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.core_arithmetic_iff_lem_16 hC h0 ((γ.2.matrix_linear_iff_lem_570 h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ core_arithmetic_mem_lem_4 X b.1 15, ∀ γ : S.CoreArithmeticNs3758, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.nat_deg_exists_lem u = 0 ∧
      convex_measure_eq_lem_128 X M 15 γ q = M.norm_le_lem_972 X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (matrixLinearDef_1292 γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (matrixLinearDef_1292 γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((matrixLinearDef_486 q).mp hq γ).2.1)⟩
  have h_mem_hyp_1026 : ∀ q ∈ core_arithmetic_mem_lem_4 X b.1 15, ∀ γ : S.CoreArithmeticNs3758, convex_measure_eq_lem_128 X M 15 γ q ≠ 0 → M.norm_le_lem_972 X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.CoreArithmeticNs3758 := fun i => ⟨i, (S.abs_prop_lem_68 hC.val_fld_5518 i).nonempty.some⟩
  have combinatorics_graph_eq_lem_4874 : ∀ i, pt i ∉ S.convexMeasureDef_14 := fun i => (S.abs_prop_lem_68 hC.val_fld_5518 i).nonempty.some_mem
  let Z₁ : Finset S.CoreArithmeticNs3758 := S.coreArithmeticDef_324 ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have h_step_hyp_40950 : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := h_eq_hyp_8192 L Ω F t hB hg X b S M hM hS Z₁ h_step_hyp_40950
  have h_eq_hyp_1452 := (wr s hs).1
  have h_lt_hyp_1464 : ∀ i, 0 < S.d i → M.norm_le_lem_972 X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    h_mem_hyp_1026 s h_eq_hyp_1452 (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (Place L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.nat_deg_exists_lem (M.norm_le_lem_972 X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.matrixLinearDef_696 i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.val_fld_6160 L (S.K i) _ (h_lt_hyp_1464 i hi)).union
        ((S.X i).K + S.matrixLinearDef_696 i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let PolynomialRingsNs988 : Set S.CoreArithmeticNs3758 := {γ | γ ∉ S.convexMeasureDef_14 ∧ 0 < S.d γ.1 ∧ γ.2.val (convex_measure_eq_lem_128 X M 15 γ s) = 0}
  have h_le_hyp_12500 : PolynomialRingsNs988.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, core_arithmetic_eq_lem_15176⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s h_eq_hyp_1452 ⟨i, P⟩
    obtain ⟨matrixLinearDef_936, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have abelianHeightsDef_526 := h_lt_hyp_1464 i hd
    have h2 : (S.X i).K P + S.matrixLinearDef_696 i P = 0 := by simpa using hc.2
    have m0 : M.norm_le_lem_972 X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero abelianHeightsDef_526 (zpow_ne_zero _ matrixLinearDef_936)
    refine h_step_hyp_3264 ⟨i, P⟩ _ ?_ ?_ core_arithmetic_eq_lem_15176
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.val_eq_lem_308 _ _ P _ _ m0 u0, hC.val_eq_lem_308 _ _ P _ _ abelianHeightsDef_526 (zpow_ne_zero _ matrixLinearDef_936),
        P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 matrixLinearDef_936]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.CoreArithmeticNs3758 := (S.coreArithmeticDef_324 \ E) ∪ h_le_hyp_12500.toFinset
  have h_step_hyp_23534 : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((h_le_hyp_12500.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, norm_le_lem_480⟩ := h_eq_hyp_8192 L Ω F t hB hg X b S M hM hS Z₂ h_step_hyp_23534
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [convex_measure_eq_lem_128, zero_mul]
    exact hM.toCoreArithmeticNs1792.core_arithmetic_eq_zero_lem_278 _
  have IsPolynomialRingsIffPred48 : ∀ β ∈ S.coreArithmeticDef_324, ∀ y : S.K β.1, MatrixLinearNs1664 β y → β.2.nat_deg_exists_lem y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨h_eq_hyp_1452, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ h_exp_le_hyp_114 => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact IsPolynomialRingsIffPred48 β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine norm_le_lem_480 β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((h_le_hyp_12500.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact IsPolynomialRingsIffPred48 β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact IsPolynomialRingsIffPred48 β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, h_exp_le_hyp_114⟩)))
  · by_cases core_arithmetic_eq_lem_15176 : β.2.val (convex_measure_eq_lem_128 X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((h_le_hyp_12500.mem_toFinset).mpr ⟨hn, hd, core_arithmetic_eq_lem_15176⟩))
      exact h_step_hyp_3264 β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl core_arithmetic_eq_lem_15176

end Arithmetic2.Parshin.Loc
