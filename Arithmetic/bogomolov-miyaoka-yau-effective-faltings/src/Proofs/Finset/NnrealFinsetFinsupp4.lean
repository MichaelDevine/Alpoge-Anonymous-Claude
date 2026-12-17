import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_23358 : auxDef_4407 := by
  intro T h_step_27164 hW h_step_46992 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.aux_sym_6199.aux_sym_5632
  have hP := hM.pre
  have sk := T.loc.skel L S
  have aux_sym_8744 := T.aux_sym_6199.form.fld_2117 L Ω F t hB X b S M hP
  have aux_sym_3452 := (h_step_27164 L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.aux_sym_1207 ↔ β ∈ S.aux_decl_114 ∧ 0 < S.d β.1 := Finset.mem_filter
  have h_step_2829 : ∀ (γ : S.aux_sym_10325) (y : S.K γ.1), y ≠ 0 → γ.2.aux_sym_61 y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.aux_iff_lem_31 hC h0 ((γ.2.aux_iff_lem_967 h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ aux_decl_65 X b.1 15, ∀ γ : S.aux_sym_10325, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.aux_sym_61 u = 0 ∧
      aux_decl_441 X M 15 γ q = M.aux_sym_8801 X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (aux_sym_8744 γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (aux_sym_8744 γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((aux_sym_3452 q).mp hq γ).2.1)⟩
  have h_step_12650 : ∀ q ∈ aux_decl_65 X b.1 15, ∀ γ : S.aux_sym_10325, aux_decl_441 X M 15 γ q ≠ 0 → M.aux_sym_8801 X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.aux_sym_10325 := fun i => ⟨i, (S.aux_lem_29640 hC.fld_2430 i).nonempty.some⟩
  have aux_sym_8620 : ∀ i, pt i ∉ S.aux_decl_114 := fun i => (S.aux_lem_29640 hC.fld_2430 i).nonempty.some_mem
  let Z₁ : Finset S.aux_sym_10325 := S.aux_sym_1207 ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have h_step_36164 : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := h_step_46992 L Ω F t hB hg X b S M hM hS Z₁ h_step_36164
  have h_step_8440 := (wr s hs).1
  have h_step_35623 : ∀ i, 0 < S.d i → M.aux_sym_8801 X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    h_step_12650 s h_step_8440 (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (aux_sym_9762 L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.aux_sym_61 (M.aux_sym_8801 X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.aux_sym_5043 i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.fld_2726 L (S.K i) _ (h_step_35623 i hi)).union
        ((S.X i).K + S.aux_sym_5043 i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let aux_sym_4529 : Set S.aux_sym_10325 := {γ | γ ∉ S.aux_decl_114 ∧ 0 < S.d γ.1 ∧ γ.2.val (aux_decl_441 X M 15 γ s) = 0}
  have h_step_44884 : aux_sym_4529.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, aux_sym_6589⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s h_step_8440 ⟨i, P⟩
    obtain ⟨aux_sym_6713, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have aux_sym_6612 := h_step_35623 i hd
    have h2 : (S.X i).K P + S.aux_sym_5043 i P = 0 := by simpa using hc.2
    have m0 : M.aux_sym_8801 X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero aux_sym_6612 (zpow_ne_zero _ aux_sym_6713)
    refine h_step_2829 ⟨i, P⟩ _ ?_ ?_ aux_sym_6589
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.aux_sym_7194 _ _ P _ _ m0 u0, hC.aux_sym_7194 _ _ P _ _ aux_sym_6612 (zpow_ne_zero _ aux_sym_6713),
        P.aux_eq_lem_11419 hC.aux_sym_7194 aux_sym_6713]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.aux_sym_10325 := (S.aux_sym_1207 \ E) ∪ h_step_44884.toFinset
  have h_step_20845 : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((h_step_44884.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, aux_sym_4352⟩ := h_step_46992 L Ω F t hB hg X b S M hM hS Z₂ h_step_20845
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [aux_decl_441, zero_mul]
    exact hM.toAuxStruct159.aux_eq_zero_lem_566 _
  have aux_sym_9748 : ∀ β ∈ S.aux_sym_1207, ∀ y : S.K β.1, aux_sym_6479 β y → β.2.aux_sym_61 y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨h_step_8440, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ h_step_42058 => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact aux_sym_9748 β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine aux_sym_4352 β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((h_step_44884.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact aux_sym_9748 β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact aux_sym_9748 β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, h_step_42058⟩)))
  · by_cases aux_sym_6589 : β.2.val (aux_decl_441 X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((h_step_44884.mem_toFinset).mpr ⟨hn, hd, aux_sym_6589⟩))
      exact h_step_2829 β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl aux_sym_6589

end aux_sym_5167.AuxNs6225.Loc
