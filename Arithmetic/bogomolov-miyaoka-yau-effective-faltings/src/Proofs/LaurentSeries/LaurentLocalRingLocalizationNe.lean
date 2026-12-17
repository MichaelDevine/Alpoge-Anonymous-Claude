import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentLocalRingNs2
open AuxNs3968
open HahnSeries (single)

private theorem alg_hom_ne_of_laurent_lem (hS : AuxNs204.AuxNs347) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (h_step_41736 : IsUnit (small g : O)) {E : AuxStruct209 K g} (hE : E.AuxNs91)
    {z : ℕ → K⸨X⸩} (hz : AuxNs232 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), AuxNs381 ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have h_step_53313 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_41736.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_step_53313 hE).1 z hz hzw
  by_cases aux_sym_3898 : h ∈ E.aux_sym_7455
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h aux_sym_3898, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have aux_sym_989 : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), aux_sym_989, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (mem_of_laurent_subalgebra_lem_7 _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.aux_sym_7455 := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.aux_sym_8234 h aux_sym_3898 m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl


private theorem aux_eq_lem_13411 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    aux_sym_42 p (single (-(k : ℤ)) 1) = p k := by
  unfold aux_sym_42
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

private theorem aux_eq_lem_504 {R : Type} [CommRing R] {g : ℕ} {C C' C'' : AuxStruct209 R g} {μ : Rˣ}
    (h' : C.AuxNs4645 μ C') (h'' : C.AuxNs4645 μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [AuxStruct209.c, add_sub_cancel_right] at a b
  rw [a, b]


theorem alg_hom_exists_of_laurent_lem (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999) (aux_sym_4944 : AuxNs6790)
    (aux_sym_3477 : ringHomAlgHomDef_10) (aux_sym_6319 : laurentAlgHomDef_9)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_step_41736 : IsUnit (small g : O)) {M : aux_sym_126 K g n}
    {M' : ι → aux_sym_126 K g n} (hM : M.AuxNs91) (aux_sym_8119 : M.ringHomDef_38 M') {E : aux_sym_126 K g n} (hE : E.AuxNs91) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.AuxNs199 E ν Φ) {z : ℕ → K⸨X⸩} (hz : AuxNs232 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (aux_sym_1515 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : aux_sym_126 O g n), D.AuxNs91 ∧ (M' a).AuxNs4645 ν (D.map (algebraMap O K)) := by
  classical
  have hS := aux_sym_5141.cells.aux_sym_10313
  have h_step_53313 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_step_41736.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.toAuxStruct209 hg h_step_53313 hE.1).1 z hz hzw
  obtain ⟨D₀, h_step_19176, h_step_35653, -⟩ := aux_sym_5141.cells.model O K g E.toAuxStruct209 hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => alg_hom_ne_of_laurent_lem hS hg h_step_41736 hE.1 hz hzw h hh)
  have h_step_53976 : (D₀.map (algebraMap O K)).AuxNs91 :=
    ((hS.aux_sym_9134 O g D₀ h_step_19176).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.toAuxStruct209.AuxNs199 (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.aux_sym_7914 K).1, ?_⟩
    rw [h_step_35653]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have aux_sym_2202 : ∀ i, ∃ p₀ : ℕ → O, aux_decl_954 D₀ p₀ ∧
      ∀ j, E.val i j = aux_sym_42 (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (aux_sym_2087 K g E.toAuxStruct209 hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', h_step_1288⟩, -⟩, h_step_27226⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl h_step_53976 hiso
    have h_step_44919 : p' (2 * g) = E.val i (2 * g) := by
      have h := h_step_27226 p' hp' h_step_1288 (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = aux_sym_42 p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [aux_eq_lem_13411, aux_eq_lem_13411] at h
      exact h.symm
    have hmonic : AuxNs2916 (2 * g) (D₀.f (2 * g)) := (hS.aux_sym_9134 O g D₀ h_step_19176).2.1 (2 * g) le_rfl
    have h_step_709 : aux_sym_42 p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((aux_sym_2087 K g _ h_step_53976).2 p' hp').2.1 (2 * g)
      change aux_sym_42 p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, h_step_44919]
      exact aux_sym_1515 i
    obtain ⟨p₀, hp₀, h_step_2297⟩ := aux_sym_4944 O K g (2 * g) D₀ p' (D₀.f (2 * g)) h_step_19176 hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic h_step_709
    exact ⟨p₀, hp₀, fun j => by rw [h_step_2297]; exact h_step_1288 j⟩
  choose P hP hPe using aux_sym_2202
  let D : aux_sym_126 O g n := ⟨D₀, P⟩
  have h_step_38058 : D.AuxNs91 := ⟨h_step_19176, hP⟩
  have h_step_48837 : (D.map (algebraMap O K)).AuxNs91 := ((aux_sym_3477 O g n D hg h_step_38058).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_step_10826 : E.AuxNs199 (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have h_step_38491 := ((aux_sym_3477 K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl h_step_48837 h_step_10826
  rw [mul_one] at h_step_38491
  obtain ⟨a, D', -, hD', hs, -⟩ := aux_sym_6319 O K ι g n M M' D ν _ hg h_step_41736 hM aux_sym_8119 h_step_38058 h_step_38491
  exact ⟨a, D', hD', hs⟩

theorem laurent_alg_hom_exists_lem_2 (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999) (aux_sym_4944 : AuxNs6790)
    (aux_sym_3477 : ringHomAlgHomDef_10) (aux_sym_6319 : laurentAlgHomDef_9)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_step_41736 : IsUnit (small g : O)) {M : aux_sym_126 K g n}
    {M' : ι → aux_sym_126 K g n} {μ : Kˣ} (hM : M.AuxNs91) (aux_sym_8119 : M.ringHomDef_38 M') (a₀ : ι)
    (ha₀ : ∀ p ∈ finsetDef_352 g n, (μ : K) ^ p.aux_sym_257 * (M' a₀).aux_sym_201 p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : aux_sym_126 O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.AuxNs91 ∧ (M' a).AuxNs4645 μ (D.map (algebraMap O K)) ∧
      M.AuxNs199 (D.map (algebraMap O K)) μ Φ := by
  have hS := aux_sym_5141.cells.aux_sym_10313
  obtain ⟨b, ⟨hcs, aux_sym_6589, Φ₁, hΦ₁, -⟩⟩ := aux_sym_8119.1 a₀
  obtain ⟨E, Φ₂, h_step_54047, h_step_47734, h_step_53596, -⟩ := (aux_sym_3477 K g n (M' a₀) hg aux_sym_6589).2.1 μ
  obtain ⟨E', -, -, h_step_22654, -, -, -, h_step_7426, -⟩ := (hS.aux_sym_9134 K g (M' a₀).toAuxStruct209 aux_sym_6589.1).2.2.2.2.1 μ
  have h_step_7328 : (M' a₀).toAuxStruct209.AuxNs4645 μ E.toAuxStruct209 := ⟨h_step_47734.1, fun j w => h_step_47734.2 (Sum.inl (j, w))⟩
  have h_step_29946 : E.toAuxStruct209.AuxNs285 := by
    rw [aux_eq_lem_504 h_step_7328 h_step_22654]
    exact h_step_7426 hcs.2.1
  have h_step_21099 := hS.aux_sym_9134 K g E.toAuxStruct209 h_step_54047.1
  have hchain : AuxNs232 g E.ring E.f :=
    ⟨h_step_29946.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_step_21099.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      laurentCoeffDef_5 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (h_step_21099.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : AuxNs73 n) ∈ finsetDef_352 g n := by
        rw [finsetDef_352, Finset.inl_mem_disjSum, AuxNs3968.finsetDef_352, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := h_step_47734.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have h_step_27226 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : AuxNs73 n) ∈ finsetDef_352 g n := by
      rw [finsetDef_352, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := h_step_47734.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have h_step_33883 := ((aux_sym_3477 K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ aux_sym_6589 hΦ₁).2.2.2 E μ Φ₂ h_step_54047 h_step_53596
  rw [one_mul] at h_step_33883
  obtain ⟨a, D, hD, hDs⟩ := alg_hom_exists_of_laurent_lem aux_sym_5141 aux_sym_2087 aux_sym_4944 aux_sym_3477 aux_sym_6319 hg h_step_41736
    hM aux_sym_8119 h_step_54047 h_step_33883 hchain hzw h_step_27226
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := aux_sym_8119.1 a
  obtain ⟨M'', h_step_45415, h_step_28410, h_step_6837, h_step_28542, -⟩ := (aux_sym_3477 K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (aux_sym_3477 K g n (M' a) hg hv').2.2.1 μ _ _ h_step_6837 hDs
  subst heq
  have h_step_38491 := ((aux_sym_3477 K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ h_step_45415 h_step_28410 h_step_28542
  rw [one_mul] at h_step_38491
  exact ⟨a, D, _, hD, hDs, h_step_38491⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentLocalRingNs2
