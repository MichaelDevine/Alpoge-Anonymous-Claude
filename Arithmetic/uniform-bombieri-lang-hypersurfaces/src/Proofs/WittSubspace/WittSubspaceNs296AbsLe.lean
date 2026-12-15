import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.WittSubspace.WittSubspaceNs894FinPlaceIdeal
import Proofs.ArtinGalois.WittSubspaceNs296ArtinGaloisMem
import Proofs.MatrixLinear.WittSubspaceNs296SumMem528
import Proofs.WittSubspace.WittSubspaceNs296LogSumProd
import Proofs.WittSubspace.WittSubspaceNs296CoreArithmeticNs156

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs296

def IsValAbsLePred {k K : Type} {p M c s : ℕ} : CoreArithmeticNs156 k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem witt_subspace_le_of_val_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have h_deriv_hyp_28 : z.val 0 = 0 := by rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [h_deriv_hyp_28, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem witt_subspace_lt_of_val_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (witt_subspace_le_of_val_lem z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem prod_le_lem_20 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem prod_le_lem_182 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (prod_le_lem_20 w S₁ g)) (prod_le_lem_20 w _ g)

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs296

namespace Arithmetic2.WittSubspaceNs904

open WittSubspaceNs296

theorem witt_subspace_eq_lem_2928 : IsPolynomialRingsEqPred794 := by
  intro compactness val_fld_3928 abelianHeightsDef_144 k K _ _ _ _ Y Δ p m τ f h_step_hyp_26934
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, h_le_hyp_8554⟩ := abelianHeightsDef_144 k K Y Δ p m τ f h_step_hyp_26934
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have h_eq_hyp_6184 := artin_galois_ne_zero_lem_574 Δ D (E : Set K) m f h_le_hyp_8554
  obtain ⟨s, hs⟩ := compactness K (ArtinGaloisNs2698 Δ (p := p)) (wittSubspaceDef_550 Δ D E m f) (IsNormAbsSumExistsPred Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := h_eq_hyp_6184 O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_mem_hyp_2220, h_ne_zero_hyp_810, -⟩ := h_le_hyp_8554 ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ IsNormAbsSumExistsPred Δ D E c, O.valuation b < 1) → CoreArithmeticModelNs Δ D E c := by
    intro O c hB
    by_contra core_arithmetic_eq_lem_15176
    have := hB 1 (by simp [IsNormAbsSumExistsPred, core_arithmetic_eq_lem_15176])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (CoreArithmeticModelNs Δ D E)).biUnion fun c => (matrixDef_10 Δ c).toFinset) with h_step_hyp_7584
  have hU : ∀ u ∈ U, matrixDetDerivDef D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [h_step_hyp_7584, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨h_ne_zero_hyp_810, h_mem_hyp_2220⟩
    · exact witt_subspace_ne_zero_lem_80 Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have h_mem_hyp_3358 : ∀ c ∈ s, ∀ u, CoreArithmeticModelNs Δ D E c → matrixDef_10 Δ c = some u → u ∈ U := fun c hc u core_arithmetic_eq_lem_15176 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, core_arithmetic_eq_lem_15176⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set sumDef_606 : Fin U.card → Fin p → K := fun β => (e.symm β).1 with h_step_hyp_34958
  have h_step_hyp_24928 : ∀ β, matrixDetDerivDef D (sumDef_606 β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have h_mem_hyp_3582 : ∀ β i, sumDef_606 β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have h_ne_zero_hyp_682 : ∀ β i, sumDef_606 β i ≠ 0 := by
    intro β i h0
    apply h_step_hyp_24928 β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have h_le_hyp_14504 : ∀ β, matrixDetDerivDef D (sumDef_606 β) ∈ E := fun β => artin_galois_mem_lem_830 τ f D hD halg (sumDef_606 β) (h_mem_hyp_3582 β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / matrixDetDerivDef D (sumDef_606 β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have core_arithmetic_eq_lem_15176 := hvalid O c hB
    have hsome := witt_subspace_prop_of_val_lem Δ D (E : Set K) hk core_arithmetic_eq_lem_15176 hB
    have hu : matrixDef_10 Δ c = some ((matrixDef_10 Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, h_mem_hyp_3358 c hc _ core_arithmetic_eq_lem_15176 hu⟩, ?_⟩
    simp only [h_step_hyp_34958, Equiv.symm_apply_apply]
    exact witt_subspace_mem_of_val_lem_4 Δ D (E : Set K) m f core_arithmetic_eq_lem_15176 hu hA hB i
  choose Sc abelianHeightsDef_240 mvpoly_poly_eq_lem_1066 h_ne_zero_hyp_806 h_step_hyp_39362 using fun i => prod_le_lem_126 (k := k) (fun β => matrixDetDerivDef D (sumDef_606 β) ^ m) (f i)
    (fun β => pow_ne_zero _ (h_step_hyp_24928 β)) (hdom i)
  set IsValIffPred12 : Finset k := (s.filter (CoreArithmeticModelNs Δ D E)).biUnion IsValAbsLePred
  have hconst : ∀ a ∈ IsValIffPred12, ∃ c ∈ s, CoreArithmeticModelNs Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [IsValAbsLePred, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [IsValAbsLePred] at ha
  have h_ne_zero_hyp_16 : ∀ a ∈ IsValIffPred12, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, core_arithmetic_eq_lem_15176, rfl⟩ := hconst a ha
    exact core_arithmetic_eq_lem_15176
  set S : Finset k := IsValIffPred12 ∪ IsValIffPred12.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have h_subset_hyp_98 : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have h_mem_hyp_1054 : ∀ a ∈ IsValIffPred12, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have h_mem_hyp_1532 : ∀ a ∈ IsValIffPred12, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {matrixDetDerivDef D (sumDef_606 β), (matrixDetDerivDef D (sumDef_606 β))⁻¹} ∪ Finset.univ.image (sumDef_606 β) ∪
      Finset.univ.image (fun i => (sumDef_606 β i)⁻¹)) ∪ S.image (algebraMap k K) with h_step_hyp_9498
  set G : Finset K := s.biUnion fun c => wittSubspaceDef_550 Δ D E m f c ∪ IsNormAbsSumExistsPred Δ D E c
  set CoreArithmeticNs1920 : ℕ := ∏ i, abelianHeightsDef_240 i
  have h_le_hyp_12902 : (1 : ℝ) ≤ CoreArithmeticNs1920 := by
    have : 1 ≤ CoreArithmeticNs1920 := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => h_ne_zero_hyp_806 i
    exact_mod_cast this
  have h_step_hyp_11692 : ∀ i, (abelianHeightsDef_240 i : ℝ) ≤ CoreArithmeticNs1920 := by
    intro i
    have : abelianHeightsDef_240 i ∣ CoreArithmeticNs1920 := Finset.dvd_prod_of_mem abelianHeightsDef_240 (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := h_le_hyp_12902; exact_mod_cast (zero_lt_one.trans_le this)) this
  set SchemesCurvesNs856 : ℕ := ∑ i, mvpoly_poly_eq_lem_1066 i
  have h_le_hyp_5966 : ∀ i, mvpoly_poly_eq_lem_1066 i ≤ SchemesCurvesNs856 := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_le_hyp_4022 : 0 ≤ Real.log CoreArithmeticNs1920 := Real.log_nonneg h_le_hyp_12902
  refine ⟨D, U.card, sumDef_606, G, G₀, S, Real.log CoreArithmeticNs1920 + SchemesCurvesNs856 + m, hD, fun β => ⟨h_step_hyp_24928 β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [h_step_hyp_9498, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact h_le_hyp_14504 β
    · exact inv_mem (h_le_hyp_14504 β)
    · exact h_mem_hyp_3582 β i
    · exact inv_mem (h_mem_hyp_3582 β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T h_exists_hyp_268 hG₀ h_step_hyp_58940
  have supp_coeff_eq_lem_2 : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have coreArithmeticDef_504 : ∀ β, ∀ a ∈ ({matrixDetDerivDef D (sumDef_606 β), (matrixDetDerivDef D (sumDef_606 β))⁻¹} ∪ Finset.univ.image (sumDef_606 β) ∪
      Finset.univ.image (fun i => (sumDef_606 β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have h_step_hyp_22870 : ∀ β, matrixDetDerivDef D (sumDef_606 β) ∈ z.A := fun β => coreArithmeticDef_504 β _ (by simp)
  have h_step_hyp_48402 : ∀ β, (matrixDetDerivDef D (sumDef_606 β))⁻¹ ∈ z.A := fun β => coreArithmeticDef_504 β _ (by simp)
  have mu : ∀ β i, sumDef_606 β i ∈ z.A := fun β i => coreArithmeticDef_504 β _ (by simp)
  have mu' : ∀ β i, (sumDef_606 β i)⁻¹ ∈ z.A := fun β i => coreArithmeticDef_504 β _ (by simp)
  have idealDef_180 : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ wittSubspaceDef_550 Δ D E m f c ∪ IsNormAbsSumExistsPred Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by
    intro h0
    apply h_step_hyp_26934.2.1.1
    simp [power_2, h0]
  set J : Fin U.card → F := fun β => z.val (matrixDetDerivDef D (sumDef_606 β)) with h_log_height_sum_hyp_2
  set combinatoricsGraphDef_338 : Fin U.card → Fin p → F := fun β i => z.val (sumDef_606 β i) with h_step_hyp_43724
  have h_ideal_ne_zero_hyp : ∀ β, J β ≠ 0 := fun β => polynomial_rings_ne_zero_lem_4 z (h_step_hyp_22870 β) (h_step_hyp_48402 β) (h_step_hyp_24928 β)
  have hUne : ∀ β i, combinatoricsGraphDef_338 β i ≠ 0 := fun β i => polynomial_rings_ne_zero_lem_4 z (mu β i) (mu' β i) (h_ne_zero_hyp_682 β i)
  have h_step_hyp_7946 : z.val (f 0) ≠ 0 := polynomial_rings_ne_zero_lem_4 z (supp_coeff_eq_lem_2 0) (mf' 0) core_arithmetic_eq_zero_lem_46
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_step_hyp_28324 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose IsValIffPred14 h_step_hyp_29090 using fun w : FinitePlace F => val_fld_3928 K F z w.1 (hna w)
  choose mvpolyPolyDef_574 h_step_hyp_46568 h_step_hyp_44662 h_step_hyp_25162 using fun w => hs (IsValIffPred14 w)
  have h_step_hyp_12348 : ∀ w, CoreArithmeticModelNs Δ D E (mvpolyPolyDef_574 w) := fun w => hvalid _ _ (h_step_hyp_25162 w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ IsValIffPred12, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (matrixDef_10 Δ (mvpolyPolyDef_574 w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := witt_subspace_exists_lem_162 Δ (Option.not_isSome_iff_eq_none.1 hn)
    have core_arithmetic_eq_lem_15176 := h_step_hyp_12348 w
    have hmem : a ∈ IsValIffPred12 := Finset.mem_biUnion.2 ⟨mvpolyPolyDef_574 w, Finset.mem_filter.2 ⟨h_step_hyp_46568 w, core_arithmetic_eq_lem_15176⟩, by
      rw [ha]; simp [IsValAbsLePred]⟩
    rw [ha] at core_arithmetic_eq_lem_15176
    have hB : algebraMap k K a ∈ IsNormAbsSumExistsPred Δ D E (mvpolyPolyDef_574 w) := by
      rw [ha]; simp [IsNormAbsSumExistsPred, core_arithmetic_eq_lem_15176, absDef_82]
    have h1 := (h_step_hyp_29090 w _ (idealDef_180 a (h_mem_hyp_1054 a hmem))).2.1 (h_step_hyp_25162 w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set idealDef_142 : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(matrixDef_10 Δ (mvpolyPolyDef_574 w)).get (hsome w hg), h_mem_hyp_3358 _ (h_step_hyp_46568 w) _ (h_step_hyp_12348 w) (Option.some_get _).symm⟩ else h_step_hyp_28324 w
    with h_step_hyp_51660
  set MatrixLinearNs948 : FinitePlace F → ℝ := fun w => Real.log (w (J (idealDef_142 w))) -
    if ∃ i, w (combinatoricsGraphDef_338 (idealDef_142 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_hyp_24562
  have h_supp_finite_hyp_2 : MatrixLinearNs948.support.Finite := by
    convert fin_place_ideal_norm_ideal_exists_lem_4 J combinatoricsGraphDef_338 h_ideal_ne_zero_hyp hUne idealDef_142
  have h_step_hyp_59264 : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have val_fld_2864 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ IsValIffPred12, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, coeff_ne_zero_of_val_lem⟩ := this
      rcases coeff_ne_zero_of_val_lem.lt_or_gt with hlt | hgt
      · have hA := idealDef_180 a (h_mem_hyp_1054 a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact idealDef_180 _ (h_mem_hyp_1532 a ha)
        have h_step_hyp_11710 : z.val (algebraMap k K a) ≠ 0 :=
          polynomial_rings_ne_zero_lem_4 z hA hA' ((map_ne_zero (algebraMap k K)).2 (h_ne_zero_hyp_16 a ha))
        have h_lt_hyp_1384 : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, abs_ne_zero_lem z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 h_step_hyp_11710) |>.2 hlt
        have h1 := ideal_norm_ideal_le_of_fin_place_lem_38 w h_lt_hyp_1384
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_mem_hyp_1532 a ha)
        linarith
      · have h1 := ideal_norm_ideal_le_of_fin_place_lem_38 w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_mem_hyp_1054 a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := ideal_norm_ideal_le_of_fin_place_lem_38 w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * MatrixLinearNs948 w +
      (SchemesCurvesNs856 + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have val_fld_2864 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have h_le_hyp_2016 : (0 : ℝ) ≤ SchemesCurvesNs856 + m := by positivity
    by_cases hg : good w
    · set u := (matrixDef_10 Δ (mvpolyPolyDef_574 w)).get (hsome w hg) with h_step_hyp_42056
      have hu : matrixDef_10 Δ (mvpolyPolyDef_574 w) = some u := (Option.some_get _).symm
      have h_eq_hyp_5670 : sumDef_606 (idealDef_142 w) = u := by simp [h_step_hyp_51660, hg, h_step_hyp_34958, h_step_hyp_42056]
      have hA : ∀ a ∈ wittSubspaceDef_550 Δ D E m f (mvpolyPolyDef_574 w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        witt_subspace_le_of_val_lem z (IsValIffPred14 w) w.1 (h_step_hyp_29090 w) (h_exists_hyp_268 a (mG _ (h_step_hyp_46568 w) a (Finset.mem_union_left _ ha))) (h_step_hyp_44662 w a ha)
      have hB : ∀ b ∈ IsNormAbsSumExistsPred Δ D E (mvpolyPolyDef_574 w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        witt_subspace_lt_of_val_lem_2 z (IsValIffPred14 w) w.1 (h_step_hyp_29090 w) (h_exists_hyp_268 b (mG _ (h_step_hyp_46568 w) b (Finset.mem_union_right _ hb))) (h_step_hyp_25162 w b hb)
      have key := artin_galois_prop_of_galois_matrix_lem Δ D (E : Set K) m f z w (mvpolyPolyDef_574 w) u (h_step_hyp_12348 w) hu hA hB supp_coeff_eq_lem_2 h_step_hyp_7946 (h_eq_hyp_5670 ▸ h_step_hyp_22870 (idealDef_142 w))
        (h_eq_hyp_5670 ▸ h_step_hyp_48402 (idealDef_142 w)) (fun i => h_eq_hyp_5670 ▸ ⟨mu (idealDef_142 w) i, mu' (idealDef_142 w) i⟩) (h_step_hyp_58940 w hg.1)
      have hT : MatrixLinearNs948 w = Real.log (w (z.val (matrixDetDerivDef D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_step_hyp_24562, h_log_height_sum_hyp_2, h_step_hyp_43724, h_eq_hyp_5670]
      rw [hT]
      nlinarith
    · have h_eq_hyp_5670 : idealDef_142 w = h_step_hyp_28324 w := by simp [h_step_hyp_51660, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := prod_le_lem_20 w.1 S _
      have h_lt_hyp_1466 : 0 < w (J (h_step_hyp_28324 w)) := FinitePlace.pos_iff.2 (h_ideal_ne_zero_hyp _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ SchemesCurvesNs856 * w (J (h_step_hyp_28324 w)) ^ m := by
        intro i
        have h := (h_step_hyp_39362 i F z (supp_coeff_eq_lem_2 i) (mf' i) (fun β => pow_mem (h_step_hyp_22870 β) m) (fun a ha => idealDef_180 a (h_subset_hyp_98 i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (matrixDetDerivDef D (sumDef_606 β) ^ m))) ≤ w (J (h_step_hyp_28324 w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [artin_galois_eq_zero_lem_8 z (h_step_hyp_22870 β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ mvpoly_poly_eq_lem_1066 i ≤ P ^ SchemesCurvesNs856 :=
          (pow_le_pow_left₀ (zero_le_one.trans (prod_le_lem_20 w.1 _ _)) (prod_le_lem_182 w.1 _ (h_subset_hyp_98 i))
            _).trans (pow_le_pow_right₀ hP1 (h_le_hyp_5966 i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := log_le_lem_968 w.1 (fun i => z.val (f i)) h_step_hyp_7946 one_pos (by positivity) h_lt_hyp_1466 m hb
      have h_log_le_hyp_12 : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        log_sum_prod_mem_lem_8 w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, h_log_le_hyp_12] at key
      have hT : Real.log (w (J (h_step_hyp_28324 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ MatrixLinearNs948 w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (ideal_norm_ideal_ne_of_fin_place_lem w)).le
        simp only [h_step_hyp_24562, h_eq_hyp_5670]
        split_ifs <;> linarith
      have hN := h_step_hyp_59264 w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have artin_galois_eq_lem_4406 : Real.log (⨆ i, w (z.val (f i))) ≤
          SchemesCurvesNs856 * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (h_step_hyp_28324 w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have matrix_linear_eq_lem_9940 := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log CoreArithmeticNs1920 +
      SchemesCurvesNs856 * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := prod_le_lem_20 v.1 S _
    have h_lt_hyp_1466 : 0 < v (J (aI v)) := v.pos_iff.2 (h_ideal_ne_zero_hyp _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (CoreArithmeticNs1920 * P ^ SchemesCurvesNs856) * v (J (aI v)) ^ m := by
      intro i
      have h := (h_step_hyp_39362 i F z (supp_coeff_eq_lem_2 i) (mf' i) (fun β => pow_mem (h_step_hyp_22870 β) m) (fun a ha => idealDef_180 a (h_subset_hyp_98 i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (matrixDetDerivDef D (sumDef_606 β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [artin_galois_eq_zero_lem_8 z (h_step_hyp_22870 β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ mvpoly_poly_eq_lem_1066 i ≤ P ^ SchemesCurvesNs856 :=
        (pow_le_pow_left₀ (zero_le_one.trans (prod_le_lem_20 v.1 _ _)) (prod_le_lem_182 v.1 _ (h_subset_hyp_98 i))
          _).trans (pow_le_pow_right₀ hP1 (h_le_hyp_5966 i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (h_step_hyp_11692 i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := log_le_lem_968 v.1 (fun i => z.val (f i)) h_step_hyp_7946 one_pos (by positivity) h_lt_hyp_1466 m hb
    have h_log_le_hyp_12 : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      log_sum_prod_mem_lem_8 v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, h_log_le_hyp_12] at key
    exact key
  have h_card_le_hyp_212 := witt_subspace_prop_of_inf_place_fin_place_lem_22 (fun i => z.val (f i)) h_step_hyp_7946 (fun v => Real.log (v (J (aI v)))) MatrixLinearNs948 h_supp_finite_hyp_2 S
    (fun a => z.val (algebraMap k K a)) T (Real.log CoreArithmeticNs1920) SchemesCurvesNs856 m h_le_hyp_4022 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, idealDef_142, h_card_le_hyp_212.trans_eq ?_⟩
  simp only [infPlaceFinPlaceDef_4, h_step_hyp_24562, h_log_height_sum_hyp_2, h_step_hyp_43724]

end Arithmetic2.WittSubspaceNs904
