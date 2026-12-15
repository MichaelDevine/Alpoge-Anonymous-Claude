import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156

noncomputable section
namespace Arithmetic2.EffectiveForm.ArtinGaloisNs3028
open CoreArithmeticNs3662 SearchHeights V.SchemeSetting
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def artinGaloisDef_118 (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem artin_galois_eq_lem_5824 (b : Valuation Ω ℝ≥0) (a : Ω) : artinGaloisDef_118 b a = (b a : ℝ) := rfl

theorem artin_galois_ne_zero_lem_664 (b : Valuation Ω ℝ≥0) : IsNonarchimedean (artinGaloisDef_118 b) := fun x y => by
  rw [artin_galois_eq_lem_5824, artin_galois_eq_lem_5824, artin_galois_eq_lem_5824]
  exact_mod_cast b.map_add x y

theorem supp_lt_lem_16 (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def IsLogExistsPred8 : CoreArithmeticNs172 L t := ⟨⊥, inferInstance⟩

theorem artin_galois_eq_zero_lem_26 (b : ArtinGaloisDefsNs6 L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (IsExpNormAbsExistsPred2 : ArtinGaloisStruct332 L t)
include IsExpNormAbsExistsPred2

theorem convex_measure_eq_zero_lem_692 {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ) :
    integrable_integral_eq_of_tendsto_lem (fun b => φ b + ψ b) = integrable_integral_eq_of_tendsto_lem φ + integrable_integral_eq_of_tendsto_lem ψ := IsExpNormAbsExistsPred2.val_fld_2324.add φ ψ hφ hψ

theorem integral_le_lem_12 (c : ℝ) {φ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) : integrable_integral_eq_of_tendsto_lem (fun b => c * φ b) = c * integrable_integral_eq_of_tendsto_lem φ :=
  IsExpNormAbsExistsPred2.val_fld_2324.smul c φ hφ

theorem convex_measure_le_lem_610 {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ) (h : ∀ b, φ b ≤ ψ b) :
    integrable_integral_eq_of_tendsto_lem φ ≤ integrable_integral_eq_of_tendsto_lem ψ := by
  have hn : ConvexMeasureNs18 fun b => (-1 : ℝ) * φ b := IsExpNormAbsExistsPred2.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : ConvexMeasureNs18 fun b => ψ b + (-1 : ℝ) * φ b :=
    IsExpNormAbsExistsPred2.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ integrable_integral_eq_of_tendsto_lem fun b => ψ b + (-1 : ℝ) * φ b :=
    IsExpNormAbsExistsPred2.val_fld_2324.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [convex_measure_eq_zero_lem_692 IsExpNormAbsExistsPred2 hψ hn, integral_le_lem_12 IsExpNormAbsExistsPred2 (-1) hφ] at h1
  linarith

theorem artin_galois_lt_lem_778 {φ : ArtinGaloisDefsNs6 L t → ℝ} (hs : ConvexMeasureNs18 φ) (h0 : ∀ b, 0 ≤ φ b) (matrix_linear_eq_lem_4104 : ArtinGaloisDefsNs6 L t) (polynomial_rings_eq_lem_496 : 0 < φ matrix_linear_eq_lem_4104) :
    0 < integrable_integral_eq_of_tendsto_lem φ := by
  obtain ⟨⟨N, hN⟩, matrix_linear_ne_zero_lem_686⟩ := hs
  obtain ⟨hu, -, -⟩ := IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N matrix_linear_eq_lem_4104
  have hind : ConvexMeasureNs18 fun b => if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N matrix_linear_eq_lem_4104 b then matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N matrix_linear_eq_lem_4104 b ↔ ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N matrix_linear_eq_lem_4104 b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := IsExpNormAbsExistsPred2.off N matrix_linear_eq_lem_4104
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have h_step_hyp_14294 := IsExpNormAbsExistsPred2.val_fld_2324.place N matrix_linear_eq_lem_4104
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ matrix_linear_eq_lem_4104 / matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N := div_pos polynomial_rings_eq_lem_496 hu
  have hle : ∀ b, φ matrix_linear_eq_lem_4104 / matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N * (if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N matrix_linear_eq_lem_4104 b then matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN matrix_linear_eq_lem_4104 b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasureNs18 fun b => φ matrix_linear_eq_lem_4104 / matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N * (if ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N matrix_linear_eq_lem_4104 b then matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N else 0) :=
    IsExpNormAbsExistsPred2.map₂ (fun u _ => φ matrix_linear_eq_lem_4104 / matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N * u) _ _ (by simp) hind hind
  have hm := convex_measure_le_lem_610 IsExpNormAbsExistsPred2 polynomial_rings_eq_of_mvpoly_poly_lem_560 ⟨⟨N, hN⟩, matrix_linear_ne_zero_lem_686⟩ hle
  rw [integral_le_lem_12 IsExpNormAbsExistsPred2 _ hind, h_step_hyp_14294] at hm
  have : 0 < φ matrix_linear_eq_lem_4104 / matrix_linear_eq_lem_4104.tensor_liouville_prop_lem_2 N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem log_eq_lem_34 {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := IsExpNormAbsExistsPred2.level IsLogExistsPred8 (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have core_arithmetic_eq_lem_7230 : ∀ s : Finset (Fin r),
        WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := IsExpNormAbsExistsPred2.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := core_arithmetic_eq_lem_7230 Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) matrix_linear_eq_zero_lem_1390] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem artin_galois_lt_lem_700 (CoreArithmeticNs2082 : LinearRecurrenceNs64) (hB : CoreArithmeticValuesNs L t) : ∃ b : ArtinGaloisDefsNs6 L t, 1 < (b.1 t : ℝ) := by
  have mvpoly_poly_submodule_exists_lem_6 : Nonempty (ArtinGaloisDefsNs6 L t) := by
    obtain ⟨h_mem_hyp_2010, π, hπ, -⟩ := IsExpNormAbsExistsPred2.card_le_lem_860 (IsLogExistsPred8 (L := L) (t := t))
    haveI := h_mem_hyp_2010
    haveI : Infinite (Place L (IsLogExistsPred8 (L := L) (t := t)).1) := CoreArithmeticNs2082.val_fld_5518 L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place L (IsLogExistsPred8 (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := mvpoly_poly_submodule_exists_lem_6
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold matrixLinearDef_900 at h
    linarith
  · have coeff_ne_zero_of_val_lem : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨h_step_hyp_62476, h_eq_hyp_8354⟩ := IsExpNormAbsExistsPred2.product _ coeff_ne_zero_of_val_lem
    have hex : ∃ b' : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := artin_galois_lt_lem_778 IsExpNormAbsExistsPred2 h_step_hyp_62476 hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold matrixLinearDef_900 at hb'
      linarith
    have h3 := artin_galois_eq_zero_lem_26 b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end ArtinGaloisNs3028

open CoreArithmeticNs3662 ArtinGaloisNs3028 in
theorem artin_galois_eq_lem_10174 : IsArtinGaloisEqPred888 := by
  intro CoreArithmeticNs2082 IsCoreArithmeticLePred128 h_step_hyp_45622 L Ω _ _ _ τ hB r n N x γ h_step_hyp_23722 hneg
  have IsExpNormAbsExistsPred2 := IsCoreArithmeticLePred128.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := h_step_hyp_23722.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := h_step_hyp_23722.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have h_le_hyp_8702 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := log_eq_lem_34 IsExpNormAbsExistsPred2 (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := log_eq_lem_34 IsExpNormAbsExistsPred2 (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_1140, hmf⟩ := IsExpNormAbsExistsPred2.product f core_arithmetic_eq_zero_lem_46
  obtain ⟨h_eq_hyp_4664, -⟩ := IsExpNormAbsExistsPred2.product τ h_le_hyp_8702
  have hBf : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L τ => (-1 : ℝ) * matrixLinearDef_900 (b.1 f) :=
    IsExpNormAbsExistsPred2.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) polynomial_rings_eq_of_mvpoly_poly_lem_1140 polynomial_rings_eq_of_mvpoly_poly_lem_1140
  have hP : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L τ => max 0 ((-1 : ℝ) * matrixLinearDef_900 (b.1 τ)) :=
    IsExpNormAbsExistsPred2.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) h_eq_hyp_4664 h_eq_hyp_4664
  have h_step_hyp_16082 : integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L τ => (-1 : ℝ) * matrixLinearDef_900 (b.1 f)) = 0 := by
    rw [integral_le_lem_12 IsExpNormAbsExistsPred2 (-1) polynomial_rings_eq_of_mvpoly_poly_lem_1140, hmf, mul_zero]
  have h_eq_hyp_7688 : 0 < integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L τ => max 0 ((-1 : ℝ) * matrixLinearDef_900 (b.1 τ)) := by
    obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := artin_galois_lt_lem_700 IsExpNormAbsExistsPred2 CoreArithmeticNs2082 hB
    refine artin_galois_lt_lem_778 IsExpNormAbsExistsPred2 hP (fun b => le_max_left _ _) matrix_linear_eq_lem_4104 ?_
    have : 0 < Real.log (matrix_linear_eq_lem_4104.1 τ : ℝ) := Real.log_pos polynomial_rings_eq_lem_496
    refine lt_max_of_lt_right ?_
    unfold matrixLinearDef_900
    linarith
  have hfac : ∀ b : ArtinGaloisDefsNs6 L τ, artinGaloisDef_118 b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [artin_galois_eq_lem_5824, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have matrix_linear_exists_lem_288 : ∀ b : ArtinGaloisDefsNs6 L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * matrixLinearDef_900 (b.1 f) + max 0 ((-1 : ℝ) * matrixLinearDef_900 (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have h_lt_hyp_1728 : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (supp_lt_lem_16 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have h_lt_hyp_2038 : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (supp_lt_lem_16 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have core_arithmetic_prop_lem_1342 : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at h_lt_hyp_1728; simp at h_lt_hyp_1728
    have h_lt_hyp_1550 := supp_lt_lem_16 b.1 core_arithmetic_eq_zero_lem_46
    have h_eq_hyp_4984 := supp_lt_lem_16 b.1 h_le_hyp_8702
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h core_arithmetic_prop_lem_1342
      have hz : ∀ u, artinGaloisDef_118 b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else core_arithmetic_prop_lem_2 r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [artin_galois_eq_lem_5824]
        split_ifs with hu
        · exact artin_galois_eq_zero_lem_26 b (γ (u / 2))
        · unfold core_arithmetic_prop_lem_2
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one h_lt_hyp_1728]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (h_step_hyp_45622.le (artinGaloisDef_118 b.1) hc hz).2 (artin_galois_ne_zero_lem_664 b.1)
      rw [hfac, one_mul, artin_galois_eq_lem_5824, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos h_lt_hyp_1728 n)] at this
    have linear_recurrence_eq_lem_476 := key 0 (by norm_num)
    have linear_recurrence_eq_lem_486 := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486
    have convexMeasureDef_642 := Real.log_le_log (by positivity) linear_recurrence_eq_lem_476
    have l1 := Real.log_le_log (by positivity) linear_recurrence_eq_lem_486
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at convexMeasureDef_642
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold matrixLinearDef_900
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    IsExpNormAbsExistsPred2.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := IsExpNormAbsExistsPred2.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := IsExpNormAbsExistsPred2.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    IsExpNormAbsExistsPred2.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := convex_measure_le_lem_610 IsExpNormAbsExistsPred2 h3 h4 matrix_linear_exists_lem_288
  rw [convex_measure_eq_zero_lem_692 IsExpNormAbsExistsPred2 h2 hP, convex_measure_eq_zero_lem_692 IsExpNormAbsExistsPred2 h1 hBf, integral_le_lem_12 IsExpNormAbsExistsPred2 _ hA, integral_le_lem_12 IsExpNormAbsExistsPred2 _ hC, h_step_hyp_16082] at hm
  show integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end Arithmetic2.EffectiveForm
