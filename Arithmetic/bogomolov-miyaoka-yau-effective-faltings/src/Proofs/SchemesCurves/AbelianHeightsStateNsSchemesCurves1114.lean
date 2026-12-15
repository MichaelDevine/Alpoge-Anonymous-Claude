import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open CategoryTheory AlgebraicGeometry Module

theorem schemes_curves_prop_lem_1114 {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : MatrixLinearNs364 b m s z) (hb : b ⊆ b') : MatrixLinearNs364 b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem schemes_curves_prop_lem_328 {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : IsCardLePred18 τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : IsCardLePred18 τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem schemes_curves_eq_lem_3702 {Φ : SchemesCurvesNs914} {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E)
    (w : φ.C.X) : Φ.π (φ.i w) = sum_eq_lem_44 φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem schemes_curves_le_of_mvpoly_poly_lem_2 {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ logHeightSuppCoeffDef G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem schemes_curves_eq_lem_246 : IsCoreArithmeticEqPred1310 := by
  classical
  intro _ hU hV val_fld_2436 hR h_step_hyp_10226 val_fld_5846 hA h_mem_hyp_3848 h_step_hyp_20206 h_step_hyp_33864 h_mem_hyp_3946 h_step_hyp_24052 Φ ν ν' s r k n hgen hfm hpres
  have h_card_exists_hyp : IsCoreArithmeticNeZeroPred26 Φ.c := fun y => (val_fld_5846 Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, IsUnitAt z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ localRing z :=
    h_step_hyp_33864 Φ.X ν ν' Φ.c s r k h_card_exists_hyp hpres
  choose O j h_mem_hyp_2612 hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, h_ne_hyp_326, h_integrable_hyp_114⟩ := h_step_hyp_20206 Φ.X Φ.T Φ.π Φ.c O h_card_exists_hyp hgen h_mem_hyp_2612
  choose h_det_mem_hyp_6 hWV h_step_hyp_28078 h_step_hyp_52130 h_step_hyp_27960 using h_integrable_hyp_114
  choose y hy using h_det_mem_hyp_6
  obtain ⟨IsPrimeCardLePred, P, h_ne_hyp_344⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin IsPrimeCardLePred), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).wittSubspaceDef_970).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).wittSubspaceDef_970,
        IsRegularOn ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨h_mem_hyp_2694, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := h_step_hyp_52130 i w hwV
        have hu := (P l).unit w h_mem_hyp_2694
        have hc := (val_fld_5846 Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w h_mem_hyp_2694).1
  obtain ⟨N₀, hN₀⟩ := val_fld_2436 Φ (Fin ν₁) (Fin IsPrimeCardLePred) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).wittSubspaceDef_970) h_ne_hyp_326 h_ne_hyp_344
    (fun i => ⟨hWV i, h_step_hyp_28078 i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (h_step_hyp_27960 i w hw)⟩) hS'
  have hpat := fun l => h_step_hyp_24052 Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b h_step_hyp_52800 ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, sumDef_264, h_step_hyp_7254⟩ := h_mem_hyp_3848 Φ E φ x
  obtain ⟨l₁, hl₁, coreArithmeticDef_2274⟩ := h_mem_hyp_3946 Φ.X ν ν' Φ.c s r k h_card_exists_hyp hpres E (x.1 ≫ φ.i) a b m ha hb
  have IsConvexMeasureExistsPred82 := fun l => hpat l E φ τ κ z G sumDef_264 h_step_hyp_52800
  choose PolynomialRingsNs1146 h_card_hyp_116 h_step_hyp_52150 h_step_hyp_15376 using IsConvexMeasureExistsPred82
  have matrix_linear_exists_lem_288 : ∀ w : φ.C.X, Φ.π (φ.i w) = sum_eq_lem_44 φ.t := schemes_curves_eq_lem_3702 φ
  have hq : sum_eq_lem_44 φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : sum_eq_lem_44 (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have h_witt_ne_hyp : ∀ i, sum_eq_lem_44 (x.1 ≫ φ.i) ∈ W i → sum_eq_lem_44 φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (sum_eq_lem_44 (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, matrix_linear_exists_lem_288] at h1
  obtain ⟨⟨h_step_hyp_62636, h_norm_hyp, h_step_hyp_57682⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨matrix_linear_eq_lem_546, h_step_hyp_13780, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have zmodDef_48 : ∀ i, sum_eq_lem_44 (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      Value2 φ.q (η i / Φ.c (sum_eq_lem_44 φ.q) ^ m) η' ∧
      Value2 (x.1 ≫ φ.i) (η i / Φ.c (sum_eq_lem_44 (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := h_step_hyp_27960 i _ hi
    have hreg : η i / Φ.c (sum_eq_lem_44 φ.q) ^ m ∈ localRing (sum_eq_lem_44 φ.q) := by
      rw [hq]
      exact h_step_hyp_52130 i _ (by rw [matrix_linear_exists_lem_288]; exact h_witt_ne_hyp i hi)
    exact ⟨matrix_linear_eq_lem_546 ⟨_, hreg⟩, h_step_hyp_62636 ⟨_, hu.2.1⟩, (h_step_hyp_13780 _ _).2 ⟨hreg, rfl⟩, (h_norm_hyp _ _).2 ⟨hu.2.1, rfl⟩,
      (h_step_hyp_57682 _).2 hu⟩
  choose η' α val_fld_128 hα hα0 using zmodDef_48
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // sum_eq_lem_44 (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion PolynomialRingsNs1146, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact h_step_hyp_7254 ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => h_step_hyp_52130 i _ (by rw [matrix_linear_exists_lem_288]; exact h_witt_ne_hyp i hi)) (val_fld_128 i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => h_card_hyp_116 l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ logHeightSuppCoeffDef G + (finrank ℚ E : ℝ) := by
      have := schemes_curves_le_of_mvpoly_poly_lem_2 G
      positivity
    refine schemes_curves_prop_lem_328 (h_step_hyp_52150 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, h_nat_deg_hyp_62⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', h_step_hyp_38598, h_step_hyp_34142⟩ := h_nat_deg_hyp_62 _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ h_step_hyp_38598, ?_⟩
      have h_lt_hyp_1032 : η i ≠ 0 := fun h => (h_step_hyp_27960 i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := coreArithmeticDef_2274 (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) h_step_hyp_34142 (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (schemeDef_124 _), (h_step_hyp_10226 E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, h_step_hyp_25176, h_eq_hyp_5914⟩ := h_step_hyp_15376 l β' (η i) (η' i hi) hβ' supp_coeff_le_of_mvpoly_poly_lem_80 (val_fld_128 i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h_step_hyp_25176⟩,
        schemes_curves_prop_lem_1114 h_eq_hyp_5914 ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
