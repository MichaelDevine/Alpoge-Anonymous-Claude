import Proofs.SchemesCurves.SchemeSettingArtinGaloisNs206

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

theorem abelian_heights_eq_lem_2700 : IsSchemesCurvesEqPred250 := by
  intro hN hL hl F E _ _ _ _ _ C C' p 𝒳 f i hp hf h hh
  have fin := (hN E _ C' 𝒳 f i hf.1).2
  have core_arithmetic_le_lem_5908 : ∀ P : HeightOneSpectrum (𝓞 E), Finite (Node2 f P.asIdeal) := fun P =>
    .of_injective _ (sigma_mk_injective (β := fun P : PrimeSpectrum (𝓞 E) => Node2 f P.asIdeal) (i := ⟨_, P.isPrime⟩))
  have hS : {P : HeightOneSpectrum (𝓞 E) | Nonempty (Node2 f P.asIdeal)}.Finite :=
    ((Set.finite_range fun x : Σ P : PrimeSpectrum (𝓞 E), Node2 f P.asIdeal => x.1.asIdeal).preimage
      (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset
        fun P ⟨q⟩ => ⟨⟨⟨_, P.isPrime⟩, q⟩, rfl⟩
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos), nodeSum, finsum_eq_sum_of_support_subset (s := hS.toFinset) _
    fun P hP => by_contra fun e => hP (have := not_nonempty_iff.1 fun c => e (hS.mem_toFinset.2 c); finsum_of_isEmpty _)]
  convert hh E C' p hS.toFinset (fun P => ∑ᶠ q : Node2 f P.asIdeal, q.1.2) hp fun l _ => ?_ using 2 with P
  · have := Fintype.ofFinite (Node2 f P.asIdeal)
    simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_mul]
  obtain ⟨𝒴, g, j, e, h1, h2⟩ := hl E C' 𝒳 f i l hf
  refine ((hL E C' l).2.2.2 _).2 ⟨𝒴, g, j, h1, ?_⟩
  have := Fintype.ofFinite (Node2 f l.asIdeal)
  have := (hN E _ C' 𝒴 g j h1.1).2
  have : Finite (Node2 g (maximalIdeal _)) := .of_injective _ (sigma_mk_injective
    (β := fun P : PrimeSpectrum (Local2 l) => Node2 g P.asIdeal) (i := ⟨maximalIdeal _, inferInstance⟩))
  have := Fintype.ofFinite (Node2 g (maximalIdeal _))
  simp only [finsum_eq_sum_of_fintype, ← h2]
  rw [← Finset.sum_map Finset.univ e fun q => q.1.2]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem abelian_heights_eq_lem_934 (hD : IsFinrankLogLtPred) (hR : RankEq) (hL : PrimeSpectrumIdealValStruct6) (hδ : IsFinrankLePred16) : IsSchemesCurvesLePred := by
  rintro hF g d ε A hg h F E _ _ _ _ _ C C' p 𝒳 f i hp hd rfl hf n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f1 f2 hκ rfl hΔ hN
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h F C Δ N hd rfl hΔ hN
  have hk : κ ≤ degree_2 C 2 - degree_2 C 1 := by
    obtain ⟨r1, r2⟩ := hR F E C C' p 𝒳 f i hp hf.1 hg
    have h1 : n₁ ≤ n₂ := by rw [← f1.rank, ← f2.rank, r1, r2 2 le_rfl]; omega
    have h2 : (n₁ : ℝ) * (1 : ℕ) / 2 ≤ n₂ * (2 : ℕ) / 2 := by
      have : (n₁ : ℝ) ≤ n₂ := Nat.cast_le.2 h1
      have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg
      (show (1 : ℝ) ≤ (2 : NNReal) by norm_num))) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
    rw [hD F E C C' p 𝒳 f i hp hf.1 2 n₂ ξ₂ s₂ t₂ 2 two_pos f2 two_pos,
      hD F E C C' p 𝒳 f i hp hf.1 1 n₁ ξ₁ s₁ t₁ 2 one_pos f1 two_pos]
    linarith
  simp only [← (hL F C _).1, ← (hL F C _).2.1 hg]
  exact ⟨(hF F C).1, hk.trans mvpoly_poly_eq_lem_1986, hδ F E C C' p 𝒳 f i hp hf _ polynomial_rings_eq_lem_4406, hk.trans polynomial_rings_eq_lem_3516, hδ F E C C' p 𝒳 f i hp hf _ polynomial_rings_exists_lem_690⟩

theorem AbelianHeightsNs348.mono {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} {a b : ℝ} (h : AbelianHeightsNs348 C a)
    (e : a ≤ b) : AbelianHeightsNs348 C b := fun E _ _ _ C' p S n h1 h2 =>
  (h E C' p S n h1 h2).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem abelian_heights_eq_lem_162 (hS : IsSchemesCurvesLePred) (hL : PrimeSpectrumIdealValStruct6) : IsSchemesCurvesEqPred270 := by
  intro hF h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  refine ⟨fun g d ε hg hε => ?_, fun F _ _ g m hg hm => ?_, fun m => ?_⟩
  · obtain ⟨A1, a1⟩ := h1 g d ε hg hε
    obtain ⟨A2, a2⟩ := h3 g d ε hg hε
    obtain ⟨MatrixLinearNs2338, a3⟩ := h2 g d ε hg hε
    obtain ⟨MatrixLinearNs224, polynomial_rings_le_lem_1128⟩ := h4 g d ε hg hε
    refine ⟨|A1| + |A2| + |MatrixLinearNs2338| + |MatrixLinearNs224|, hS hF g d ε _ hg fun F _ _ C Δ N hd hC hΔ hN => ?_⟩
    obtain rfl : N = _ := funext hN
    have hs : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), φ l = ∑ l ∈ (hF F C).1.toFinset, φ l :=
      fun φ => finsum_mem_eq_finite_toFinset_sum φ (hF F C).1
    have hG : C.IsPolyPrimeSpectrumIdealMemPred (hF F C).1.toFinset := fun l hl => ((hF F C).2 l).1 (by simpa using hl)
    have := le_abs_self A1
    have := le_abs_self A2
    have := le_abs_self MatrixLinearNs2338
    have := le_abs_self MatrixLinearNs224
    have := abs_nonneg A1
    have := abs_nonneg A2
    have := abs_nonneg MatrixLinearNs2338
    have := abs_nonneg MatrixLinearNs224
    refine ⟨(a1 F C hd hC).trans (by rw [hΔ]; linarith), AbelianHeightsNs348.mono (a2 F C _ _ hd hC hG rfl) ?_,
      (a3 F C hd hC).trans (by rw [hΔ]; linarith), AbelianHeightsNs348.mono (polynomial_rings_le_lem_1128 F C _ _ hd hC hG rfl) ?_⟩
    · rw [hs, hΔ]
      linarith
    · simp only [hs, hΔ, add_mul _ ε, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      linarith
  · simpa only [(hL F _ _).1, (hL F _ _).2.2.1] using h5 F g m hg hm
  · obtain ⟨C, l, c1, c2, matrix_linear_eq_lem_12938, -⟩ := core_arithmetic_eq_lem_23628 (m + 1) m.succ_pos
    obtain ⟨𝒳, f, i, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := ((hL ℚ C l).2.2.1 _).1 matrix_linear_eq_lem_12938
    exact ⟨C, l, c1, (hL ℚ C l).1 ▸ c2, 𝒳, f, i, combinatoricsGraphDef_634, fun q => m.le_succ.trans (combinatoricsGraphDef_290 q)⟩

end Arithmetic2.Parshin.SchemeSetting
