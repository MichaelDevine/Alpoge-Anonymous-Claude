import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.AbelianHeights.AbelianHeightsNs112Mono
import Proofs.SchemesCurves.CoreArithmeticNs50SumLe4

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs322
open CategoryTheory Module NumberField IsDedekindDomain SmoothCurve EffectiveForm

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : ArtinGaloisNs2378 f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (computable_abs_sum_iff_lem.1 (b p))⟩

theorem artin_galois_eq_lem_3848 {α : Type} [PolynomialRingsNs10 α] {f : α → ℕ} (h : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 fun a => expDef_4 (1 / (f a + 1)) :=
  ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (.const (expDef_4 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem abelian_heights_le_of_computable_lem {f : ℕ × ℕ × ArtinGaloisNs2132 → ℝ} (h : ArtinGaloisNs2378 f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, expDef_4 (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, expDef_4 (1 / (p.2.2 + 1))) :=
    h.comp (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (artin_galois_eq_lem_3848 (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (computable_abs_sum_iff_lem.1 (b (g, d, n)))⟩

theorem abelian_heights_eq_lem_2048 (f : ValAbsStruct2) (h : IsPrimeSpectrumFinrankValExistsPred4) : ∃ c : ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), finrank ℚ F ≤ d → C.genus = g →
      degree_2 C 2 - degree_2 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), (valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, expDef_4 ε) := by
  obtain ⟨c, prod_eq_of_matrix_sum_lem, h⟩ := h
  have t : ArtinGaloisNs2378 fun p : ℕ × ℕ × ArtinGaloisNs2132 => expDef_4 (p.2.2.val / 2) :=
    ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, expDef_4 (p.2.2.val / 2)),
    prod_eq_of_matrix_sum_lem.comp (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.genus - 2 : ℝ) (combinatorics_graph_le_lem_538 C.genus '' {s | IsSumSchemeExistsPred C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < valAbsDef C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | convexMeasureDef_14 C l ≠ 0}, _ + _
  linarith

theorem abelian_heights_le_of_prime_spectrum_lem_6 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) {g : ℕ} (hg : 2 ≤ g) (e : C.genus = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : convexMeasureDef_14 C l ≠ 0) : (1 : ℝ) ≤ sumDef_256 C l ∧ (sumDef_256 C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ sumDef_256 C l ∧ sumDef_256 C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := FewOptimal.val_exists_of_prime_spectrum_lem_2 C l
    · rw [sumDef_256, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show sumDef_256 C l = min (2 * g - 2) (3 * ν) by
        rw [sumDef_256, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem polynomial_rings_prop_of_finrank_lem (f : ValAbsStruct2) (s : SchemesCurvesStruct284) (h : IsPrimeSpectrumFinrankValExistsPred4) (h' : CoreArithmeticNs956) : ∃ c : ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ g → 0 < ε →
      c (g, d, expDef_4 ε) ≤ A → finrank ℚ F ≤ d → C.genus = g → CoreArithmeticNs190 C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := abelian_heights_eq_lem_2048 f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, core_arithmetic_eq_lem_19620, norm_sum_le_lem_4⟩ : ∃ u : ℕ × ℕ × ArtinGaloisNs2132 → ArtinGaloisNs2132, ArtinGaloisNs2378 u ∧ ∀ p, u p = expDef_4 (p.2.2.val / 6) :=
    ⟨_, ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [norm_sum_le_lem_4] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, mvpoly_poly_eq_lem_1066, c0, combinatoricsGraphDef_290, c1⟩ := AbelianHeightsNs112.MatrixLinearNs108 hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * valAbsDef C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, valAbsDef C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have matrix_linear_eq_lem_1168 := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, valAbsDef C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((FewOptimal.abelian_heights_le_lem_1010 F C l (e ▸ hg)).2.1.trans
      (abelian_heights_le_of_prime_spectrum_lem_6 C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, sumDef_256 C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : convexMeasureDef_14 C l = 0 => left_ne_zero_of_mul hl (by simp [sumDef_256, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(FewOptimal.abelian_heights_le_lem_1010 F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (abelian_heights_le_of_prime_spectrum_lem_6 C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := AbelianHeightsNs112.matrix_linear_eq_lem_10600 F
  have eL := mul_nonneg hε.le hL
  have coreArithmeticDef_430 := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have polynomial_rings_le_lem_1128 := abs_nonneg A₂
  rw [fs, matrix_linear_eq_lem_1168] at h1
  rw [matrix_linear_eq_lem_1168] at hC
  rw [mvpoly_poly_eq_lem_1066] at h2
  have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left h1 c0.le
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_right combinatoricsGraphDef_290 eL
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right combinatoricsGraphDef_290 coreArithmeticDef_430
  have polynomial_rings_exists_lem_690 := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right combinatoricsGraphDef_290 a3)
  have core_arithmetic_le_lem_4402 := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have val_fld_2500 := mul_le_mul_of_nonneg_left hT c0.le
  have val_fld_2352 := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, CoreArithmeticNs50.le s (AbelianHeightsNs112.mono h2 ?_), CoreArithmeticNs50.le s (AbelianHeightsNs112.mono h2 ?_)⟩
  · rw [fs, matrix_linear_eq_lem_1168]
    linarith
  · rw [fs]
    linarith
  · rw [fs, mvpoly_poly_eq_lem_1066, sp]
    linarith

theorem sum_le_lem_4 (f : ValAbsStruct2) (s : SchemesCurvesStruct284) (h : CoreArithmeticNs956) : IsIdealNormIdealDiscrExistsPred2 := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, coreArithmeticDef_2748, hA⟩ := abelian_heights_le_of_computable_lem t
  refine ⟨A, coreArithmeticDef_2748, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨CoreArithmeticNs50.le s (AbelianHeightsNs112.mono h1 (by linarith)), by linarith⟩

theorem matrix_linear_le_lem_536 {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem IsConvexMeasureLePred100 (f : ValAbsStruct2) {c : ℕ × ℕ × ArtinGaloisNs2132 → ℝ} (t : ArtinGaloisNs2378 c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ g → 0 < ε →
      c (g, d, expDef_4 ε) ≤ A → finrank ℚ F ≤ d → C.genus = g → CoreArithmeticNs190 C g ε A) : IsIdealNormIdealDiscrExistsPred4 := by
  obtain ⟨u, core_arithmetic_eq_lem_19620, norm_sum_le_lem_4⟩ : ∃ u : ℕ × ℕ → ArtinGaloisNs2132, ArtinGaloisNs2378 u ∧ ∀ p, u p = expDef_4 (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, artin_galois_eq_lem_3848 (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, coreArithmeticDef_2748, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, coreArithmeticDef_2748, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [norm_sum_le_lem_4] at hA
  obtain ⟨ε, h_eq_hyp_9224⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← h_eq_hyp_9224] at hA
  have ε0 : 0 < ε := by rw [h_eq_hyp_9224]; positivity
  have h_eq_hyp_8616 : ε * (8 * g + 1) = 1 := by rw [h_eq_hyp_9224]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have val_fld_3528 := matrix_linear_le_lem_536 hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := AbelianHeightsNs112.MatrixLinearNs108 hg
  have hk : ∀ l, convexMeasureDef_14 C l ≠ 0 → ∃ k : ℕ, IsSchemeExistsPred10 C (l.valuation F).valuationSubring k ∧
      κ * valAbsDef C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := CoreArithmeticNs50.artin_galois_prop_lem_2850 mp (hν l hl)
    have val_fld_3136 : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (AbelianHeightsNs112.abelian_heights_eq_lem_564 (by simpa [h] using h1))) bot_le))
    have a1 := ((FewOptimal.abelian_heights_le_lem_1010 F C l (hC ▸ hg)).2.2 _ h1).trans (FewOptimal.abelian_heights_le_lem_224 (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left val_fld_3136 (le_trans (by norm_num) val_fld_3528)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 val_fld_3528
    push_cast
    linarith [congrArg (· * valAbsDef C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : convexMeasureDef_14 C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).abelian_heights_eq_lem_2630 F C (𝟙 _) f1.toFinset k AbelianHeightsNs112.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * valAbsDef C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := AbelianHeightsNs112.matrix_linear_eq_lem_10600 F
  have a0 := abs_nonneg (c (g, d, expDef_4 ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, h_eq_hyp_8616, one_mul]
  have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end Arithmetic2.Parshin.AbelianHeightsNs322

namespace Arithmetic2.EffectiveForm
open Parshin AbelianHeightsNs322

theorem abelian_heights_eq_lem_2956 : IsWittSubspaceEqPred408 := fun f s h h' => by
  obtain ⟨c, t, b⟩ := AbelianHeightsNs322.polynomial_rings_prop_of_finrank_lem f s h h'
  obtain ⟨A, coreArithmeticDef_2748, hA⟩ := abelian_heights_le_of_computable_lem t
  exact ⟨⟨A, coreArithmeticDef_2748, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, sum_le_lem_4 f s h',
    IsConvexMeasureLePred100 f t b⟩

end Arithmetic2.EffectiveForm
