module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsMvpoly
public import Proofs.ArtinGalois.ArtinGaloisValuesNs4MvpolyPolyMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisValuesNs

section Values
variable {K F : Type} [Field K] [Field F]

private lemma artin_galois_mem_lem_24 (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [Arithmetic2.V.CoreArithmeticNs62.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma artin_galois_eq_zero_lem_6 (z : Arithmetic2.V.CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  simp only [Arithmetic2.V.CoreArithmeticNs62.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma polynomial_rings_mem_lem_6 (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x y : K} (hxy : x / y ∈ z.A) (hy : y ∈ z.A) (h0 : y ≠ 0)
    (h_step_hyp_21172 : z.val y ≠ 0) : z.val (x / y) = z.val x / z.val y := by
  rw [eq_div_iff h_step_hyp_21172, ← artin_galois_mem_lem_24 z hxy hy, div_mul_cancel₀ x h0]

end Values

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : MvPolynomial σ ℤ} (hq : Bounded2 g q) :
    Bounded2 g' q :=
  ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private lemma artin_galois_prop_lem_2314 {g' : ℕ} (hΦ : Φ.PolynomialRingsNs1340 g c U T) (h : g ≤ g') : Φ.PolynomialRingsNs1340 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => CoreArithmeticNs2600.artin_galois_prop_lem_3028 h (core_arithmetic_eq_lem_23628 j),
    fun l => ⟨CoreArithmeticNs2600.artin_galois_prop_lem_3028 h (h7 l).1, fun i => CoreArithmeticNs2600.artin_galois_prop_lem_3028 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, e⟩ := h3 a b l
  exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 h hq, e⟩

private lemma artin_galois_le_lem_3376 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Φ.n + 1 ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := ha i i
    have h2 := ha i j
    rw [if_pos rfl] at h1
    rw [← hij, h1, if_neg coeff_ne_zero_of_val_lem] at h2
    exact one_ne_zero h2
  have := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at this
  have := hΦ.2.1
  omega

private lemma card_le_lem_232 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have := hΦ.2.1
  have h1 := Finset.card_le_univ U
  have h2 := Finset.card_le_univ T
  simp only [Fintype.card_fin] at h2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private lemma log_exists_of_fin_place_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (abelianHeightsDef_16 : F) (hf : abelianHeightsDef_16 ≠ 0) (d : ι₀ → F) (hP : ∀ i, d i ≠ 0 → P i) (N : ℝ)
    (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w abelianHeightsDef_16) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim abelianHeightsDef_16 d)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / abelianHeightsDef_16)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => abelianHeightsDef_16) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w abelianHeightsDef_16 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim abelianHeightsDef_16 d)) := (Set.finite_range _).bddAbove
  have hSM : w abelianHeightsDef_16 ≤ ⨆ j : Option ι₀, w (j.elim abelianHeightsDef_16 d) := le_ciSup hbdd none
  obtain ⟨j₀, prop_fld_236⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim abelianHeightsDef_16 d))
  cases j₀ with
  | none =>
    change w abelianHeightsDef_16 = _ at prop_fld_236
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false,
      sub_zero, add_zero]
    rw [← prop_fld_236]
    linarith
  | some i =>
    change w (d i) = _ at prop_fld_236
    have h_lt_hyp_842 : 0 < w (d i) := by rw [prop_fld_236]; exact hS.trans_le hSM
    have core_arithmetic_exists_lem_828 : d i ≠ 0 := fun h => by rw [h, map_zero] at h_lt_hyp_842; exact lt_irrefl _ h_lt_hyp_842
    refine ⟨some ⟨i, hP i core_arithmetic_exists_lem_828⟩, ?_⟩
    have hl : Real.log (w ((some ⟨i, hP i core_arithmetic_exists_lem_828⟩ : Option {i // P i}).elim 1 fun β => d β.1 / abelianHeightsDef_16)) =
        Real.log (w (d i)) - Real.log (w abelianHeightsDef_16) := by
      rw [Option.elim_some, map_div₀, Real.log_div h_lt_hyp_842.ne' hS.ne']
    rw [hl, ← prop_fld_236]
    split <;> linarith

open Classical in
private lemma ideal_norm_ideal_exists_of_fin_place_lem {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    Arithmetic2.V.infPlaceFinPlaceDef_4 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [Arithmetic2.V.infPlaceFinPlaceDef_4]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra h_mem_hyp_3222
  apply hw
  simp [hc w h_mem_hyp_3222, hj, hu]

private lemma artin_galois_le_of_finrank_lem_6 {F : Type} [Field F] [NumberField F] (ω : PolynomialRingsNs1216 ρ) {G G' : ℕ → ℕ}
    {g₁ : ℕ} (h₁ : 2 * (g + 1) ≤ g₁ + 1) (h₂ : 2 * G g₁ ≤ G' g)
    (h₃ : 2 * G (g₁ + finrank ℚ F) ≤ G' (g + finrank ℚ F)) (c : γ → F) (x : Fin (r + 1) → F) :
    2 * ω.mvpolyPolyDef_786 G g₁ c x ≤ ω.mvpolyPolyDef_786 G' g c x := by
  have hh : 0 ≤ logHeight x := logHeight_nonneg x
  have hA : 0 ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 x + ∑ j, logHeight₁ (c j) :=
    add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hB : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have e₁ : 2 * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / ((g : ℝ) + 1) := by
    have h : (2 * ((g : ℝ) + 1)) ≤ (g₁ : ℝ) + 1 := by exact_mod_cast h₁
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e₂ : (2 * G g₁ : ℝ) ≤ G' g := by exact_mod_cast h₂
  have e₃ : (2 * G (g₁ + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h₃
  unfold PolynomialRingsNs1216.mvpolyPolyDef_786
  nlinarith [mul_le_mul_of_nonneg_right e₁ hh, mul_le_mul_of_nonneg_right e₂ hA, mul_le_mul_of_nonneg_right e₃ hB]

private lemma polynomial_rings_prop_of_finrank_lem {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (d : ℕ) :
    G^[4] g ≤ G' g ∧ 2 * (g + 1) ≤ G^[3] g + 1 ∧ 2 * G (G^[3] g) ≤ G' g ∧
      2 * G (G^[3] g + d) ≤ G' (g + d) := by
  have hG := matrix_eq_zero_lem_168.1
  have hj : ∀ b, jump G b ≤ G' b := fun b => by simpa using matrix_eq_zero_lem_168.2 b
  have h_step_hyp_46212 : ∀ b n, n ≤ 6 → G^[n] b ≤ G' b := fun b n hn =>
    (hG.core_arithmetic_le_lem_3712 (le_trans (by linarith [hG.core_arithmetic_le_lem_2840 b])
      (hG.core_arithmetic_le_lem_2330 (by norm_num : 2 ≤ 99) le_rfl))).trans (hj b)
  refine ⟨h_step_hyp_46212 g 4 (by norm_num), ?_, ?_, ?_⟩
  · have h1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; exact hG.core_arithmetic_le_lem_36 g
    have h2 : g + 1 + (g + 1) ≤ G^[2] g := hG.log_le_lem_14 h1 h1
    have h3 : G^[2] g ≤ G^[3] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    omega
  · show 2 * G^[4] g ≤ G' g
    have h2 : 2 ≤ G^[4] g := le_trans (by omega) (hG.artin_galois_le_lem_3310 4 g)
    exact (hG.tensor_liouville_le_lem_8 h2 le_rfl : 2 * G^[4] g ≤ G^[5] g).trans (h_step_hyp_46212 g 5 (by norm_num))
  · have ha : G^[3] g ≤ G^[3] (g + d) := hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right g d)
    have hb : d ≤ G^[3] (g + d) := le_trans (Nat.le_add_left d g) (hG.core_arithmetic_le_lem_262 3 _)
    have hd : G (G^[3] g + d) ≤ G^[5] (g + d) := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 ha hb)
    have h2 : 2 ≤ G^[5] (g + d) := le_trans (by omega) (hG.artin_galois_le_lem_3310 5 _)
    exact (hG.tensor_liouville_le_lem_8 h2 hd : 2 * G (G^[3] g + d) ≤ G^[6] (g + d)).trans (h_step_hyp_46212 _ 6 (by norm_num))

end ArtinGaloisValuesNs

open ArtinGaloisValuesNs in
theorem artin_galois_eq_lem_4502 : ArtinGaloisValuesNs := by
  classical
  intro G G' matrix_eq_zero_lem_168 hT h_le_hyp_1704 h_step_hyp_22864 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hb h_mem_hyp_2296 s hs hs0 h_integral_hyp_2 F _ _ z hz V hV
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨val_fld_3474, hB1, val_fld_2436, val_fld_5392⟩ := polynomial_rings_prop_of_finrank_lem (g := g) matrix_eq_zero_lem_168 (finrank ℚ F)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  set y := polynomialRingsDef_1208 c U ξ T
  let E : ArtinGaloisNs758 := CoreArithmeticNs2600.polynomialRingsDef_336 hΦ
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := hT.1.1
  have h_step_hyp_12012 : PolynomialRingsNs10.IsArtinGaloisEqPred4 G := hT.1.2.2.2.2.2.2.2.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  have hf2 : AlgOfSize (G^[2] g) y f := CoreArithmeticNs2600.artin_galois_prop_of_mvpoly_poly_lem_342 hT hG hΦ h_mem_hyp_2296 hs
  have h0 : AlgOfSize (G g) y 0 := by
    have h := (h_mem_hyp_2498 E g (ξ b) (ξ b) (hΦ.2.2.2.2.2.2 b).1 (hΦ.2.2.2.2.2.2 b).1).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have matrix_linear_le_lem_2438 : ∀ i, E.ConvexMeasureNs1988 (G^[2] g) (fun j => ((Φ.D i).restrictScalars ℚ) (E.y j)) := fun i => by
    have hc := card_le_lem_232 hΦ
    have hg2 : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
    refine ⟨hc.trans hg2, hc.trans hg2, fun j => ?_⟩
    rcases j with j | t
    · change AlgOfSize _ y (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]
      exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hle (i := 1) (by norm_num)) h0
    · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 hg2 ((hΦ.2.2.2.2.2.2 t).2 i)
  have hDf : ∀ i, AlgOfSize (G^[3] g) y (Φ.D i f) := fun i =>
    h_step_hyp_12012 E (G^[2] g) ((Φ.D i).restrictScalars ℚ) f (matrix_linear_le_lem_2438 i) hf2
  have hfi : AlgOfSize (G^[3] g) y f⁻¹ := (h_mem_hyp_2498 E (G^[2] g) f f hf2 hf2).2.2.2.1
  have hq : ∀ i, AlgOfSize (G^[4] g) y (Φ.D i f / f) := fun i => by
    rw [div_eq_mul_inv]
    exact (h_mem_hyp_2498 E (G^[3] g) _ _ (hDf i) hfi).2.1
  have h_step_hyp_50860 : ∀ {a}, AlgOfSize (G^[4] g) y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun ha =>
    hz _ (CoreArithmeticNs2600.artin_galois_prop_lem_3028 val_fld_3474 ha)
  have hfA : f ∈ z.A := (h_step_hyp_50860 (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hle (by norm_num)) hf2)).1
  have hfz : z.val f ≠ 0 := (h_step_hyp_50860 (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hle (by norm_num)) hf2)).2 hs0
  have h_norm_lt_hyp_44 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := fun i =>
    polynomial_rings_mem_lem_6 z (h_step_hyp_50860 (hq i)).1 hfA hs0 hfz
  obtain ⟨h, hh⟩ := ArtinGaloisValuesNs4.convex_measure_prop_lem_20 Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => ArtinGaloisValuesNs4.mvpolyPolyMvpolyDef_186 (h i)
  have hδ : ∀ i p, aeval x (δ i p) = Φ.D i (aeval x p) := fun i p =>
    ArtinGaloisValuesNs4.artin_galois_eq_of_mvpoly_poly_lem_210 (Φ.D i) (hh i) p
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), PolynomialRingsNs808 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n :=
    fun L _ _ x' hx' h0 =>
      ArtinGaloisValuesNs4.artin_galois_prop_of_mvpoly_poly_lem_34 hρ Φ hb h_mem_hyp_2296 hh hs0 h_integral_hyp_2 L x' hx' (h0 none) fun i => h0 (some i)
  have hτ : ∀ j, aeval x (τ j) = j.elim f fun i => Φ.D i f := by
    intro j
    cases j with
    | none => rfl
    | some i => exact hδ i s
  have h_mem_hyp_4058 : ∀ j, AlgOfSize (G^[3] g) y (aeval x (τ j)) := by
    intro j
    rw [hτ]
    cases j with
    | none => exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hle (by norm_num)) hf2
    | some i => exact hDf i
  have h_le_hyp_2018 : Φ.PolynomialRingsNs1340 (G^[3] g) c U T := artin_galois_prop_lem_2314 hΦ (hG.core_arithmetic_le_lem_262 3 g)
  have matrix_linear_eq_lem_13028 : IsTendstoExistsPred6 (G (G^[3] g)) y z := fun a ha => hz a (CoreArithmeticNs2600.artin_galois_prop_lem_3028 val_fld_3474 ha)
  have hcard : Fintype.card (Option (Fin Φ.n)) ≤ G^[3] g := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (artin_galois_le_lem_3376 hΦ).trans (hG.core_arithmetic_le_lem_262 3 g)
  have h₁ := h_step_hyp_22864 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T h_le_hyp_2018 b hb h_mem_hyp_2296 (Option (Fin Φ.n)) τ hcard h_mem_hyp_4058 hcodim
    F z matrix_linear_eq_lem_13028 V hV
  have h₂ := h_le_hyp_1704 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T h_le_hyp_2018 F z matrix_linear_eq_lem_13028
  have key : ∀ w ∈ V, ∃ mvpolyPolyDef_574 : Option {β : K × Fin Φ.n // AlgOfSize (G^[3] g) y β.1 ∧ Φ.D β.2 β.1 ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (mvpolyPolyDef_574.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))) -
            if ∃ _ : Unit, w (mvpolyPolyDef_574.elim 1 fun β => z.val β.1.1) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w _
    have hP : ∀ i, z.val (Φ.D i f) ≠ 0 → Φ.D i f ≠ 0 := fun i hi hD => hi (by rw [hD, artin_galois_eq_zero_lem_6])
    obtain ⟨c₀, hc₀⟩ := log_exists_of_fin_place_lem w (fun i => Φ.D i f ≠ 0) (z.val f) hfz (fun i => z.val (Φ.D i f)) hP
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c₀.map fun i => ⟨(f, i.1), CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hle (by norm_num)) hf2, i.2⟩, ?_⟩
    have e₁ : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (Φ.D i f)) := by
      funext j
      rw [hτ]
      cases j <;> rfl
    rw [e₁]
    cases c₀ with
    | none => simpa using hc₀
    | some i => simpa [h_norm_lt_hyp_44] using hc₀
  choose! mvpolyPolyDef_574 h_step_hyp_22396 using key
  refine le_trans ?_ ((add_le_add h₁ (h₂ (fun _ => none) fun w => if w ∈ V then mvpolyPolyDef_574 w else none)).trans ?_)
  · rw [ideal_norm_ideal_exists_of_fin_place_lem _ _ rfl (fun _ => rfl) V _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [hw, ↓reduceIte]
    convert h_step_hyp_22396 w hw
  · have hE := artin_galois_le_of_finrank_lem_6 (g := g) ω hB1 val_fld_2436 val_fld_5392 (fun j => z.val (algebraMap k K (c j)))
      fun l => z.val (ξ l)
    linarith

end Corollaries.LogCotangent
