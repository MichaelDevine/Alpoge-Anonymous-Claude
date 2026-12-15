module
public import Proofs.PolynomialRings.WittSubspaceNs874PairAbelianHeightsState
import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe
import Proofs.PolynomialRings.PolynomialRingsNs1850AbsLe2018
import Proofs.WittSubspace.GeneratedCotangentIdealNormIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private lemma sum_le_lem_1244 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma witt_subspace_ne_zero_lem_206 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have polynomial_rings_eq_lem_774 : q = -1 := by linear_combination h0
      simp [polynomial_rings_eq_lem_774] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma witt_subspace_exists_lem_168 {F : Type} [Field F] {r : ℕ} (abv : AbsoluteValue F ℝ) (x : Fin (r + 1) → F)
    (o : Fin (r + 1)) (hxo : x o = 1) : ∃ b, x b ≠ 0 ∧ ∀ l, abv (x l) ≤ abv (x b) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => abv (x l)) Finset.univ_nonempty
  refine ⟨b, fun h0 => ?_, fun l => hb l (Finset.mem_univ _)⟩
  have h1 := hb o (Finset.mem_univ _)
  rw [hxo, map_one, h0, map_zero] at h1
  linarith

private lemma exp_sum_le_lem_16 {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ι) :
    a i ≤ Real.exp (∑ j, Real.posLog (a j)) := by
  have hs : Real.posLog (a i) ≤ ∑ j, Real.posLog (a j) :=
    Finset.single_le_sum (f := fun j => Real.posLog (a j)) (fun j _ => Real.posLog_nonneg) (Finset.mem_univ i)
  rcases (ha i).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc a i = Real.exp (Real.log (a i)) := (Real.exp_log h).symm
      _ ≤ Real.exp (∑ j, Real.posLog (a j)) :=
        Real.exp_le_exp.2 ((le_max_right 0 (Real.log (a i))).trans hs)

private lemma inf_place_sum_mem_of_fin_place_log_height_lem_2 {F : Type} [Field F] [NumberField F] (z : F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, Real.posLog (w z) = 0) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) + ∑ w ∈ S, Real.posLog (w z) := by
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
    by_contra h'
    exact hw (h w h'))]

private lemma fin_place_log_height_sum_eq_zero_lem {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq]
  exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
    (finsum_nonneg fun w => Real.posLog_nonneg)

private lemma fin_place_log_height_le_of_prime_spectrum_lem {F : Type} [Field F] [NumberField F] (z : F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, Real.posLog (w z) = 0) :
    ∑ w ∈ S, Real.posLog (w z) ≤ logHeight₁ z := by
  rw [inf_place_sum_mem_of_fin_place_log_height_lem_2 z S h]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private lemma inf_place_log_height_mem_of_fin_place_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (c : ι → F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, ∀ j, Real.posLog (w (c j)) = 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) + ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) =
      ∑ j, logHeight₁ (c j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (inf_place_sum_mem_of_fin_place_log_height_lem_2 _ _ fun w hw => h w hw j).symm

private lemma fin_place_log_height_le_of_sum_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (c : ι → F) (hc : ∀ j, c j ≠ 0) (V : Finset (FinitePlace F)) (D : FinitePlace F → Prop)
    (inst : DecidablePred D) (hD : ∀ w, D w → w ∈ V ∨ ∃ j, w (c j) ≠ 1) :
    ∑ᶠ w : FinitePlace F, @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 ≤
      ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + 2 * ∑ j, logHeight₁ (c j) := by
  classical
  have hE : (⋃ j, (Function.support (fun w : FinitePlace F => Real.posLog (w (c j))) ∪
      Function.support (fun w : FinitePlace F => Real.posLog (w (c j)⁻¹)))).Finite :=
    Set.finite_iUnion fun j => (Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 _).union
      (Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 _)
  set S := V ∪ hE.toFinset
  have hout : ∀ w ∉ S, w ∉ V ∧ ∀ j, Real.posLog (w (c j)) = 0 ∧ Real.posLog (w (c j)⁻¹) = 0 := by
    intro w hw
    refine ⟨fun h => hw (Finset.mem_union_left _ h), fun j => ?_⟩
    have h' : w ∉ hE.toFinset := fun h => hw (Finset.mem_union_right _ h)
    rw [Set.Finite.mem_toFinset] at h'
    simp only [Set.mem_iUnion, Set.mem_union, Function.mem_support, not_exists, not_or, not_not] at h'
    exact h' j
  have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  set G : FinitePlace F → ℝ := fun w => (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
    ∑ j, (Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹)) with hG
  have h_le_hyp_4812 : ∀ (j : ι) (w : FinitePlace F), 0 ≤ Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹) := fun _ _ =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have matrix_linear_exists_lem_288 : ∀ w, @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 ≤ G w := by
    intro w
    have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h_le_hyp_4812 j w
    by_cases h_le_hyp_2874 : D w
    · rw [if_pos h_le_hyp_2874]
      rcases hD w h_le_hyp_2874 with hV | ⟨j, hj⟩
      · simp only [hG, if_pos hV]
        linarith
      · have hj' : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
            Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹) := by
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · have h1 : 1 < w (c j)⁻¹ := by
              rw [map_inv₀]
              exact (one_lt_inv₀ ((FinitePlace.pos_iff (w := w)).2 (hc j))).2 hlt
            have h2 := Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.ideal_norm_ideal_le_of_fin_place_lem_34 w h1
            have h3 : Real.log (w (c j)⁻¹) ≤ Real.posLog (w (c j)⁻¹) := le_max_right _ _
            have h4 : 0 ≤ Real.posLog (w (c j)) := Real.posLog_nonneg
            linarith
          · have h2 := Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.ideal_norm_ideal_le_of_fin_place_lem_34 w hgt
            have h3 : Real.log (w (c j)) ≤ Real.posLog (w (c j)) := le_max_right _ _
            have h4 : 0 ≤ Real.posLog (w (c j)⁻¹) := Real.posLog_nonneg
            linarith
        have hsj := Finset.single_le_sum (f := fun j => Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹))
          (fun j _ => h_le_hyp_4812 j w) (Finset.mem_univ j)
        have hV0 : 0 ≤ (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
          split_ifs
          · exact hN w
          · exact le_rfl
        simp only [hG]
        linarith
    · rw [if_neg h_le_hyp_2874]
      have hV0 : 0 ≤ (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact hN w
        · exact le_rfl
      simp only [hG]
      linarith
  have h_step_hyp_57882 : ∀ w ∉ S, G w = 0 := by
    intro w hw
    obtain ⟨hwV, hj⟩ := hout w hw
    simp only [hG, if_neg hwV, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [(hj j).1, (hj j).2, add_zero]
  have hnn : ∀ w, 0 ≤ @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
    intro w
    split_ifs
    · exact hN w
    · exact le_rfl
  rw [finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
    by_contra h'
    have h1 := matrix_linear_exists_lem_288 w
    rw [h_step_hyp_57882 w h'] at h1
    exact hw (le_antisymm h1 (hnn w)))]
  refine (Finset.sum_le_sum fun w _ => matrix_linear_exists_lem_288 w).trans ?_
  simp only [hG]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.sum_comm, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add (fin_place_log_height_le_of_prime_spectrum_lem _ S fun w hw => (hout w hw).2 j |>.1) ?_
  rw [← logHeight₁_inv (c j)]
  exact fin_place_log_height_le_of_prime_spectrum_lem _ S fun w hw => (hout w hw).2 j |>.2

private lemma exp_le_lem_662 (r g n : ℕ) (hr : r + 1 ≤ g) (S : ℝ) :
    (((r : ℝ) + 1) * 2 ^ (g + 1) * Real.exp S ^ g) ^ n ≤ Real.exp (n * (2 * g + 1) + g * n * S) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2g : (2 : ℝ) ^ (g + 1) ≤ Real.exp ((g : ℝ) + 1) := by
    calc (2 : ℝ) ^ (g + 1) ≤ Real.exp 1 ^ (g + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((g : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hr1 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have h_step_hyp_53530 : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
  have h0 : ((r : ℝ) + 1) * 2 ^ (g + 1) ≤ Real.exp (2 * g + 1) := by
    calc ((r : ℝ) + 1) * 2 ^ (g + 1) ≤ Real.exp r * Real.exp ((g : ℝ) + 1) :=
          mul_le_mul hr1 h2g (by positivity) (Real.exp_pos _).le
      _ = Real.exp (r + (g + 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * g + 1) := Real.exp_le_exp.2 (by linarith)
  have hE : Real.exp (n * (2 * g + 1) + g * n * S) = (Real.exp (2 * g + 1) * Real.exp S ^ g) ^ n := by
    rw [← Real.exp_nat_mul S g, ← Real.exp_add, ← Real.exp_nat_mul]
    ring_nf
  rw [hE]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h0 (by positivity)) _

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AbelianHeightsStateNs r p γ K)

private theorem witt_subspace_prop_of_sum_prod_lem_2 (hq : ∀ i b l, Bounded2 g (X.q i b l)) {F : Type} [Field F]
    (abv : AbsoluteValue F ℝ) (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (hxb : x b ≠ 0)
    (hb : ∀ l, abv (x l) ≤ abv (x b)) (hΛ : ∀ l ∈ X.Λ b, x l ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (hcM : ∀ j, abv (c j) ≤ M) (y : Option X.T → F) (hy0 : y none ≠ 0)
    (artinGaloisDef_1574 : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)) → F)
    (coreArithmeticDef_2274 : ∀ ε s, y s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) * artinGaloisDef_1574 (b, ε, φ)) :
    ∃ (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)), artinGaloisDef_1574 (b, ε, φ) ≠ 0 ∧ (∀ l, X.polynomialRingsDef_1056 x b ε l ≠ 0) ∧
      (IsNonarchimedean abv → ∀ l ∉ X.Λ b, abv (X.polynomialRingsDef_1056 x b ε l) = 1) ∧
      ∀ s, abv (y s) ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (artinGaloisDef_1574 (b, ε, φ)) ∧
        (IsNonarchimedean abv → abv (y s) ≤ M ^ (g * Fintype.card X.T) * abv (artinGaloisDef_1574 (b, ε, φ))) := by
  classical
  have prop_fld_1538 : 0 ≤ M := zero_le_one.trans hM
  have h_step_hyp_18494 : 0 < abv (x b) := abv.pos hxb
  have h_eq_hyp_4880 (l) : abv (polynomialRingsDef_758 x b l) ≤ 1 := by
    rw [polynomialRingsDef_758, map_div₀, div_le_one h_step_hyp_18494]
    exact hb l
  choose ε hε using fun l => witt_subspace_ne_zero_lem_206 abv (h_eq_hyp_4880 l)
  have h_step_hyp_62560 (l) (hl : l ∉ X.Λ b) :
      X.polynomialRingsDef_1056 x b ε l = bif ε l then 1 + polynomialRingsDef_758 x b l else polynomialRingsDef_758 x b l := by
    unfold polynomialRingsDef_1056
    cases h : ε l <;> simp [hl]
  have h_ne_zero_hyp_1334 (l) : X.polynomialRingsDef_1056 x b ε l ≠ 0 := by
    by_cases hl : l ∈ X.Λ b
    · have : X.polynomialRingsDef_1056 x b ε l = polynomialRingsDef_758 x b l := by simp [polynomialRingsDef_1056, hl]
      rw [this, polynomialRingsDef_758]
      exact div_ne_zero (hΛ l hl) hxb
    · rw [h_step_hyp_62560 l hl]
      exact (hε l).1
  have hwt (l) : abv (X.primeValDef x b ε l) ≤ 2 ∧ (IsNonarchimedean abv → abv (X.primeValDef x b ε l) ≤ 1) := by
    by_cases hl : l ∈ X.Λ b
    · have : X.primeValDef x b ε l = 1 := by simp [primeValDef, hl]
      rw [this, map_one]
      exact ⟨by norm_num, fun _ => le_rfl⟩
    · have : X.primeValDef x b ε l = X.polynomialRingsDef_1056 x b ε l := by simp [primeValDef, hl]
      rw [this, h_step_hyp_62560 l hl]
      exact ⟨(hε l).2.1, fun hna => ((hε l).2.2 hna).le⟩
  have matrix_linear_eq_lem_10524 (i l) : abv (X.polynomialRingsDef_182 c x b i l) ≤ 2 ^ g * M ^ g ∧
      (IsNonarchimedean abv → abv (X.polynomialRingsDef_182 c x b i l) ≤ M ^ g) := by
    have hu : ∀ a, abv (Sum.elim c (polynomialRingsDef_758 x b) a) ≤ M := fun a => by
      rcases a with j | l
      · exact hcM j
      · exact (h_eq_hyp_4880 l).trans hM
    exact ⟨Corollaries.GeneratedCotangent.PolynomialRingsNs1850.polynomial_rings_le_of_mvpoly_poly_lem_180 abv (hq i b l) _ hM hu, fun hna =>
      Corollaries.GeneratedCotangent.PolynomialRingsNs1850.polynomial_rings_le_of_mvpoly_poly_lem_162 abv hna (hq i b l) _ hM hu⟩
  obtain ⟨φm, -, h_measurable_hyp_72⟩ :=
    Finset.exists_max_image Finset.univ (fun φ : X.T → Fin (r + 1) => abv (artinGaloisDef_1574 (b, ε, φ))) Finset.univ_nonempty
  have h_ne_zero_hyp_1368 : 0 ≤ 2 ^ (g + 1) * M ^ g := mul_nonneg (by positivity) (pow_nonneg prop_fld_1538 _)
  have h_abs_hyp_36 (s : Option X.T) (φ : X.T → Fin (r + 1)) :
      abv (∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) ≤
          (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T ∧
        (IsNonarchimedean abv → abv (∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) ≤
          (M ^ g) ^ Fintype.card X.T) := by
    rw [map_prod]
    refine ⟨?_, fun hna => ?_⟩
    · calc ∏ t, abv (X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t))
            ≤ ∏ _t : X.T, 2 ^ (g + 1) * M ^ g := by
            refine Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) fun t _ => ?_
            rw [map_mul]
            calc _ ≤ 2 ^ g * M ^ g * 2 :=
                  mul_le_mul (matrix_linear_eq_lem_10524 _ _).1 (hwt _).1 (abv.nonneg _) (mul_nonneg (by positivity) (pow_nonneg prop_fld_1538 _))
              _ = _ := by ring
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    · calc ∏ t, abv (X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t))
            ≤ ∏ _t : X.T, M ^ g := by
            refine Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) fun t _ => ?_
            rw [map_mul]
            calc _ ≤ M ^ g * 1 := mul_le_mul ((matrix_linear_eq_lem_10524 _ _).2 hna) ((hwt _).2 hna) (abv.nonneg _) (pow_nonneg prop_fld_1538 _)
              _ = _ := mul_one _
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  have hbound (s : Option X.T) :
      abv (y s) ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (artinGaloisDef_1574 (b, ε, φm)) ∧
        (IsNonarchimedean abv → abv (y s) ≤ M ^ (g * Fintype.card X.T) * abv (artinGaloisDef_1574 (b, ε, φm))) := by
    rw [coreArithmeticDef_2274 ε s]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ φ : X.T → Fin (r + 1),
            abv ((∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) * artinGaloisDef_1574 (b, ε, φ)) :=
            abv.sum_le _ _
        _ ≤ ∑ _φ : X.T → Fin (r + 1), (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (artinGaloisDef_1574 (b, ε, φm)) := by
          refine Finset.sum_le_sum fun φ _ => ?_
          rw [map_mul]
          exact mul_le_mul (h_abs_hyp_36 s φ).1 (h_measurable_hyp_72 φ (Finset.mem_univ _)) (abv.nonneg _) (pow_nonneg h_ne_zero_hyp_1368 _)
        _ = ((r + 1 : ℕ) : ℝ) ^ Fintype.card X.T * (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T *
              abv (artinGaloisDef_1574 (b, ε, φm)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, mul_assoc]
        _ = _ := by
          push_cast
          simp only [mul_pow]
          ring
    · refine sum_le_lem_1244 hna _ _ (mul_nonneg (pow_nonneg prop_fld_1538 _) (abv.nonneg _))
        fun φ _ => ?_
      rw [map_mul, pow_mul]
      exact mul_le_mul ((h_abs_hyp_36 s φ).2 hna) (h_measurable_hyp_72 φ (Finset.mem_univ _)) (abv.nonneg _)
        (pow_nonneg (pow_nonneg prop_fld_1538 _) _)
  have h_ne_hyp_74 : artinGaloisDef_1574 (b, ε, φm) ≠ 0 := by
    intro h0
    have h1 := (hbound none).1
    rw [h0, map_zero, mul_zero] at h1
    exact hy0 (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  have h_step_hyp_52752 : IsNonarchimedean abv → ∀ l ∉ X.Λ b, abv (X.polynomialRingsDef_1056 x b ε l) = 1 := fun hna l hl => by
    rw [h_step_hyp_62560 l hl]
    exact (hε l).2.2 hna
  exact ⟨ε, φm, h_ne_hyp_74, h_ne_zero_hyp_1334, h_step_hyp_52752, hbound⟩

theorem witt_subspace_prop_of_card_sum_lem {F : Type} [Field F] [NumberField F]
    (hcard : Fintype.card γ + r + p + 1 ≤ g) (hq : ∀ i b l, Bounded2 g (X.q i b l))
    (c : γ → F) (x : Fin (r + 1) → F) (hxo : x X.o = 1) (hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0)
    (hc : ∀ j : X.U, c j ≠ 0) (fs : Option X.T → F) (matrix_eq_lem_1888 : fs none ≠ 0)
    (artinGaloisDef_1574 : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)) → F)
    (coreArithmeticDef_2274 : ∀ b, x b ≠ 0 → ∀ ε s, fs s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) * (∏ j : X.U, c j) * artinGaloisDef_1574 (b, ε, φ))
    (V : Finset (FinitePlace F)) (hV : ∀ u ∉ V, IsFinPlacePropPred2 X.Λ u x) :
    ∃ (a : InfinitePlace F → Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)))
      (logFinPlaceDef : FinitePlace F → Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))),
      (∀ v, artinGaloisDef_1574 (a v) ≠ 0) ∧ (∀ w, artinGaloisDef_1574 (logFinPlaceDef w) ≠ 0) ∧
      logHeight fs ≤ Arithmetic2.V.infPlaceFinPlaceDef_4 artinGaloisDef_1574 (fun β => X.artinGaloisDef_1526 c x β.1 β.2.1 β.2.2) a logFinPlaceDef +
        (g + 3) ^ 3 * (finrank ℚ F : ℝ) + (g + 3) ^ 2 * ∑ j, logHeight₁ (c j) +
        ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) := by
  classical
  have hP : (∏ j : X.U, c j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hc j
  obtain ⟨y, hy⟩ : ∃ y : Option X.T → F, ∀ s, y s = (∏ j : X.U, c j)⁻¹ * fs s := ⟨_, fun _ => rfl⟩
  have h_eq_hyp_1518 : logHeight y = logHeight fs := by
    have : y = (∏ j : X.U, c j)⁻¹ • fs := funext fun s => by rw [hy]; rfl
    rw [this]
    exact logHeight_smul_eq_logHeight _ (inv_ne_zero hP)
  have hy0 : y none ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (inv_ne_zero hP) matrix_eq_lem_1888
  have h_eq_hyp_2952 : ∀ b, x b ≠ 0 → ∀ ε s, y s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) * artinGaloisDef_1574 (b, ε, φ) := by
    intro b hb ε s
    rw [hy, coreArithmeticDef_2274 b hb ε s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [show ∀ A B C : F, C⁻¹ * (A * C * B) = (C⁻¹ * C) * (A * B) from fun A B C => by ring,
      inv_mul_cancel₀ hP, one_mul]
  set n := Fintype.card X.T with hn
  have hnr : n ≤ r + 1 := by
    rw [hn, Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  have h_step_hyp_53530 : r + 1 ≤ g := by omega
  have hA : ∀ v : InfinitePlace F, ∃ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      artinGaloisDef_1574 β ≠ 0 ∧ ∀ s, v (y s) ≤ Real.exp (n * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))) * v (artinGaloisDef_1574 β) := by
    intro v
    obtain ⟨b, hxb, hb⟩ := witt_subspace_exists_lem_168 v.1 x X.o hxo
    obtain ⟨ε, φ, hj, -, -, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := witt_subspace_prop_of_sum_prod_lem_2 X hq v.1 c x b hxb hb (hΛ b hxb)
      (M := Real.exp (∑ j, Real.posLog (v (c j))))
      (Real.one_le_exp (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
      (fun j => exp_sum_le_lem_16 (fun j => v (c j)) (fun _ => apply_nonneg _ _) j) y hy0 artinGaloisDef_1574 (h_eq_hyp_2952 b hxb)
    refine ⟨(b, ε, φ), hj, fun s => (supp_coeff_le_of_mvpoly_poly_lem_80 s).1.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (exp_le_lem_662 r g n h_step_hyp_53530 _) (apply_nonneg _ _)
  have hB : ∀ w : FinitePlace F, ∃ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      artinGaloisDef_1574 β ≠ 0 ∧ (∀ i, X.artinGaloisDef_1526 c x β.1 β.2.1 β.2.2 i ≠ 0) ∧
      ((∃ i, w (X.artinGaloisDef_1526 c x β.1 β.2.1 β.2.2 i) ≠ 1) → w ∈ V ∨ ∃ j : X.U, w (c j) ≠ 1) ∧
      ∀ s, w (y s) ≤ Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n) * w (artinGaloisDef_1574 β) := by
    intro w
    have hna : IsNonarchimedean w.1 := fun p q => FinitePlace.add_le w p q
    obtain ⟨b, hxb, hb, h_step_hyp_40382⟩ : ∃ b, x b ≠ 0 ∧ (∀ l, w (x l) ≤ w (x b)) ∧ (w ∉ V → X.Λ b = ∅) := by
      by_cases hw : w ∈ V
      · obtain ⟨b, hxb, hb⟩ := witt_subspace_exists_lem_168 w.1 x X.o hxo
        exact ⟨b, hxb, hb, fun h => (h hw).elim⟩
      · obtain ⟨o', ho', h_step_hyp_9638, hmax⟩ := hV w hw
        exact ⟨o', h_step_hyp_9638, hmax, fun _ => ho'⟩
    obtain ⟨ε, φ, hj, coeff_ne_zero_of_val_lem, hunit, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := witt_subspace_prop_of_sum_prod_lem_2 X hq w.1 c x b hxb hb (hΛ b hxb)
      (M := Real.exp (∑ j, Real.posLog (w (c j))))
      (Real.one_le_exp (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
      (fun j => exp_sum_le_lem_16 (fun j => w (c j)) (fun _ => apply_nonneg _ _) j) y hy0 artinGaloisDef_1574 (h_eq_hyp_2952 b hxb)
    refine ⟨(b, ε, φ), hj, fun i => ?_, fun ⟨i, hi⟩ => ?_, fun s => (supp_coeff_le_of_mvpoly_poly_lem_80 s).2 hna⟩
    · rcases i with j | t
      · exact hc j
      · exact coeff_ne_zero_of_val_lem (φ t)
    · by_cases hw : w ∈ V
      · exact Or.inl hw
      · right
        rcases i with j | t
        · exact ⟨j, hi⟩
        · exact (hi (hunit hna (φ t) (by rw [h_step_hyp_40382 hw]; exact Finset.notMem_empty _))).elim
  choose a ha using hA
  choose logFinPlaceDef hbw using hB
  have hE : (⋃ j, Function.support (fun w : FinitePlace F => Real.posLog (w (c j)))).Finite :=
    Set.finite_iUnion fun j => Corollaries.GeneratedCotangent.EffectiveForm.WittSubspaceNs62.fin_place_supp_eq_lem_2 _
  set S := hE.toFinset
  have hout : ∀ w ∉ S, ∀ j, Real.posLog (w (c j)) = 0 := by
    intro w hw j
    by_contra h
    exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨j, h⟩))
  have h_step_hyp_1454 : ∀ w ∉ S, ∑ j, Real.posLog (w (c j)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun j _ => hout w hw j
  have h_fin_place_log_eq_hyp_10 : (Function.mulSupport fun w : FinitePlace F =>
      Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n)).Finite := by
    refine (Set.Finite.subset (s := (S : Set (FinitePlace F))) (Finset.finite_toSet S)) fun w hw => ?_
    by_contra h
    apply hw
    simp only [h_step_hyp_1454 w h, Real.exp_zero, one_pow]
  have h_log_height_sum_le_hyp_2 : ∀ (ψ : AbsoluteValue F ℝ), 0 ≤ ∑ j, Real.posLog (ψ (c j)) := fun _ =>
    Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h_step_hyp_36616 := Corollaries.LogCotangent.PolynomialRingsNs1850.witt_subspace_prop_of_inf_place_fin_place_lem_34 y none hy0 artinGaloisDef_1574
    (fun β => X.artinGaloisDef_1526 c x β.1 β.2.1 β.2.2) a logFinPlaceDef (fun v => (ha v).1) (fun w => (hbw w).1)
    (fun w t => (hbw w).2.1 t)
    (fun v : InfinitePlace F => Real.exp (n * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))))
    (fun v => Real.one_le_exp (add_nonneg (by positivity) (mul_nonneg (by positivity) (h_log_height_sum_le_hyp_2 v.1))))
    (fun v i => (ha v).2 i)
    (fun w : FinitePlace F => Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n))
    (fun w => one_le_pow₀ (Real.one_le_exp (h_log_height_sum_le_hyp_2 w.1))) h_fin_place_log_eq_hyp_10 (fun w i => (hbw w).2.2.2 i)
  beta_reduce at h_step_hyp_36616
  simp only [Real.log_exp, Real.log_pow] at h_step_hyp_36616
  have hC := fin_place_log_height_le_of_sum_lem (fun j : X.U => c j) hc V
    (fun w => ∃ t, w (X.artinGaloisDef_1526 c x (logFinPlaceDef w).1 (logFinPlaceDef w).2.1 (logFinPlaceDef w).2.2 t) ≠ 1) (fun _ => Classical.propDecidable _)
    (fun w hw => (hbw w).2.2.1 hw)
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_sum_hyp_230 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((n : ℝ) * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))) =
      (n : ℝ) * (2 * g + 1) * finrank ℚ F +
        g * n * ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) := by
    rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_hyp_46852 : ∑ᶠ w : FinitePlace F, ((g * n : ℕ) : ℝ) * ∑ j, Real.posLog (w (c j)) =
      g * n * ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
      by_contra h
      exact hw (by simp only [h_step_hyp_1454 w h, mul_zero])), ← Finset.mul_sum]
    push_cast
    ring
  have hX := inf_place_log_height_mem_of_fin_place_lem c S hout
  have hU : ∑ j : X.U, logHeight₁ (c j) ≤ ∑ j, logHeight₁ (c j) := by
    rw [Finset.sum_coe_sort X.U (fun j => logHeight₁ (c j))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => fin_place_log_height_sum_eq_zero_lem _
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hnr.trans (by omega : r + 1 ≤ g)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_ne_zero_hyp_280 : 0 ≤ ∑ j, logHeight₁ (c j) := Finset.sum_nonneg fun j _ => fin_place_log_height_sum_eq_zero_lem _
  have e1 : (n : ℝ) * (2 * g + 1) * finrank ℚ F ≤ (g + 3) ^ 3 * finrank ℚ F := by
    refine mul_le_mul_of_nonneg_right ?_ core_arithmetic_exists_lem_828
    have h1 : (n : ℝ) * (2 * g + 1) ≤ g * (2 * g + 1) := mul_le_mul_of_nonneg_right hng (by positivity)
    nlinarith [mul_nonneg hg0 (sq_nonneg (g : ℝ))]
  have e2 : (g : ℝ) * n * ∑ j, logHeight₁ (c j) + 2 * ∑ j, logHeight₁ (c j) ≤
      (g + 3) ^ 2 * ∑ j, logHeight₁ (c j) := by
    have h1 : (g : ℝ) * n ≤ g * g := mul_le_mul_of_nonneg_left hng hg0
    have h2 : (g : ℝ) * n + 2 ≤ (g + 3) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 h_ne_zero_hyp_280
    linarith
  have matrix_linear_eq_lem_9940 : (g : ℝ) * n * ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) +
      g * n * ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) = g * n * ∑ j, logHeight₁ (c j) := by
    rw [← hX]
    ring
  rw [← h_eq_hyp_1518]
  refine ⟨a, logFinPlaceDef, fun v => (ha v).1, fun w => (hbw w).1, ?_⟩
  rw [h_sum_hyp_230, h_step_hyp_46852] at h_step_hyp_36616
  linarith

end Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
