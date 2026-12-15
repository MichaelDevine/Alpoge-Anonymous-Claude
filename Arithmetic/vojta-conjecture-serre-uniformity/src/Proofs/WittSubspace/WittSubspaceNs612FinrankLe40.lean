import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdeal
import Proofs.WittSubspace.CoreArithmeticNs174LogLe56
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Module Height Arithmetic2.V WittSubspaceNs70
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.CoreArithmeticNs174 (WittSubspaceNs76 log_le_lem_56 witt_subspace_le_lem_512 witt_subspace_eq_lem_508
  ideal_norm_ideal_eq_zero_of_fin_place_lem_2)

private theorem finrank_le_lem_40 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold finrankLogDef_14
  positivity

private theorem witt_subspace_le_of_fin_place_lem_44 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem witt_subspace_eq_lem_1298 : IsWittSubspaceEqPred786 := by
  intro h_step_hyp_62958 h_step_hyp_33766 h_step_hyp_26900 h_step_hyp_20638 h_step_hyp_21286 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b core_arithmetic_eq_lem_15176
  classical
  have : Nonempty Φ := ⟨𝓜.absDef_232 𝓜.root⟩
  have abs_sum_le_lem_246 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using core_arithmetic_eq_lem_15176 g
  choose fa matrix_eq_lem_2288 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have h_step_hyp_5362 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    witt_subspace_le_lem_512 w.1 𝓜.inv v core_arithmetic_eq_lem_15176 (matrix_eq_lem_2288 w)
  have h_step_hyp_57480 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    witt_subspace_le_lem_512 w.1 𝓜.inv v core_arithmetic_eq_lem_15176 (hfb w)
  obtain ⟨hsupp, hsum⟩ := h_step_hyp_62958 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have h_log_supp_subset_hyp : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have h_step_hyp_63368 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact log_le_lem_56 (h_step_hyp_57480 w)
  have core_arithmetic_le_lem_1142 : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set AbsStruct68 := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with h_step_hyp_58324
  have h_step_hyp_54466 : 0 ≤ AbsStruct68 := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_step_hyp_31564 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg core_arithmetic_le_lem_1142
  set H := ∑ f, logHeight₁ (v f) with hH
  have h_abs_le_hyp_90 : ∑ᶠ w, n w ≤ H := by linarith
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have h_step_hyp_7660 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← h_step_hyp_63368 w, h0] at this
      exact lt_irrefl _ this
    exact witt_subspace_eq_lem_508 w.1 𝓜.inv v core_arithmetic_eq_lem_15176 (hfb w) h1 g
  have h_step_hyp_61590 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact ideal_norm_ideal_eq_zero_of_fin_place_lem_2 h_step_hyp_33766 w (abs_sum_le_lem_246 _)
  obtain ⟨m, S, hm0, h_step_hyp_5838, hS, hnS, h_log_sum_mem_hyp_26⟩ := h_step_hyp_20638 F n A hA h_log_supp_subset_hyp h_step_hyp_61590
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_ne_zero_hyp_1368 : (0 : ℝ) < A := by linarith
  have polynomial_rings_eq_lem_1442 : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg h_ne_zero_hyp_1368.le
  obtain ⟨t, h_step_hyp_11214, primeSpectrumIdealPrimeDef⟩ := h_step_hyp_21286 F (fun w => Real.posLog (w (v (fa w))) / A) polynomial_rings_eq_lem_1442
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (primeSpectrumIdealPrimeDef w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [polynomial_rings_eq_lem_1442 w]
  have h_ne_zero_hyp_2012 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t matrix_linear_exists_lem_1318) (Units.mk0 (m : F) h_ne_zero_hyp_2012)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_sum_hyp_336 : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := finrank_le_lem_40 F
  have h_step_hyp_52890 : 0 ≤ H / finrank ℚ F := by positivity
  have h_eq_hyp_7622 : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * finrankLogDef_14 F := by
    rw [h_sum_hyp_336]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := Arithmetic2.V.WittSubspaceNs60.witt_subspace_le_lem_990 m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_abs_le_hyp_90 (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = AbsStruct68 / A := by
        rw [h_step_hyp_58324, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : AbsStruct68 / A ≤ H := (div_le_self h_step_hyp_54466 hA1).trans (by linarith)
      have h3 : AbsStruct68 / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at h_step_hyp_11214
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : WittSubspaceNs76 Φ B s, κ.MatrixLinearNs106 l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.absDef_232 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := primeSpectrumIdealPrimeDef w
    have h_lt_hyp_462 : 0 < w t := w.1.pos matrix_linear_exists_lem_1318
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff h_lt_hyp_462).1 (by linarith [polynomial_rings_eq_lem_1442 w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := log_le_lem_56 (h_step_hyp_5362 w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ h_ne_zero_hyp_1368.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1368.le
    obtain ⟨κ, hadm, h_step_hyp_6498, hg⟩ :=
      (h_step_hyp_26900 γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true core_arithmetic_eq_lem_15176 (matrix_eq_lem_2288 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_step_hyp_6498, ?_⟩
    have hg' : Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.absDef_232 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨coeffSumDef_6, htS⟩ : ∃ coeffSumDef_6 : FinitePlace F → ℝ, ∀ w, coeffSumDef_6 w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : WittSubspaceNs76 Φ B s, κ.MatrixLinearNs106 l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.absDef_232 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * coeffSumDef_6 w ≤
          -Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, zmodDef_48⟩ := h_step_hyp_33766 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := witt_subspace_le_of_fin_place_lem_44 w m
    have h_log_hyp_456 : Real.log (w ((v (𝓜.absDef_232 (b w)))⁻¹)) = -Real.log (w (v (𝓜.absDef_232 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (core_arithmetic_le_lem_1142 w)
    by_cases h_step_hyp_60128 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w h_step_hyp_60128
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← h_step_hyp_63368 w]; exact hnA
      obtain ⟨κ, hadm, h_step_hyp_6498, hg⟩ :=
        (h_step_hyp_26900 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false core_arithmetic_eq_lem_15176 (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, h_step_hyp_6498, fun r hr0 _ => ?_, fun h _ => absurd h_step_hyp_60128 h⟩
      have hg' : Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.absDef_232 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← h_step_hyp_63368 w] at hg'
      rw [htS w, if_pos h_step_hyp_60128, h_log_hyp_456]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_step_hyp_6498, hg⟩ :=
          (h_step_hyp_26900 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false core_arithmetic_eq_lem_15176 (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) = l * Real.log (w (v (𝓜.absDef_232 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_step_hyp_6498, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← h_step_hyp_63368 w] at hg'
          rw [htS w, if_neg h_step_hyp_60128, h_log_hyp_456]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := h_step_hyp_7660 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (h_step_hyp_7660 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w h_step_hyp_60128).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have h_log_hyp_118 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← h_step_hyp_63368 w, h_log_hyp_118]; exact hnA
        have deriv_coeff_nat_deg_le_lem_6 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := zmodDef_48 _ (abs_sum_le_lem_246 (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_step_hyp_6498, hg⟩ :=
          (h_step_hyp_26900 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false core_arithmetic_eq_lem_15176 (hfb w) hm1).2.2 hlt hA' deriv_coeff_nat_deg_le_lem_6
        refine ⟨κ, hadm, h_step_hyp_6498, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.wittSubspaceDef_534 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.absDef_232 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← h_step_hyp_63368 w, h_log_hyp_118] at hg'
        rw [htS w, if_neg h_step_hyp_60128, h_log_hyp_456, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_eq_hyp_7622, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = h_log_supp_subset_hyp.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold infPlaceFinPlaceDef_4 infPlaceFinPlaceDef_2
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := h_step_hyp_7660 w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have matrix_linear_exists_lem_288 : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).wittSubspaceDef_534 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.absDef_232 (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => matrix_linear_exists_lem_288 x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← h_step_hyp_58324] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).wittSubspaceDef_534 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.absDef_232 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, coeffSumDef_6 w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have h_le_hyp_8126 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, coeffSumDef_6 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_le_hyp_4096 : (0 : ℝ) ≤ D + c + s := by positivity
  have h_step_hyp_47216 : AbsStruct68 / A + ∑ w ∈ T, coeffSumDef_6 w ≤ 3 * H / A := by
    rw [htT]
    have h1 : AbsStruct68 / A + 2 * (∑ᶠ w, n w) / A = (AbsStruct68 + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (AbsStruct68 + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) h_ne_zero_hyp_1368.le
    linarith
  have hW := mul_le_mul_of_nonneg_left h_step_hyp_47216 h_prod_ne_zero_hyp_6
  have h_eq_hyp_7458 : (D + c + s) * (AbsStruct68 + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_4096
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
