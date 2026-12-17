import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceFinrankEq11
import Proofs.NumberField.NumberFieldPlaceFinrankLe34

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open NumberField Module Height aux_sym_5167.V aux_sym_349
open aux_sym_4157 (ht)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.V.aux_sym_286 (aux_sym_371 log_eq_lem_5 aux_le_lem_4118 aux_eq_lem_2652
  aux_sym_6536)

private theorem le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold aux_sym_7889
  positivity

private theorem le_of_place_lem_48 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem aux_lem_12472 : auxDef_6749 := by
  intro h_step_55733 h_step_29745 h_step_23787 h_step_18257 h_step_18817 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b aux_sym_6589
  classical
  have : Nonempty Φ := ⟨𝓜.aux_sym_4184 𝓜.root⟩
  have aux_sym_10642 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using aux_sym_6589 g
  choose fa aux_sym_8343 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have h_step_4713 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    aux_le_lem_4118 w.1 𝓜.inv v aux_sym_6589 (aux_sym_8343 w)
  have h_step_50874 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    aux_le_lem_4118 w.1 𝓜.inv v aux_sym_6589 (hfb w)
  obtain ⟨hsupp, hsum⟩ := h_step_55733 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have h_step_54710 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have h_step_56121 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact log_eq_lem_5 (h_step_50874 w)
  have aux_sym_1930 : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set aux_sym_6592 := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with h_step_51623
  have h_step_48234 : 0 ≤ aux_sym_6592 := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_step_27840 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg aux_sym_1930
  set H := ∑ f, logHeight₁ (v f) with hH
  have h_step_15408 : ∑ᶠ w, n w ≤ H := by linarith
  have h_step_8519 : 0 ≤ H := by linarith
  have h_step_6734 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← h_step_56121 w, h0] at this
      exact lt_irrefl _ this
    exact aux_eq_lem_2652 w.1 𝓜.inv v aux_sym_6589 (hfb w) h1 g
  have h_step_54501 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact aux_sym_6536 h_step_29745 w (aux_sym_10642 _)
  obtain ⟨m, S, hm0, h_step_5121, hS, hnS, h_step_53826⟩ := h_step_18257 F n A hA h_step_54710 h_step_54501
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_step_37854 : (0 : ℝ) < A := by linarith
  have aux_sym_2439 : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg h_step_37854.le
  obtain ⟨t, h_step_9845, aux_sym_1270⟩ := h_step_18817 F (fun w => Real.posLog (w (v (fa w))) / A) aux_sym_2439
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (aux_sym_1270 w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [aux_sym_2439 w]
  have h_step_54061 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t aux_sym_9449) (Units.mk0 (m : F) h_step_54061)
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_52677 : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := le_of_number_field_lem_18 F
  have h_step_46829 : 0 ≤ H / finrank ℚ F := by positivity
  have h_step_43670 : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * aux_sym_7889 F := by
    rw [h_step_52677]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := aux_sym_5167.V.aux_sym_309.aux_le_lem_7866 m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_step_15408 (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = aux_sym_6592 / A := by
        rw [h_step_51623, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : aux_sym_6592 / A ≤ H := (div_le_self h_step_48234 hA1).trans (by linarith)
      have h3 : aux_sym_6592 / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at h_step_9845
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : aux_sym_371 Φ B s, κ.AuxNs331 l c W A ∧
      (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.aux_sym_4184 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := aux_sym_1270 w
    have h_step_12154 : 0 < w t := w.1.pos aux_sym_9449
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff h_step_12154).1 (by linarith [aux_sym_2439 w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := log_eq_lem_5 (h_step_4713 w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ h_step_37854.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) h_step_37854.le
    obtain ⟨κ, hadm, h_step_5677, hg⟩ :=
      (h_step_23787 γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true aux_sym_6589 (aux_sym_8343 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_step_5677, ?_⟩
    have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.aux_sym_4184 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨aux_sym_569, htS⟩ : ∃ aux_sym_569 : FinitePlace F → ℝ, ∀ w, aux_sym_569 w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : aux_sym_371 Φ B s, κ.AuxNs331 l c W A ∧
      (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.aux_sym_4184 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * aux_sym_569 w ≤
          -Real.log (w (κ.aux_sym_5421 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, aux_sym_1515⟩ := h_step_29745 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := le_of_place_lem_48 w m
    have h_step_46281 : Real.log (w ((v (𝓜.aux_sym_4184 (b w)))⁻¹)) = -Real.log (w (v (𝓜.aux_sym_4184 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (aux_sym_1930 w)
    by_cases h_step_53232 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w h_step_53232
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← h_step_56121 w]; exact hnA
      obtain ⟨κ, hadm, h_step_5677, hg⟩ :=
        (h_step_23787 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false aux_sym_6589 (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, h_step_5677, fun r hr0 _ => ?_, fun h _ => absurd h_step_53232 h⟩
      have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.aux_sym_4184 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← h_step_56121 w] at hg'
      rw [htS w, if_pos h_step_53232, h_step_46281]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_step_5677, hg⟩ :=
          (h_step_23787 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false aux_sym_6589 (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) = l * Real.log (w (v (𝓜.aux_sym_4184 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_step_5677, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← h_step_56121 w] at hg'
          rw [htS w, if_neg h_step_53232, h_step_46281]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := h_step_6734 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (h_step_6734 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w h_step_53232).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have h_step_12595 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← h_step_56121 w, h_step_12595]; exact hnA
        have aux_sym_5406 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := aux_sym_1515 _ (aux_sym_10642 (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_step_5677, hg⟩ :=
          (h_step_23787 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false aux_sym_6589 (hfb w) hm1).2.2 hlt hA' aux_sym_5406
        refine ⟨κ, hadm, h_step_5677, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.aux_sym_4184 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← h_step_56121 w, h_step_12595] at hg'
        rw [htS w, if_neg h_step_53232, h_step_46281, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_step_43670, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = h_step_54710.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold aux_sym_5267 numberFieldPlaceLogDef_2
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := h_step_6734 w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have aux_sym_2202 : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).aux_sym_5421 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.aux_sym_4184 (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => aux_sym_2202 x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← h_step_51623] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).aux_sym_5421 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.aux_sym_4184 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, aux_sym_569 w := by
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
  have h_step_29166 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, aux_sym_569 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have h_step_30850 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_step_14970 : (0 : ℝ) ≤ D + c + s := by positivity
  have h_step_41736 : aux_sym_6592 / A + ∑ w ∈ T, aux_sym_569 w ≤ 3 * H / A := by
    rw [htT]
    have h1 : aux_sym_6592 / A + 2 * (∑ᶠ w, n w) / A = (aux_sym_6592 + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (aux_sym_6592 + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) h_step_37854.le
    linarith
  have hW := mul_le_mul_of_nonneg_left h_step_41736 h_step_30850
  have h_step_42762 : (D + c + s) * (aux_sym_6592 + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_14970
  linarith

end aux_sym_5167.aux_sym_10058.aux_sym_5681
