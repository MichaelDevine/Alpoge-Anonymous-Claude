import Proofs.Finset.LogFinsetOptionEq2
import Proofs.NumberField.NumberFieldPlaceFinrankEq42
import Proofs.NumberField.NumberFieldPlaceFinrank54

noncomputable section

namespace aux_sym_4781.aux_sym_5681

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module _root_.aux_sym_4157 Height

theorem log_le_of_number_field_lem_16 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := aux_sym_4781.AuxNs2209.log_le_lem_500 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [aux_sym_4157.ht, Height.logHeight₁_inv] <;>
    rw [div_le_iff₀ hd] <;> linarith

variable {Φ F : Type} [Field F]

private theorem aux_le_lem_4118 (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (aux_sym_6589 : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h1 : w (v f) * w (v (inv f)) = 1 := by rw [← map_mul, aux_sym_6589, map_one]
  have h2 := hf (inv f)
  by_contra h
  push Not at h
  nlinarith [w.nonneg (v f), w.nonneg (v (inv f))]

private theorem aux_eq_lem_2652 (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (aux_sym_6589 : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) (h1 : w (v f) ≤ 1)
    (g : Φ) : w (v g) = 1 := by
  have h2 : w (v g) * w (v (inv g)) = 1 := by rw [← map_mul, aux_sym_6589, map_one]
  have h3 := (hf (inv g)).trans h1
  apply le_antisymm ((hf g).trans h1)
  nlinarith [mul_le_mul_of_nonneg_left h3 (w.nonneg (v g))]

private theorem aux_sym_10893 [NumberField F] (w : FinitePlace F) (m : ℕ) :
    w (m : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w) fun x y => w.add_le x y

private theorem aux_sym_6536 [NumberField F] (w : FinitePlace F) {x : F}
    (hx : x ≠ 0) :
    Real.posLog (w x) = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) := by
  obtain ⟨h2, aux_sym_1515⟩ := aux_sym_4781.AuxNs2209.ideal_ne_zero_of_number_field_place_lem F w
  obtain ⟨e, he⟩ := aux_sym_1515 x hx
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by exact_mod_cast h2
  have h_step_33088 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Real.log_nonneg (by linarith)
  rcases le_or_gt (-e) 0 with h | h
  · left
    have hle : w x ≤ 1 := by rw [he]; exact zpow_le_one_of_nonpos₀ (by linarith) h
    exact max_eq_left (Real.log_nonpos (apply_nonneg w x) hle)
  · right
    have h_step_48525 : (1 : ℝ) ≤ ((-e : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -e)
    have aux_sym_5417 : Real.log (w x) =
        ((-e : ℤ) : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      rw [he, Real.log_zpow]
    have hnn : 0 ≤ Real.log (w x) := by rw [aux_sym_5417]; exact mul_nonneg (by linarith) h_step_33088
    rw [show Real.posLog (w x) = Real.log (w x) from max_eq_right hnn, aux_sym_5417]
    nlinarith

theorem aux_lem_30272 : AuxNs6374 := by
  intro γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b aux_sym_6589
  classical
  have : Nonempty Φ := ⟨𝓜.aux_sym_4184 𝓜.root⟩
  have aux_sym_10642 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using aux_sym_6589 g
  choose fa aux_sym_8343 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have h_step_4713 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    aux_le_lem_4118 w.1 𝓜.inv v aux_sym_6589 (aux_sym_8343 w)
  have h_step_50874 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    aux_le_lem_4118 w.1 𝓜.inv v aux_sym_6589 (hfb w)
  obtain ⟨hsupp, hsum⟩ := aux_sym_4781.AuxNs2209.place_sum_le_of_number_field_lem_2 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have h_step_54710 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have h_step_56121 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact Real.posLog_eq_log ((h_step_50874 w).trans (le_abs_self _))
  have aux_sym_1930 : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  have h_step_48234 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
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
    subst hn; exact aux_sym_6536 w (aux_sym_10642 _)
  obtain ⟨m, S, hm0, h_step_27957, hS, hnS, h_step_53826⟩ := aux_sym_4781.AuxNs2209.place_finrank_ne_zero_of_number_field_lem F n A hA h_step_54710 h_step_54501
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA
  have h_step_37854 : (0 : ℝ) < A := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊H / (A * Real.log 2)⌋₊ + 1 := ⟨_, rfl⟩
  have aux_sym_6142 : k ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
  have h_step_48542 : (k : ℝ) = (⌊H / (A * Real.log 2)⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hkle : k * Real.log 2 ≤ H / A + 1 := by
    have h1 := Nat.floor_le (div_nonneg h_step_8519 (by positivity : (0 : ℝ) ≤ A * Real.log 2))
    have h3 : H / (A * Real.log 2) * Real.log 2 = H / A := by field_simp
    have h_step_53448 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
    have h4 := mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ H / (A * Real.log 2) + 1 by linarith) h_step_11388.le
    linarith
  have h_step_54061 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let u : Bool → Fˣ := fun j =>
    cond j ((Units.mk0 (2 : F) two_ne_zero)⁻¹ ^ k) (Units.mk0 (m : F) h_step_54061)
  have h_step_3958 : ((u true : Fˣ) : F) = ((2 ^ k : ℕ) : F)⁻¹ := by simp [u]
  have h_step_43670 : ∀ j, ht (u j : F) ≤ 2 * H + 1 := by
    intro j
    cases j
    · have := (log_le_of_number_field_lem_16 F m hm0).1
      change ht (m : F) ≤ 2 * H + 1
      linarith
    · rw [h_step_3958]
      have h1 := (log_le_of_number_field_lem_16 F (2 ^ k) (pow_ne_zero _ two_ne_zero)).2
      have h2 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
        push_cast; exact Real.log_pow 2 k
      have h3 : H / A ≤ H := div_le_self h_step_8519 hA1
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : AuxNs2085 Φ B s, κ.AuxNs331 l c W A ∧
      (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.aux_sym_4184 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (k * Real.log 2) := by
    intro w
    have hw : w ((u true : Fˣ) : F) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [h_step_3958, map_inv₀, w.map_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h_step_10441 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two aux_sym_6142
    have hlt : w ((u true : Fˣ) : F) < 1 := by rw [hw]; exact inv_lt_one_of_one_lt₀ h_step_10441
    have h_step_12595 : -Real.log (w ((u true : Fˣ) : F)) = k * Real.log 2 := by
      rw [hw, Real.log_inv, neg_neg, Real.log_pow]
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) :=
      Real.posLog_eq_log ((h_step_4713 w).trans (le_abs_self _))
    have hle : Real.posLog (w (v (fa w))) ≤ H := by
      have h1 : (w.mult : ℝ) * Real.posLog (w (v (fa w))) ≤
          ∑ w' : InfinitePlace F, (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))) :=
        Finset.single_le_sum
          (f := fun w' : InfinitePlace F => (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
      have h2 : Real.posLog (w (v (fa w))) ≤ (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
        le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      linarith
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w ((u true : Fˣ) : F))
      rw [h_step_12595, ← hp]
      have h_step_6777 : H < A * (k * Real.log 2) := by
        have h1 := Nat.lt_floor_add_one (H / (A * Real.log 2))
        rw [← h_step_48542, div_lt_iff₀ (by positivity)] at h1
        linarith
      linarith
    obtain ⟨κ, hadm, h_step_5677, hg⟩ := (AuxNs2085.log_le_lem_112 γ Φ B s 𝓜 l D c W A F w.1
      v u (a w) (fa w) true aux_sym_6589 (aux_sym_8343 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_step_5677, ?_⟩
    have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.aux_sym_4184 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w ((u true : Fˣ) : F)) := hg
    rw [h_step_12595, ← hp] at hg'
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    linarith
  obtain ⟨aux_sym_569, htS⟩ : ∃ aux_sym_569 : FinitePlace F → ℝ,
      ∀ w, aux_sym_569 w = if w ∈ S then -Real.log (w (m : F)) else 0 := ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : AuxNs2085 Φ B s, κ.AuxNs331 l c W A ∧
      (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.aux_sym_4184 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * aux_sym_569 w ≤
          -Real.log (w (κ.aux_sym_5421 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, aux_sym_1515⟩ := aux_sym_4781.AuxNs2209.ideal_ne_zero_of_number_field_place_lem F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := aux_sym_10893 w m
    have h_step_46281 : Real.log (w ((v (𝓜.aux_sym_4184 (b w)))⁻¹)) = -Real.log (w (v (𝓜.aux_sym_4184 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (aux_sym_1930 w)
    have hloc := AuxNs2085.log_le_lem_112 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w)
      false aux_sym_6589 (hfb w) hm1
    by_cases h_step_53232 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w h_step_53232
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← h_step_56121 w]; exact hnA
      obtain ⟨κ, hadm, h_step_5677, hg⟩ := hloc.1 hlt hA'
      refine ⟨κ, hadm, h_step_5677, fun r hr0 _ => ?_, fun h _ => absurd h_step_53232 h⟩
      have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.aux_sym_4184 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← h_step_56121 w] at hg'
      rw [htS w, ite_eq_left h_step_53232, h_step_46281]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_step_5677, hg⟩ := hloc.2.1 hunit
        have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) = l * Real.log (w (v (𝓜.aux_sym_4184 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_step_5677, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← h_step_56121 w] at hg'
          rw [htS w, ite_eq_right h_step_53232, h_step_46281]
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
        have h_step_12595 : -Real.log (w (m : F)) =
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← h_step_56121 w, h_step_12595]; exact hnA
        have aux_sym_5406 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e :=
          fun i => by
            obtain ⟨e, he⟩ := aux_sym_1515 _ (aux_sym_10642 (𝓜.fr (b w) i))
            exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_step_5677, hg⟩ := hloc.2.2 hlt hA' aux_sym_5406
        refine ⟨κ, hadm, h_step_5677, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.aux_sym_4184 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← h_step_56121 w, h_step_12595] at hg'
        rw [htS w, ite_eq_right h_step_53232, h_step_46281, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_step_43670, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = h_step_54710.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold aux_sym_5167.V.aux_sym_5267 numberFieldPlaceLogDef_2
  beta_reduce
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; first
    | exact (hb' w).2.2.2 h1 h0
    | have hu := h_step_6734 w h0
      rw [ite_eq_right (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one,
        sub_zero])
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI : ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).aux_sym_5421 𝓜 l D v u)) ≤
      -(l * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((v (𝓜.aux_sym_4184 (a x)))⁻¹))) +
        (D + c + s) * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
        W * (finrank ℚ F * (k * Real.log 2)) := by
    rw [hd, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv]
    linarith
  have hF : ∑ w ∈ T, Real.log (w ((b' w).aux_sym_5421 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.aux_sym_4184 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, aux_sym_569 w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => ite_eq_left h
    linarith
  have h_step_29166 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, aux_sym_569 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, ite_eq_right hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, ite_eq_left hw]
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_step_30850 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_step_14970 : (0 : ℝ) ≤ D + c + s := by positivity
  have h2n : 2 * (∑ᶠ w, n w) / A ≤ 2 * H / A := div_le_div_of_nonneg_right (by linarith) h_step_37854.le
  have h_step_23329 : ∑ w ∈ T, aux_sym_569 w ≤ finrank ℚ F * (2 * H / A + Real.log |(discr F : ℝ)|) := by
    rw [htT]
    exact h_step_53826.trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653)
  have aux_sym_6200 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle aux_sym_6653) h_step_30850
  have aux_sym_4620 := mul_le_mul_of_nonneg_left h_step_23329 h_step_30850
  have h_step_42762 : (D + c + s) * (∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
      ∑ w ∈ T, n w) ≤ (D + c + s) * H := mul_le_mul_of_nonneg_left (by linarith) h_step_14970
  have aux_sym_7858 : 3 * H / A = H / A + 2 * H / A := by ring
  rw [aux_sym_7858]
  linarith

end aux_sym_4781.aux_sym_5681

end
