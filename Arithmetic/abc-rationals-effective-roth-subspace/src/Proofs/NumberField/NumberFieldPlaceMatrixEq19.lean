import Proofs.NumberField.NumberFieldPlaceMatrixLe55
import Proofs.NumberField.NumberFieldPlaceMatrix48

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_lem_16117 {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    auxDef_2074 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem log_le_of_matrix_det_lem_2 {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, sumDef_149 B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (h_step_44324 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : aux_decl_372 ξ ≤ Real.log (matrixISupDef_3 B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have h_step_6656 := le_of_matrix_lem_104 B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have h_step_26873 : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact h_step_26873
  have aux_sym_5181 : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 aux_sym_5181 ⟨ξ, hmem ξ h_step_44324⟩
  have h_step_32563 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using h_step_32563)
  have aux_sym_6653 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_10553 : ∀ w : InfinitePlace F, placeISupDef_2 w r ≤ matrixISupDef_3 B := fun w =>
    ciSup_le fun j => (le_of_place_lem_91 w _).trans (le_of_matrix_lem_28 B f i j)
  have h_step_44446 : ∀ w : InfinitePlace F, 0 ≤ placeISupDef_2 w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have h_step_18307 : ∀ v : FinitePlace F, placeISupDef v r ≤ 1 := fun v =>
    ciSup_le fun j => le_of_place_lem_19 v (B f i j)
  have h_step_47677 : ∀ v : FinitePlace F, 0 ≤ placeISupDef v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, placeISupDef_2 w r ^ w.mult ≤ matrixISupDef_3 B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, placeISupDef_2 w r ^ w.mult ≤ ∏ w : InfinitePlace F, matrixISupDef_3 B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_step_44446 w) _)
            (fun w _ => pow_le_pow_left₀ (h_step_44446 w) (h_step_10553 w) _)
      _ = matrixISupDef_3 B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : auxDef_2074 r ≤ matrixISupDef_3 B ^ Module.finrank ℚ F := by
    unfold auxDef_2074
    calc (∏ w : InfinitePlace F, placeISupDef_2 w r ^ w.mult) * ∏ᶠ v : FinitePlace F, placeISupDef v r
        ≤ matrixISupDef_3 B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (prod_le_lem_30 h_step_47677 h_step_18307)
            (finprod_nonneg fun v => h_step_47677 v) (pow_nonneg (by linarith) _)
      _ = matrixISupDef_3 B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < auxDef_2074 r := by
    rw [aux_eq_lem_16117 r hr0]
    exact Height.mulHeight_pos r
  rw [h_step_32563]
  unfold aux_decl_372
  rw [aux_eq_lem_16117 _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← aux_eq_lem_16117 r hr0, div_le_iff₀ aux_sym_6653]
  calc Real.log (auxDef_2074 r) ≤ Real.log (matrixISupDef_3 B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (matrixISupDef_3 B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem sum_mem_of_finset_lem_59 {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (aux_sym_6589 : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) aux_sym_6589
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) aux_sym_6589
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem sum_eq_lem_177 {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem aux_lem_17458 : auxDef_4965 := by
  classical
  intro aux_sym_10419 hR N q d t u hN K _ _ hd B hB T h_step_14247 aux_sym_5389 y hy c a J hc1 hw aux_sym_6589 hvol aux_sym_5952 h_step_14040 ξ hξ h_step_44324
  replace h_step_14040 := PLift.up h_step_14040
  have aux_sym_1538 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_step_912 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_12442 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_6656 := le_of_matrix_lem_104 B
  have hℓ : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg h_step_6656
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have aux_sym_8602 : 1 + Real.log (matrixISupDef_3 B) ≤ matrixLogDef_2 B := by unfold matrixLogDef_2; linarith
  have h_step_16030 : ((aux_sym_10419 N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * matrixLogDef_2
      B ≤ J := by
    have h := aux_sym_5952
    simp only [aux_decl_882] at h
    push_cast at h
    linarith
  have h_step_13005 : (0 : ℝ) ≤ aux_sym_10419 N q d t u := Nat.cast_nonneg _
  have h_step_7459 : 0 ≤ matrixLogDef_2 B := by linarith
  have h_step_8379 : ((u : ℝ) + 1) * matrixLogDef_2 B ≤ J := by
    nlinarith [mul_nonneg h_step_13005 h_step_7459, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_step_7459]
  have h_step_27776 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * matrixLogDef_2 B ≤ J := by
    nlinarith [mul_nonneg h_step_13005 h_step_7459, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_step_7459]
  have h_step_41526 : (aux_sym_10419 N q d t u : ℝ) * matrixLogDef_2 B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_step_7459,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_step_7459]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have h_step_15765 : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ matrixLogDef_2 B) zero_le_one (by linarith)]
  by_cases aux_sym_8921 : ∃ f i, ∀ b, sumDef_149 B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := aux_sym_8921
    have key := log_le_of_matrix_det_lem_2 hN B hB y hy f i hfi ξ hξ h_step_44324
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (matrixISupDef_3 B) ≤ matrixLogDef_2 B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at aux_sym_8921
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = auxDef_12756 N d (matrixISupDef_3 B) := ⟨_, rfl⟩
  have h_step_8187 : 1 ≤ Q := hQ ▸ aux_le_lem_9005 (by omega) d h_step_6656
  have h_step_17269 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (exp_log_le_lem_28 hN aux_sym_1538 h_step_6656).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left aux_sym_8602 (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (sumDef_149 B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact le_of_place_matrix_lem_12 B (h_step_14247 w) (hB (h_step_14247 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left h_step_15765.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le h_step_8187 (Real.one_le_exp h_step_15765.le)
  have h_step_29834 : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right h_step_17269 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have aux_sym_514 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := aux_sym_8921 (h_step_14247 w) i
    obtain ⟨aux_sym_3591, hxo⟩ := eq_of_matrix_lem_609 B (h_step_14247 w) i (y b)
    have h_step_40763 : aux_sym_3591 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have h_step_15598 : c w i * J ≤ 0 := by nlinarith
    have hwx : w (aux_sym_3591 : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have h_step_52240 : w (aux_sym_3591 : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 h_step_15598)
    have h1 := le_of_place_finrank_lem_2 aux_sym_3591 h_step_40763 hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (h_step_14247 w) i b)
      w h_step_52240
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx h_step_29834 (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have h_step_27621 : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_12442 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) h_step_15765,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) h_step_15765.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', h_step_31390, h_step_17524, h_step_25190⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [h_step_25190]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have h_step_2030 : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → placeIdealLogDef_5 T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v h_step_37996 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have aux_sym_10077 : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_eq_lem_177 _ hi
    have h_step_35510 : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (h_step_31390 _ _)
        · rw [Function.update_of_ne hj]
          exact h_step_31390 _ _
      · rw [Function.update_of_ne hx]
        exact h_step_31390 x j
    have h_step_31625 : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_mem_of_finset_lem_59 T (fun _ n => n) a' h_step_37996 r
      rw [← ha''] at h
      omega
    have h_step_36500 : placeIdealLogDef_5 T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        placeIdealLogDef_5 T a' := by
      have h := sum_mem_of_finset_lem_59 T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' h_step_37996 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold placeIdealLogDef_5
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := aux_sym_2099 a'' h_step_35510 hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have h_step_10089 : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have h_step_53002 : placeIdealLogDef_5 T' a' = placeIdealLogDef_5 T a' := by
    rw [hT']
    unfold placeIdealLogDef_5
    refine Finset.sum_filter_of_ne fun v _ aux_sym_6589 => ?_
    by_contra h
    push_neg at h
    apply aux_sym_6589
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have h_step_34140 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have h_step_33088 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨h_step_37996, h2⟩ := (h_step_10089 v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := aux_sym_8921 (aux_sym_5389 v) i
    obtain ⟨aux_sym_3591, hxo⟩ := eq_of_matrix_lem_609 B (aux_sym_5389 v) i (y b)
    have h_step_40763 : aux_sym_3591 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have h_step_7190 : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [h_step_34140 v]
    have hai : a v i ≠ 0 := by have := h_step_31390 v i; omega
    have hvx : v (aux_sym_3591 : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (aux_sym_6589 v h_step_37996 i b).trans (inv_anti₀ h_step_7190 (le_self_pow₀ (h_step_34140 v) hai))
    have h1 := le_of_place_finrank_lem_3 aux_sym_3591 h_step_40763 hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (aux_sym_5389 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul h_step_29834 hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 h_step_7190.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ h_step_7190.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp h_step_7190).2 h4
  have h_step_38792 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : placeIdealLogDef_2 T' a' ≤ 6 * (d : ℝ) * N * J := by
    have h_step_3136 : placeIdealLogDef_2 T' a' ≤ 2 * placeIdealLogDef_5 T' a' := by
      unfold placeIdealLogDef_2 placeIdealLogDef_5
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
      have h2 := ((h_step_10089 v).1 aux_sym_6589).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have aux_sym_4074 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases h_step_19466 : T'.Nonempty
    · obtain ⟨v, aux_sym_6589⟩ := h_step_19466
      obtain ⟨h_step_37996, h2⟩ := (h_step_10089 v).1 aux_sym_6589
      have hk := h_step_2030 v h_step_37996 h2
      have h_step_55136 := h_step_33088 v aux_sym_6589
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) h_step_15765.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have h_step_15598 := mul_le_mul_of_nonneg_right h_step_38792 h_step_15765.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left h_step_12442
              (mul_nonneg (Nat.cast_nonneg _) h_step_15765.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right h_step_912 h_step_15765.le
      have aux_sym_7858 : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) h_step_15765.le
      rw [h_step_53002] at h_step_3136
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h_step_19466
      rw [h_step_19466]
      simp only [placeIdealLogDef_2, Finset.sum_empty]
      exact mul_nonneg (by positivity) h_step_15765.le
  have hv' : ∀ v ∈ T', ∀ i b, v (sumDef_149 B (aux_sym_5389 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have h_step_37996 := ((h_step_10089 v).1 hvm).1
    exact (aux_sym_6589 v h_step_37996 i b).trans
      (inv_anti₀ (pow_pos (by linarith [h_step_34140 v]) _) (pow_le_pow_right₀ (h_step_34140 v) (h_step_31390 v i)))
  have h_step_28722 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [h_step_53002]; exact h_step_17524
  have hsub : Real.log (placeIdealFinsetDef T') ≤ Real.log (placeIdealFinsetDef T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (placeIdealFinsetDef S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (h_step_34140 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => ((h_step_10089 v).1 aux_sym_6589).1) fun v _ _ =>
        Real.log_nonneg (h_step_34140 v)
  exact hR N q d t u hN K hd B hB T' h_step_14247 aux_sym_5389 y hy c a' J hc1 aux_sym_514 aux_sym_8921
    (fun v aux_sym_6589 => ((h_step_10089 v).1 aux_sym_6589).2) h_step_33088 horder hw hv' h_step_28722 h_step_41526
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) h_step_14040.down) ξ hξ h_step_44324

end aux_sym_4781.AuxNs4098.AuxNs2724
