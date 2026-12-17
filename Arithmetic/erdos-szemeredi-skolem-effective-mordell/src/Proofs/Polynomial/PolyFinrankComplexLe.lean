import Proofs.NumberField.NumberFieldPolyFinrank11
import Proofs.Computability.ComputableFinset2
import Proofs.NumberField.NumberFieldPlacePolyLe17

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

private theorem exp_le_lem_324 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem eq_of_poly_complex_lem_18 (h_step_23585 : polyComplexDef_13) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (h_step_45916 : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (h_step_28917 : ∀ j, β' j ≠ 0) (hsum : ∀ m, expPolySum_2 β Q m = expPolySum_2 β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have h_step_14885 : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h_step_40795 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have h_step_32172 : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have h_step_29846 : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact h_step_45916 i'
    · rw [← hj]; exact h_step_28917 j
  have h_step_23817 : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        expPolySum_2 b' R' m := by
    intro u b' R' hb' m
    rw [expPolySum_2, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, expPolySum_2 γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : expPolySum_2 γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [expPolySum_2, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h_step_23817 β Q h_step_14885 m, h_step_23817 β' Q' h_step_40795 m, hsum m, sub_self]
  have hz := h_step_23585 S.card γ (fun a => P (γ a)) h_step_32172 h_step_29846 hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, h_step_14885 i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' aux_sym_8036
      exact absurd (hβ (Finset.mem_filter.1 hi').2) aux_sym_8036
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' aux_sym_8036
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) aux_sym_8036
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem aux_lem_2055 (h_step_23585 : polyComplexDef_13) (h_step_51528 : polyComplexSumDef_7)
    {B N : ℕ → ℕ → ℕ} (hF : numberFieldPolyFinrankDef_43 B) (hS : SignThresholdWithInternal N) :
    polyComplexDef_15 (finsetDef_101 B N) (finsetDef_209 B) := by
  intro k H a u hu r hr s β Q aux_sym_4336 h_step_53176 M hM
  classical
  obtain ⟨K, _, _, σ, τ, aux_sym_8921, hτ, aux_sym_446⟩ := hF k H a u hu
  obtain ⟨t, h_step_17024, aux_sym_4436, aux_sym_5977, hD0, h_step_46571, h_step_27026, hQb, h_step_11046⟩ := aux_sym_446 r hr
  obtain ⟨h_step_40890, -, -⟩ := h_step_51528 k H a u hu r hr s β Q aux_sym_4336
  have h_step_8903 : ∀ i, ∃ j, σ (h_step_17024 j) = β i ∧ C (σ aux_sym_5977)⁻¹ * (aux_sym_4436 j).map σ = Q i := fun i =>
    eq_of_poly_complex_lem_18 h_step_23585 aux_sym_4336.1 aux_sym_4336.2.1 aux_sym_4336.2.2.1 h_step_11046.1 h_step_11046.2.1
      (fun m => (aux_sym_4336.2.2.2 m).symm.trans (h_step_11046.2.2.2 m)) i
  choose f h_step_28681 h_step_34161 using h_step_8903
  have h_step_23091 : ∀ i j, (Q i).coeff j = σ ((aux_sym_4436 (f i)).coeff j * aux_sym_5977⁻¹) := by
    intro i j
    rw [← h_step_34161 i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have h_step_43670 : ∀ x : K, ringHomComplexNormDef_2 (B k H) x → numberFieldDef_78 x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : ringHomComplexNormDef_2 ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := aux_lem_9652 K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : numberFieldDef_78 x = aux_sym_9179 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, numberFieldDef_78 (x * y) ≤ numberFieldDef_78 x + numberFieldDef_78 y :=
    fun x y => (aux_lem_31187 aux_lem_2895 K x y).1
  have hinv : ∀ x : K, numberFieldDef_78 x⁻¹ = numberFieldDef_78 x := fun x => by
    simpa using aux_lem_11454 aux_lem_2895 K x (-1)
  have h_step_49466 : ∀ i j, numberFieldDef_78 ((aux_sym_4436 (f i)).coeff j * aux_sym_5977⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((aux_sym_4436 (f i)).coeff j) aux_sym_5977⁻¹
    rw [hinv] at h1
    have h2 := h_step_43670 _ (hQb (f i) j)
    have h3 := h_step_43670 _ h_step_46571
    linarith
  obtain ⟨h_step_55160, h_step_28169⟩ : ∃ h_step_55160 : Fin s → K, h_step_55160 = fun i => h_step_17024 (f i) := ⟨_, rfl⟩
  obtain ⟨eK, h_step_10424⟩ : ∃ eK : Fin s → K,
      eK = fun i => (aux_sym_4436 (f i)).coeff (dominantDegree_2 β Q) * aux_sym_5977⁻¹ := ⟨_, rfl⟩
  have h_step_55080 : ∀ i, σ (h_step_55160 i) = β i := fun i => by rw [h_step_28169]; exact h_step_28681 i
  have h_step_44511 : ∀ i, σ (eK i) = (Q i).coeff (dominantDegree_2 β Q) := fun i => by
    rw [h_step_10424, h_step_23091]
  have hlead : ∀ m, dominantLeadInternal β Q m =
      (complexNormFinsetDef_7 (fun i => σ (eK i)) (fun i => σ (h_step_55160 i)) (aux_sym_10675 β) m).re := by
    intro m
    simp only [dominantLeadInternal, complexNormFinsetDef_7, dominantIndices_2, h_step_55080, h_step_44511]
  have hα0 : ∀ i, h_step_55160 i ≠ 0 := fun i h0 => aux_sym_4336.2.1 i (by rw [← h_step_55080 i, h0, map_zero])
  have h_step_3691 : ∀ i, numberFieldDef_78 (h_step_55160 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_step_43670 _ (h_step_27026 (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [h_step_28169]; push_cast; linarith
  have h_step_47748 : ∀ i, numberFieldDef_78 (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [h_step_10424]; push_cast; exact h_step_49466 i _
  have hneg : ∃ m₁, (complexNormFinsetDef_7 (fun i => σ (eK i)) (fun i => σ (h_step_55160 i))
      (aux_sym_10675 β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := h_step_53176
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, aux_sym_3668, h_step_25696⟩ := finrank_le_of_number_field_ring_hom_lem_3 σ τ hτ s (2 * B k H) h_step_55160 eK
    (aux_sym_10675 β) hα0 h_step_3691 h_step_47748 hneg M
  rw [← hlead] at h_step_25696
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_step_44514 : dominantDegree_2 β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (dominantIndices_2 β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := h_step_53176
      rw [dominantLeadInternal, dominantIndices_2, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le aux_sym_3668 (Nat.add_le_add_left ?_ M)
    unfold finsetDef_209
    exact le_trans (Finset.le_sup (f := fun d => auxDef_7348 s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8921)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        auxDef_7348 n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have h_step_24035 : finsetDef_101 B N k H ≤ m := hM.trans hm1
  have h_step_10881 : N k H ≤ m := (le_max_left _ _).trans h_step_24035
  have hTm : auxDef_5638 s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans h_step_24035)
    exact le_trans (Finset.le_sup (f := fun d => auxDef_5638 s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8921)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        auxDef_5638 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := dominantDegree_2 β Q with he
  set ρ := aux_sym_10675 β with hρ
  set aux_sym_7326 := auxDef_5638 s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with h_step_8670
  have h_step_51627 : (0 : ℝ) < aux_sym_7326 := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold auxDef_5638 auxDef_1116; positivity)
  have h_step_34892 : (aux_sym_7326 : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [h_step_8670]; exact_mod_cast hTm
  have h_step_26401 : 0 ≤ Cb := by rw [h_step_8670]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (aux_sym_7326 : ℝ) * k * k * Cb := by positivity
    linarith
  have h_step_16459 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (aux_sym_7326 : ℝ) * k * k * Cb := by positivity
    linarith
  have h_step_17615 : ∀ i ∈ dominantIndices_2 β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have h_step_22640 : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, aux_sym_10675]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (aux_sym_4336.2.1 _)) h2
  have h_step_13520 : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [h_step_23091, h_step_8670]
    refine ((aux_lem_11096 K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (exp_le_lem_324 (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (h_step_49466 i j) (Nat.cast_nonneg _)
  obtain ⟨aux_sym_5108, h_step_48405⟩ : ∃ aux_sym_5108 : ℂ, aux_sym_5108 = ∑ i ∈ dominantIndices_2 β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have aux_sym_4142 : dominantPartInternal β Q m m = (m : ℝ) ^ e * dominantLeadInternal β Q m + aux_sym_5108.re := by
    have hsplit : ∑ i ∈ dominantIndices_2 β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ dominantIndices_2 β, (Q i).coeff e * β i ^ m + aux_sym_5108 := by
      rw [h_step_48405, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [dominantPartInternal, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have h_step_12338 : ∀ i ∈ dominantIndices_2 β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, h_step_17615 i hi]
    have h_step_13601 : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ h_step_16459 (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (h_step_13520 i j) h_step_13601 (by positivity) h_step_26401
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_step_22640.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have h_step_12352 : (m : ℝ) * ‖aux_sym_5108‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((dominantIndices_2 β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard h_step_44514
    calc (m : ℝ) * ‖aux_sym_5108‖
        ≤ (m : ℝ) * ∑ i ∈ dominantIndices_2 β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [h_step_48405]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ dominantIndices_2 β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ dominantIndices_2 β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h_step_12338 i hi j hj
      _ = ((dominantIndices_2 β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have aux_sym_6613 : (k : ℝ) * k * Cb < m / aux_sym_7326 := by
    rw [lt_div_iff₀ h_step_51627]
    linarith
  have h1 : (m : ℝ) * dominantLeadInternal β Q m ≤ -(ρ ^ m) * (m / aux_sym_7326) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / aux_sym_7326) = -(ρ ^ m) * (m / aux_sym_7326) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h_step_25696 hm0.le
  have h3 : (m : ℝ) * aux_sym_5108.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans h_step_12352
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * dominantLeadInternal β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / aux_sym_7326)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / aux_sym_7326) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * dominantPartInternal β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * dominantLeadInternal β Q m) + (m : ℝ) * aux_sym_5108.re := by
    rw [aux_sym_4142]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / aux_sym_7326)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / aux_sym_7326) := by ring
  have hV : dominantPartInternal β Q m m < 0 := by
    have aux_sym_10106 : (m : ℝ) * dominantPartInternal β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have h_step_56076 := hS k H a u hu r hr s β Q aux_sym_4336 hs0 m h_step_10881
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (skolemPeriod_2 k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem aux_lem_11845 (h_step_23585 : polyComplexDef_13) (h_step_51528 : polyComplexSumDef_7)
    (hF : computableDef_197) (hS : SignThresholdEffectiveInternal) : computableDef_26 := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, h_step_16341, hN⟩ := hS
  exact ⟨finsetDef_101 B N, finsetDef_209 B, computable_lem_685 hBc h_step_16341,
    computable_lem_669 hBc, aux_lem_2055 h_step_23585 h_step_51528 hB hN⟩

end aux_sym_5167.AuxNs191.AuxNs80
