import Proofs.Computability.ComputableFinset4
import Proofs.NumberField.NumberFieldPolyFinrankEq6
import Proofs.Polynomial.PolyFinrankComplexLe
import Proofs.Polynomial.PolyComplexNorm2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq13
import Proofs.Polynomial.PolyComplexFinset2
import Proofs.Polynomial.PolyComplexFinsetNeZero
import Proofs.Polynomial.PolyComplexSum

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem aux_lem_15521 (h_step_23585 : polyComplexDef_13) (h_step_51528 : polyComplexSumDef_7)
    {B N : ℕ → ℕ → ℕ} (hF : numberFieldPolyFinrankDef_43 B) (hS : SignThresholdWithInternal N) :
    polyComplexDef_7 (auxDef_9004 B N) := by
  intro k H a u hu r hr s β Q aux_sym_4336 hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := aux_sym_4336.2.2.2 m
    rw [expPolySum_2, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (skolemPeriod_2 k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, aux_sym_8921, hτ, aux_sym_446⟩ := hF k H a u hu
  obtain ⟨t, h_step_17024, aux_sym_4436, aux_sym_5977, hD0, h_step_46571, h_step_27026, hQb, h_step_11046⟩ := aux_sym_446 r hr
  obtain ⟨h_step_40890, -, -⟩ := h_step_51528 k H a u hu r hr s β Q aux_sym_4336
  have h_step_8903 : ∀ i, ∃ j, σ (h_step_17024 j) = β i ∧ C (σ aux_sym_5977)⁻¹ * (aux_sym_4436 j).map σ = Q i := fun i =>
    eq_of_poly_complex_lem_18 h_step_23585 aux_sym_4336.1 aux_sym_4336.2.1 aux_sym_4336.2.2.1 h_step_11046.1 h_step_11046.2.1
      (fun m => (aux_sym_4336.2.2.2 m).symm.trans (h_step_11046.2.2.2 m)) i
  choose f h_step_28681 h_step_34161 using h_step_8903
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
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨h_step_55160, h_step_28169⟩ : ∃ h_step_55160 : Fin s → K, h_step_55160 = fun i => h_step_17024 (f i) := ⟨_, rfl⟩
  obtain ⟨aux_sym_7290, hPK⟩ : ∃ aux_sym_7290 : Fin s → K[X], aux_sym_7290 = fun i => C aux_sym_5977⁻¹ * aux_sym_4436 (f i) := ⟨_, rfl⟩
  have h_step_55080 : (fun i => σ (h_step_55160 i)) = β := funext fun i => by rw [h_step_28169]; exact h_step_28681 i
  have h_step_43696 : (fun i => (aux_sym_7290 i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact h_step_34161 i
  have hα0 : ∀ i, h_step_55160 i ≠ 0 := fun i h0 => aux_sym_4336.2.1 i (by
    have h1 : σ (h_step_55160 i) = β i := congrFun h_step_55080 i
    rw [← h1, h0, map_zero])
  have h_step_3691 : ∀ i, numberFieldDef_78 (h_step_55160 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_step_43670 _ (h_step_27026 (f i))
    rw [h_step_28169]; push_cast; linarith
  have h_step_35345 : ∀ i j, numberFieldDef_78 ((aux_sym_7290 i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul aux_sym_5977⁻¹ ((aux_sym_4436 (f i)).coeff j)
    rw [hinv] at h1
    have h2 := h_step_43670 _ (hQb (f i) j)
    have h3 := h_step_43670 _ h_step_46571
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_step_17065 : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have h_step_13890 : (Finset.univ.sup fun i => (aux_sym_7290 i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (aux_sym_7290 i).natDegree = (Q i).natDegree := by
      rw [← congrFun h_step_43696 i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact h_step_17065 i
  obtain ⟨L, c, E, y, h_step_14704, -, -, h_step_49124, hch, h_step_41959, h_step_38824, -, hpos, aux_sym_398⟩ :=
    poly_finrank_eq_zero_of_number_field_lem σ τ hτ s (2 * B k H) h_step_55160 aux_sym_7290 hα0 h_step_3691 h_step_35345
  rw [h_step_55080, h_step_43696] at hpos aux_sym_398
  set d := Module.finrank ℚ K with hd
  set D₀ := auxDef_9929 s (auxDef_11550 s d (2 * (2 * B k H) * auxDef_661 d)) with h_step_19176
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * auxDef_661 d + 2 with h_step_15177
  set X₀ := auxDef_918 d s (2 * s) D₀ k hc with h_step_36059
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, complexNormDef_5 z →
      0 ≤ (complexSumDef_74 (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine complex_eval_le_of_poly_lem D₀ (c r' ε) E h_step_49124 σ (h_step_38824 r' ε)
      (fun x' hx' => complex_eval_ne_zero_of_number_field_lem σ D₀ k hc (c r' ε) E h_step_49124
        (fun i => (h_step_41959 r' ε i).trans h_step_13890) (hch r' ε hr' hε) hx') (aux_sym_398 hstab r' ε) hx hz
  have h_step_18736 : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ finsetDef_412 k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => auxDef_918 d s (2 * s)
          (auxDef_9929 s (auxDef_11550 s d (2 * (2 * B k H) * auxDef_661 d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * auxDef_661 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8921)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          auxDef_918 d n (2 * n)
            (auxDef_9929 n (auxDef_11550 n d (2 * (2 * B k H) * auxDef_661 d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * auxDef_661 d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : finsetDef_412 k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ dominantPartInternal β Q m m := by
    have h_step_31253 : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ h_step_14704) (Nat.mod_lt _ (by norm_num)) (m : ℝ) h_step_18736)
    rwa [h_step_31253] at h1
  have h_step_10881 : N k H ≤ m := (le_max_left _ _).trans hm
  have h_step_47541 := hS k H a u hu r hr s β Q aux_sym_4336 hs0 m h_step_10881
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (skolemPeriod_2 k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem aux_lem_4463 : computableDef_24 := by
  have h_step_51528 : polyComplexSumDef_7 := aux_lem_12124 aux_lem_21004 aux_lem_10684
  obtain ⟨B, hBc, hB⟩ := aux_lem_25176
  obtain ⟨N, h_step_16341, hN⟩ := aux_lem_2748 h_step_51528 aux_lem_25176
  exact ⟨auxDef_9004 B N, computable_lem_605 hBc h_step_16341,
    aux_lem_15521 aux_lem_21004 h_step_51528 hB hN⟩

end aux_sym_5167.AuxNs191.AuxNs80
