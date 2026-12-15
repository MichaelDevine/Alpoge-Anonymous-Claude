module

public import Proofs.CombinatoricsGraph.ArtinGaloisNs1612CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs306MeasurableExpMono
public import Proofs.ArtinGalois.ArtinGaloisNs38CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000.ArtinGaloisNs1612 ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000.ConvexMeasureNs306

theorem prime_spectrum_log_le_lem_2 (P : AbelianHeightsNs136) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ AbelianHeightsNs136.wt P η m k₀ k₁ := by
  unfold AbelianHeightsNs136.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem artin_galois_le_lem_3694 (g : ℤ → ℕ) {β₀ η : ℝ} (hβ₀ : 0 < β₀) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hη : 0 < η)
    (val_fld_128 : η ≤ 1 / 100) (m : ℕ) : AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) η m 0 (artinGaloisDef_898 β₀ η) ≤ m := by
  set T := artinGaloisDef_898 β₀ η with h_step_hyp_60652
  have val_fld_2864 : 0 ≤ T := by
    rw [h_step_hyp_60652, artinGaloisDef_898]; exact Int.ceil_nonneg (div_nonneg hβ₀.le hη.le)
  have h_le_hyp_342 : (T : ℝ) * η ≤ 2 / 100 := by
    have h1 : (T : ℝ) < β₀ / η + 1 := by rw [h_step_hyp_60652, artinGaloisDef_898]; exact Int.ceil_lt_add_one _
    have h2 : (T : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hS : Real.exp (T * η) - 1 ≤ 1 := by
    have := Real.exp_le_exp.mpr (h_le_hyp_342.trans (show (2 / 100 : ℝ) ≤ Real.log 2 by
      have := Real.log_two_gt_d9; linarith))
    rw [Real.exp_log (by norm_num)] at this
    linarith
  unfold AbelianHeightsNs136.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T,
        (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hl : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have hP : (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g j k : ℝ) ≤ 1 := by
          unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22; split_ifs <;> simp
        nlinarith [NNReal.coe_nonneg (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g j k)]
    _ = m * (Real.exp (T * η) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, exp_sum_mem_lem_6 η T val_fld_2864]
    _ ≤ m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

theorem sum_le_lem_160 {g : ℤ → ℕ} {β₀ η : ℝ} {m : ℕ} (hη : 0 < η) (hg : ∀ k, g k ≤ m) :
    η * ∑ k ∈ Finset.Ico 0 (artinGaloisDef_898 β₀ η), (g k : ℝ) ≤ AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) η m 0 (artinGaloisDef_898 β₀ η) := by
  unfold AbelianHeightsNs136.wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have core_arithmetic_exists_lem_758 : 0 ≤ k := (Finset.mem_Ico.mp hk).1
  have h_card_hyp_132 : ∑ j ∈ Finset.range m, (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g j k : ℝ) = g k := by
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
    simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
    rw [this, Finset.card_range]
  rw [← Finset.sum_mul, h_card_hyp_132, mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_lem_370 hη.le core_arithmetic_exists_lem_758) (Nat.cast_nonneg _)


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_sum_le_lem_106 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ} (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hη : 0 < η) (h_eq_hyp_2760 : η ≤ 1 / (2 : ℝ) ^ g) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) (τ : L ≃ₐ[ℚ] L) :
    (2 : ℝ) ^ g / (64 * n) * artinGaloisDef_126 (Fintype.card (L ≃ₐ[ℚ] L)) n *
        (∑ β : Fin N × Fin n × Fin M, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - β.2.1) η n 0 (artinGaloisDef_898 β₀ η)) -
      Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (core_arithmetic_le_lem_14 n + 1) * (4 * n) ≤
      ∑ ν : Fin (cardDef_112 N n M g) ⊕ Fin (cardDef_24 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 (n := n) (M := M) f g) (artinGaloisDef_1230 (n := n) (M := M) f g η x) τ ν τ')) η n 0 (artinGaloisDef_898 β₀ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ ⌈x⌉₊ := by exact_mod_cast hnx.trans (Nat.le_ceil x)
  have hD : 0 < 2 ^ g := by positivity
  have h_le_hyp_4854 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact h_eq_hyp_2760
  have hr : core_arithmetic_le_lem_14 n = 50 * n := rfl
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hfb : ∀ β : Fin N × Fin n × Fin M, ∀ k, f β.1 k - β.2.1 ≤ n := fun β k =>
    (Nat.sub_le _ _).trans ((h_le_hyp_860 β.1).1 k)
  obtain ⟨W, hW⟩ : ∃ W : Fin N × Fin n × Fin M → ℝ, ∀ β, W β =
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - β.2.1) η n 0 (artinGaloisDef_898 β₀ η) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N × Fin n × Fin M → Fin (core_arithmetic_le_lem_14 n + 1) → ℕ → ℝ, ∀ β i α, Q β i α =
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice (2 ^ g) (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α) 1 η ⌈x⌉₊))
        η n 0 (artinGaloisDef_898 β₀ η) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin N × Fin n × Fin M → Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g) → ℝ, ∀ β p, G β p =
      Q β p.1 p.2 + ((Fintype.card (L ≃ₐ[ℚ] L) - 1 : ℕ) : ℝ) * Q β (Fin.rev p.1) p.2 := ⟨_, fun _ _ => rfl⟩
  have h_step_hyp_54034 : ∀ t : Fin (cardDef_112 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22
      (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 (n := n) (M := M) f g) (artinGaloisDef_1230 (n := n) (M := M) f g η x) τ (Sum.inl t) τ'))
        η n 0 (artinGaloisDef_898 β₀ η) = W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g)).symm t).1 := by
    intro t
    classical
    simp only [ArtinDedekindLSeries.IsAbsPropPred20]
    rw [Fintype.sum_eq_single τ (fun τ' hτ' => by rw [if_neg hτ', combinatorics_graph_eq_zero_lem_24]), if_pos rfl, hW]
    rfl
  have hQb : ∀ (t : Fin (cardDef_24 N n M g)) (b : Bool),
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (artinGaloisDef_1230 (n := n) (M := M) f g η x t b)) η n 0 (artinGaloisDef_898 β₀ η) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).1
          (if b then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.2 : ℕ) := by
    intro t b
    rw [hQ]
    rfl
  have hball : ∀ t : Fin (cardDef_24 N n M g), ∑ τ' : L ≃ₐ[ℚ] L, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22
      (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 (n := n) (M := M) f g) (artinGaloisDef_1230 (n := n) (M := M) f g η x) τ (Sum.inr t) τ'))
        η n 0 (artinGaloisDef_898 β₀ η) = G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).1
          ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1 := by
    intro t
    classical
    simp only [ArtinDedekindLSeries.IsAbsPropPred20, hQb]
    rw [Fintype.sum_eq_add_sum_compl τ, hG]
    have hc : ∀ τ' ∈ ({τ}ᶜ : Finset (L ≃ₐ[ℚ] L)),
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).1
          (if decide (τ' = τ) = true then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.2 : ℕ) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).1
          (Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1.2 : ℕ) := by
      intro τ' hτ'
      have coeff_ne_zero_of_val_lem : τ' ≠ τ := by simpa using hτ'
      simp [coeff_ne_zero_of_val_lem]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
    simp
  have h_step_hyp_33732 : ∀ y : (Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g, G y.1 y.2.1 ≤ W y.1 := by
    intro y
    obtain ⟨β, ⟨⟨i, α⟩, hy⟩⟩ := y
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨hi, hα, hα'⟩ := hy'
    have hΘ : (0 : ℝ) < 64 * n := by linarith
    have hk := artin_galois_prop_lem_1002 f h_le_hyp_860 h_step_hyp_11720 one_pos hη hr β i hi hΘ hD (α : ℕ) hα hα'
    have h_le_hyp_5810 := artin_galois_prop_lem_1716 f h_le_hyp_860 h_step_hyp_11720 one_pos hη hr β i hi hΘ hD (α : ℕ) hα
    have h_step_hyp_9322 : Q β i α ≤ W β := by
      rw [hQ, hW, hk]
      exact combinatorics_graph_le_lem_1532 (fun k => combinatorics_graph_le_lem_604 _ hη _ k) hη.le _ _ _
    have h_le_hyp_5894 : Q β (Fin.rev i) α = 0 := by
      rw [hQ, h_le_hyp_5810, show IsExpCardLePred (0 : ℕ → ℝ → ℝ≥0) 1 η ⌈x⌉₊ = fun _ => 0 from funext (combinatorics_graph_eq_zero_lem_130 hη _),
        combinatorics_graph_eq_zero_lem_24]
    show G β (i, α) ≤ W β
    rw [hG]
    simp only
    rw [h_le_hyp_5894, mul_zero, add_zero]
    exact h_step_hyp_9322
  have hA : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), G β p ≤
      ∑ ν : Fin (cardDef_112 N n M g) ⊕ Fin (cardDef_24 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 (n := n) (M := M) f g) (artinGaloisDef_1230 (n := n) (M := M) f g η x) τ ν τ'))
          η n 0 (artinGaloisDef_898 β₀ η) := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun t _ => h_step_hyp_54034 t, Finset.sum_congr rfl fun t _ => hball t]
    have eK : ∑ t : Fin (cardDef_112 N n M g), W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g)).symm t).1 =
        ∑ y : (Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g, W y.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g)).symm.sum_comp (fun y => W y.1)
    have eB : ∑ t : Fin (cardDef_24 N n M g), G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).1
        ((Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm t).2.1 =
        ∑ y : (Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g, G y.1 y.2.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g)).symm.sum_comp (fun y => G y.1 y.2.1)
    rw [eK, eB]
    have eL : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), G β p =
        ∑ y : (Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g, G y.1 y.2.1 +
          ∑ y : (Fin N × Fin n × Fin M) × ArtinGaloisStruct356 n g, G y.1 y.2.1 := by
      have matrix_linear_eq_lem_9940 : ∀ β, ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), G β p =
          ∑ p : ArtinGaloisStruct386 n g, G β p.1 + ∑ p : ArtinGaloisStruct356 n g, G β p.1 := fun β => by
        rw [← Finset.sum_subtype (IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)) (fun _ => Iff.rfl) (G β),
          ← Finset.sum_subtype (IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n))ᶜ (fun _ => Finset.mem_compl) (G β),
          Finset.sum_add_sum_compl]
      rw [Finset.sum_congr rfl fun β _ => matrix_linear_eq_lem_9940 β, Finset.sum_add_distrib,
        ← Fintype.sum_prod_type' (f := fun β (p : ArtinGaloisStruct386 n g) => G β p.1),
        ← Fintype.sum_prod_type' (f := fun β (p : ArtinGaloisStruct356 n g) => G β p.1)]
    rw [eL]
    exact add_le_add (Finset.sum_le_sum fun y _ => h_step_hyp_33732 y) le_rfl
  have hB : ∀ β, ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), G β p =
      Fintype.card (L ≃ₐ[ℚ] L) * ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β
    have h_step_hyp_32032 : ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), Q β (Fin.rev p.1) p.2 =
        ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), Q β p.1 p.2 :=
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (2 ^ g)))).sum_comp
        (fun p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g) => Q β p.1 p.2)
    have hsplit : ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), Q β p.1 p.2 =
        ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun α => Q β i α) _
    simp only [hG]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_step_hyp_32032, hsplit, Nat.cast_sub core_arithmetic_eq_lem_3242]
    push_cast
    ring
  have hP : ∀ β i, ∑ α ∈ Finset.range (2 ^ g),
      expSumIntegralDef (slice (2 ^ g) (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α) 1 β₀ ⌈x⌉₊ - 4 * n ≤
        ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β i
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have polynomial_rings_eq_lem_5442 := sum_mem_lem_1732 f h_le_hyp_860 h_step_hyp_11720 one_pos hη hr hn β i hD h_le_hyp_4854 ⌈x⌉₊ hm
    have matrix_linear_eq_lem_8968 : ∀ α ∈ Finset.range (2 ^ g), AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice (2 ^ g) (64 * n)
        (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α) 1 η ⌈x⌉₊)) η ⌈x⌉₊ 0 (artinGaloisDef_898 β₀ η) = Q β i α := by
      intro α _
      have hw := (sum_mem_of_prime_lem_34 f h_le_hyp_860 h_step_hyp_11720 one_pos hη hr hn β i hD h_le_hyp_4854 2 ⌈x⌉₊ hm).2 α
      rw [hQ, exp_sum_mem_lem_18 _ _ (fun k => (hw.1 k).trans hm), exp_sum_mem_lem_18 _ _ hw.1]
    rw [Finset.sum_congr rfl matrix_linear_eq_lem_8968] at polynomial_rings_eq_lem_5442
    linarith
  have h_step_hyp_8976 : ∀ β : Fin N × Fin n × Fin M, ∀ j k', AbelianHeightsNs136.IsCoreArithmeticLtPred22 (fun k => f β.1 k - β.2.1) j k' ≠ 0 →
      0 ≤ k' ∧ (k' + 1) * η ≤ β₀ := by
    intro β j k' h0
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22 at h0
    by_cases hj : j < f β.1 k' - β.2.1
    · exact (h_le_hyp_860 β.1).2 k' (by omega)
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  obtain ⟨I, hI⟩ : ∃ I : Fin N × Fin n × Fin M → ℕ → ℝ, ∀ β j, I β j =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (artinGaloisDef_1354 f 1 η β j μ : ℝ) / 1 := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ β, ∑ j ∈ Finset.range ⌈x⌉₊, I β j = W β := by
    intro β
    simp only [hI]
    rw [hW, exp_sum_mem_lem_18 _ _ (hfb β), ← exp_sum_mem_lem_18 _ _ (fun k => (hfb β k).trans hm)]
    exact convex_measure_eq_lem_502 _ one_pos hη hβ₀ ⌈x⌉₊ (h_step_hyp_8976 β)
  have h_sum_hyp_100 : ∀ β, ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range (2 ^ g), expSumIntegralDef (slice (2 ^ g) (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ((core_arithmetic_le_lem_14 n - i : ℕ) : ℝ)) * W β +
        (core_arithmetic_le_lem_14 n + 1) * ∑ k' : Fin n, W (β.1, k', β.2.2)) := by
    intro β
    unfold expSumIntegralDef
    rw [sum_mem_lem_978, Finset.sum_congr rfl fun j _ => exp_sum_integral_mem_lem f h_le_hyp_860 hn h_step_hyp_11720 hη (2 ^ g) β j]
    simp only [← hI]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range ⌈x⌉₊) (t := Finset.univ), hS]
    simp only [hS]
  have hW' : ∑ β : Fin N × Fin n × Fin M, ∑ k' : Fin n, W (β.1, k', β.2.2) = n * ∑ β, W β := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hC : ∑ β : Fin N × Fin n × Fin M, ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range (2 ^ g), expSumIntegralDef (slice (2 ^ g) (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ((core_arithmetic_le_lem_14 n - i : ℕ) : ℝ)) + (core_arithmetic_le_lem_14 n + 1) * n) *
        ∑ β, W β := by
    rw [Finset.sum_congr rfl fun β _ => h_sum_hyp_100 β, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hW']
    ring
  have h_sum_hyp_230 : (∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ((core_arithmetic_le_lem_14 n - i : ℕ) : ℝ)) = ((core_arithmetic_le_lem_14 n * (core_arithmetic_le_lem_14 n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => core_arithmetic_le_lem_14 n - i) (core_arithmetic_le_lem_14 n + 1)]
    have := Finset.sum_range_reflect (fun i => i) (core_arithmetic_le_lem_14 n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h1 : ∀ β : Fin N × Fin n × Fin M, (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
      (∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range (2 ^ g), expSumIntegralDef (slice (2 ^ g) (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α) 1 β₀ ⌈x⌉₊) -
        Fintype.card (L ≃ₐ[ℚ] L) * ((core_arithmetic_le_lem_14 n + 1) * (4 * n)) ≤ ∑ p : Fin (core_arithmetic_le_lem_14 n + 1) × Fin (2 ^ g), G β p := by
    intro β
    rw [hB β]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (core_arithmetic_le_lem_14 n + 1)))) => hP β i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 core_arithmetic_exists_lem_828
    push_cast at h3 ⊢
    linarith
  have h_step_hyp_19612 : (∑ β : Fin N × Fin n × Fin M, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - β.2.1) η n 0 (artinGaloisDef_898 β₀ η)) =
      ∑ β, W β := Finset.sum_congr rfl fun β _ => (hW β).symm
  rw [h_step_hyp_19612]
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum fun β _ => h1 β) hA)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC, h_sum_hyp_230, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  unfold artinGaloisDef_126
  push_cast
  ring

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000
