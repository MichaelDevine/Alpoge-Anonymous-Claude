module
public import Proofs.CoreArithmetic.Subspace2PositivityThresholdWith

public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem DiscrFinrankLogStruct22 (C : ℕ → ℕ → ℕ) (hCF : IsFinrankInjExistsPred) (h_ne_zero_hyp_1558 : FinrankStruct34)
    (hRS : InjStruct70) (hC : IsWittSubspaceEqPred1516 C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ torsionBound (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ IsWittSubspaceNeZeroPred44 α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, wittSubspaceDef_416 (α s) ≤ linearRecurrenceDef_160 k H (Module.finrank ℚ K)) ∧
        (∀ s, wittSubspaceDef_416 (e s) ≤ linearRecurrenceDef_160 k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, h_step_hyp_48996, iN, σ, τ, β, γ, IsPolyCoeffNatDegLePred6, hτ, hinj, coeff_ne_zero_of_val_lem, hadj, h_step_hyp_57952, sumDef_264, h_step_hyp_54354, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, h_le_hyp_4022, h_ne_zero_hyp_1758, h_le_hyp_12380⟩ := h_ne_zero_hyp_1558 K
  refine ⟨K, h_step_hyp_48996, iN, σ, τ, L, hτ, IsPolyCoeffNatDegLePred6, h_le_hyp_4022, h_ne_zero_hyp_1758, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, h_log_height_hyp_10, h_step_hyp_53952, coreArithmeticDef_2274⟩ :=
      hRS K k L H (linearRecurrenceDef_94 k H) β γ hinj coeff_ne_zero_of_val_lem h_le_hyp_4022 h_le_hyp_12380 h_step_hyp_57952 h_step_hyp_54354 r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ linearRecurrenceDef_160 k H (Module.finrank ℚ K) := by
        unfold linearRecurrenceDef_160
        calc L * H ≤ torsionBound (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ h_ne_zero_hyp_1758
          _ ≤ linearRecurrenceDef_94        k H + torsionBound (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (linearRecurrenceDef_94   k H + torsionBound (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (h_log_height_hyp_10 s).trans ?_
      exact_mod_cast hN
    · have hN : k * (linearRecurrenceDef_94 k H + L * H + 1) ≤ linearRecurrenceDef_160 k H (Module.finrank ℚ K) := by
        unfold linearRecurrenceDef_160
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H h_ne_zero_hyp_1758; omega)
      refine (h_step_hyp_53952 s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [coreArithmeticDef_2274 m]
        _ = sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [sumDef_274, map_sum, map_mul, map_pow]

theorem inj_eq_lem_202 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : IsWittSubspaceNeZeroPred44 α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra coeff_ne_zero_of_val_lem
  exact hα.2 i j coeff_ne_zero_of_val_lem 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem norm_exists_lem_100 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem core_arithmetic_prop_lem_3600 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : IsFinrankInjExistsPred) (h_ne_zero_hyp_1558 : FinrankStruct34) (hRS : InjStruct70) (h_le_hyp_866 : IsInjEqZeroPred4)
    (hCS : DiscrLogNormStruct A) (h_le_hyp_11796 : IsArtinGaloisExistsPred514) (hC : IsWittSubspaceEqPred1516 C) :
    PositivityThresholdWith (linearRecurrenceDef_170 A C) := by
  intro k H a u hu matrix_linear_eq_of_mvpoly_poly_lem_12 m₀ hm₀
  obtain ⟨K, h_step_hyp_48996, iN, σ, τ, L, hτ, IsPolyCoeffNatDegLePred6, h_le_hyp_4022, h_ne_zero_hyp_1758, hD, h_mem_hyp_1784⟩ :=
    DiscrFinrankLogStruct22 C hCF h_ne_zero_hyp_1558 hRS hC hu
  obtain ⟨h_step_hyp_23214, h_poly_hyp_4⟩ := Filter.eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hr : m₀ % L < L := Nat.mod_lt _ h_le_hyp_4022
  obtain ⟨n, α, e, hnk, hnd, he, h_log_height_hyp_10, h_step_hyp_53952, coreArithmeticDef_2274⟩ := h_mem_hyp_1784 (m₀ % L) hr
  have h_step_hyp_51886 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← coreArithmeticDef_2274 m]; simp
  have h_step_hyp_47470 : ∀ m, (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← coreArithmeticDef_2274 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := h_step_hyp_47470 (m₀ / L)
    simp only [sumDef_274, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← h_step_hyp_51886]
    exact_mod_cast h.le
  obtain ⟨R, hR1, h_le_hyp_668⟩ := norm_exists_lem_100 σ α hn
  have h_lt_hyp_346 : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => h_le_hyp_866 n _ _ (inj_eq_lem_202 σ hnd) hW R m
  have h_step_hyp_63322 := fun m hm =>
    hCS K σ τ hτ n (linearRecurrenceDef_160 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he h_log_height_hyp_10 h_step_hyp_53952 hD hW R hR1 h_le_hyp_668 m hm
  have hq : linearRecurrenceDef_124 A n (Module.finrank ℚ K) (linearRecurrenceDef_160 k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => linearRecurrenceDef_124 A n (Module.finrank ℚ K)
      (linearRecurrenceDef_160 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound d * ((Finset.range (k + 1)).sup
      (fun n => linearRecurrenceDef_124 A n d (linearRecurrenceDef_160 k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le h_le_hyp_4022).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul h_ne_zero_hyp_1758 (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have h_lt_hyp_1160 : (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [h_step_hyp_47470, h_step_hyp_51886]; exact_mod_cast hneg
  have h_lt_hyp_1200 : (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (h_step_hyp_63322 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 h_lt_hyp_1160.le)
    · exact h.2
  obtain ⟨m', hm', h_step_hyp_33736⟩ := h_le_hyp_11796 n _ _ R h_lt_hyp_346 hV _ h_lt_hyp_1200 (max (m₀ / L) h_step_hyp_23214)
  have h_lt_hyp_1778 : (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (h_step_hyp_63322 m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 h_step_hyp_33736.le)
    · exact h.1
  rw [h_step_hyp_47470] at h_lt_hyp_1778
  have h_eq_hyp_6070 : h_step_hyp_23214 ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' h_le_hyp_4022
    omega
  have := h_poly_hyp_4 _ h_eq_hyp_6070
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem core_arithmetic_prop_lem_3662 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : IsFinrankInjExistsPred) (h_ne_zero_hyp_1558 : FinrankStruct34) (hRS : InjStruct70) (h_le_hyp_866 : IsInjEqZeroPred4)
    (hCS : DiscrLogNormStruct A) (h_log_le_hyp_870 : ArtinGaloisStruct416) (hC : IsWittSubspaceEqPred1516 C) :
    PositivityFiniteWith (linearRecurrenceDef_22 A C) := by
  intro k H a u hu h_step_hyp_39866 m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, h_step_hyp_48996, iN, σ, τ, L, hτ, IsPolyCoeffNatDegLePred6, h_le_hyp_4022, h_ne_zero_hyp_1758, hD, h_mem_hyp_1784⟩ :=
    DiscrFinrankLogStruct22 C hCF h_ne_zero_hyp_1558 hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ h_le_hyp_4022
  obtain ⟨n, α, e, hnk, hnd, he, h_log_height_hyp_10, h_step_hyp_53952, coreArithmeticDef_2274⟩ := h_mem_hyp_1784 (m₀ % L) hr
  have h_step_hyp_51886 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← coreArithmeticDef_2274 m]; simp
  have h_step_hyp_47470 : ∀ m, (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← coreArithmeticDef_2274 m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := h_step_hyp_47470 (m₀ / L)
    simp only [sumDef_274, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [h_step_hyp_51886] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, h_le_hyp_668⟩ := norm_exists_lem_100 σ α hn
  have hV : ∀ m, (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => h_le_hyp_866 n _ _ (inj_eq_lem_202 σ hnd) hW R m
  have h_step_hyp_63322 := fun m hm =>
    hCS K σ τ hτ n (linearRecurrenceDef_160 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he h_log_height_hyp_10 h_step_hyp_53952 hD hW R hR1 h_le_hyp_668 m hm
  set T := linearRecurrenceDef_124 A n (Module.finrank ℚ K) (linearRecurrenceDef_160 k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set ArtinGaloisJoinNs := linearRecurrenceDef_178 n (Module.finrank ℚ K) (linearRecurrenceDef_160 k H (Module.finrank ℚ K))
  have hbound : L * (T + ArtinGaloisJoinNs + 1) ≤ linearRecurrenceDef_22 A C k H := by
    have h1 := Finset.le_sup (f := fun n => linearRecurrenceDef_124 A n (Module.finrank ℚ K)
      (linearRecurrenceDef_160 k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        linearRecurrenceDef_178 n (Module.finrank ℚ K) (linearRecurrenceDef_160 k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound d * ((Finset.range (k + 1)).sup
      (fun n => linearRecurrenceDef_124 A n d (linearRecurrenceDef_160 k H d) (C k d * (1 + k * H)) +
        linearRecurrenceDef_178 n d (linearRecurrenceDef_160 k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6))
    exact (Nat.mul_le_mul h_ne_zero_hyp_1758 (Nat.succ_le_succ h1)).trans h2
  have h_eq_hyp_6070 : linearRecurrenceDef_22 A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (h_step_hyp_39866 m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le h_le_hyp_4022).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + ArtinGaloisJoinNs + 1)).trans (hbound.trans h_eq_hyp_6070.le)
  have h_lt_hyp_1160 : (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [h_step_hyp_47470, h_step_hyp_51886]; exact_mod_cast hneg
  have h_lt_hyp_1200 : (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (h_step_hyp_63322 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 h_lt_hyp_1160.le)
    · exact h.2
  obtain ⟨m', h_le_hyp_5130, h_step_hyp_19938, h_step_hyp_33736⟩ :=
    h_log_le_hyp_870 K σ τ hτ n (linearRecurrenceDef_160 k H (Module.finrank ℚ K)) α e R hnd.1 h_log_height_hyp_10 h_step_hyp_53952 hV ⟨_, h_lt_hyp_1200⟩ T
  have h_lt_hyp_1778 : (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (h_step_hyp_63322 m' h_le_hyp_5130).2 with h | h
    · exact absurd h.2 (not_lt.2 h_step_hyp_33736.le)
    · exact h.1
  rw [h_step_hyp_47470] at h_lt_hyp_1778
  have h_step_hyp_47216 : L * m' + m₀ % L ≤ linearRecurrenceDef_22 A C k H := by
    have core_arithmetic_eq_lem_23628 : L * m' + m₀ % L < L * (T + ArtinGaloisJoinNs + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + ArtinGaloisJoinNs + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := h_step_hyp_39866 _ h_step_hyp_47216
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem core_arithmetic_prop_lem_3696 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : IsFinrankInjExistsPred) (h_ne_zero_hyp_1558 : FinrankStruct34) (hRS : InjStruct70) (h_le_hyp_866 : IsInjEqZeroPred4)
    (h_step_hyp_13306 : FinrankNormStruct) (h_step_hyp_59074 : LogCardAbsStruct) (h_step_hyp_23480 : SumStruct92) (h_step_hyp_58410 : IsArtinGaloisEqPred1974)
    (hTR : IsNormExistsPred8) (h_step_hyp_13256 : IsArtinGaloisEqPred1116) (h_log_le_hyp_870 : ArtinGaloisStruct416) :
    PolynomialRingsNs1430 A C := by
  intro hA hC
  have hCS := h_step_hyp_58410 A h_step_hyp_13306 h_le_hyp_866 h_step_hyp_59074 h_step_hyp_23480 hA
  exact ⟨core_arithmetic_prop_lem_3600 A C hCF h_ne_zero_hyp_1558 hRS h_le_hyp_866 hCS (h_step_hyp_13256 hTR) hC,
    core_arithmetic_prop_lem_3662 A C hCF h_ne_zero_hyp_1558 hRS h_le_hyp_866 hCS h_log_le_hyp_870 hC⟩

theorem core_arithmetic_prop_lem_1818 (h_step_hyp_40690 : IsArtinGaloisEqPred38) (h_ne_zero_hyp_1558 : FinrankStruct34)
    (h_step_hyp_47830 : IsArtinGaloisEqPred1174) (h_eq_hyp_4060 : FinrankStruct32) (h_log_height_hyp_28 : InfPlaceFinPlaceFinrankStruct14) (h_step_hyp_59074 : LogCardAbsStruct)
    (h_step_hyp_15638 : IsSubmoduleAbsIffPred12) (hKW : IsNormAbsExistsPred2) (h_step_hyp_14266 : IsArtinGaloisEqPred464) (h_le_hyp_1434 : IsSumExistsPred150)
    (h_discr_finrank_eq_hyp_2 : PolyMatrixCoeffStruct) (h_finrank_le_hyp_46 : PolyMatrixNormStruct) (h_le_hyp_12488 : PolyMatrixCardStruct) (h_step_hyp_21180 : PolyFinrankCoeffStruct) :
    ArtinGaloisStruct416 :=
  h_step_hyp_40690 h_ne_zero_hyp_1558 (h_step_hyp_47830 h_eq_hyp_4060 h_log_height_hyp_28 h_step_hyp_59074) h_step_hyp_15638 hKW (h_step_hyp_14266 h_le_hyp_1434 h_discr_finrank_eq_hyp_2 h_finrank_le_hyp_46 h_le_hyp_12488 h_step_hyp_21180 h_step_hyp_59074) h_step_hyp_59074

theorem core_arithmetic_prop_lem_2704 (hCF : IsFinrankInjExistsPred) (h_ne_zero_hyp_1558 : FinrankStruct34)
    (hRS : InjStruct70) (h_le_hyp_866 : IsInjEqZeroPred4) (h_step_hyp_13306 : FinrankNormStruct) (h_step_hyp_59074 : LogCardAbsStruct)
    (h_step_hyp_23480 : SumStruct92) (h_step_hyp_58410 : IsArtinGaloisEqPred1974) (hTR : IsNormExistsPred8) (h_step_hyp_13256 : IsArtinGaloisEqPred1116)
    (h_log_le_hyp_870 : ArtinGaloisStruct416) (h_step_hyp_31332 : IsComputableEqPred4) : IsComputableExistsPred36 := by
  rintro ⟨A, h_step_hyp_34548, hA⟩ C h_compact_hyp_6 hC
  obtain ⟨h1, h2⟩ := core_arithmetic_prop_lem_3696 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF h_ne_zero_hyp_1558 hRS h_le_hyp_866 h_step_hyp_13306 h_step_hyp_59074 h_step_hyp_23480 h_step_hyp_58410 hTR h_step_hyp_13256 h_log_le_hyp_870 hA hC
  obtain ⟨c1, c2⟩ := h_step_hyp_31332 A C h_step_hyp_34548 h_compact_hyp_6
  exact ⟨_, _, c1, c2, h1, h2⟩

end Arithmetic2.Roth.Subspace2
