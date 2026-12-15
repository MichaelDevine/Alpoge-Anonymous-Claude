import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField
open scoped NNReal

theorem matrix_linear_le_lem_1208 {g k n s h m matrixLinearDef_800 : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : matrixLinearDef_800 ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * matrixLinearDef_800 / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have matrixLinearDef_936 : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * matrixLinearDef_800 / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) matrixLinearDef_936 (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ matrixLinearDef_936]; linarith
  have matrix_linear_eq_lem_9940 : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * matrixLinearDef_800 / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have matrix_linear_eq_lem_662 : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have matrix_linear_eq_lem_8308 : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm matrixLinearDef_936.le
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 hk
    nlinarith
  exact le_of_mul_le_mul_right matrix_linear_eq_lem_8308 (by linarith)

theorem matrix_linear_lt_of_submodule_lem_4 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 v core_arithmetic_eq_lem_15176
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem matrix_linear_eq_lem_11690 : IsArtinGaloisEqPred580 := by
  intro cl al bu core_arithmetic_eq_lem_16174 co two twist choose cut conj logSuppCoeffDef diag dual h_step_hyp_32916 L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, h_eq_hyp_6104⟩ := core_arithmetic_eq_lem_16174 L Ω F t hb h2 C
  obtain ⟨h_step_hyp_52034, h1, coeff_ne_zero_of_val_lem⟩ := choose L Ω t hb C.N
  obtain ⟨σ, h_cont_hyp_126, hm⟩ := coeff_ne_zero_of_val_lem fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', h_step_hyp_57022, deriv_coeff_nat_deg_le_lem_6⟩ := h_step_hyp_32916 L Ω F t hb h2 C σ F' j h_cont_hyp_126 hj
  obtain ⟨e, coreArithmeticDef_1336, core_arithmetic_eq_lem_4516, hef, artin_galois_eq_lem_7246⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have artin_galois_le_lem_818 := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (artin_galois_eq_lem_7246 (Pi.single i 1)).1
  have T := (h_step_hyp_57022 2 le_rfl r e coreArithmeticDef_1336 heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := artin_galois_eq_lem_7246 c
    exact (matrix_linear_ne_zero_lem_334 i ▸ hint b i _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182).trans ((hb2 2 le_rfl).2.2.2.1 b _ witt_subspace_eq_lem_336).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with h_step_hyp_8568
  have h_le_hyp_13486 := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have h_prod_le_hyp_10 : D ≤ both Ω j.toAddEquiv e := by
    rw [h_step_hyp_8568, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have h_eq_hyp_8248 := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (logSuppCoeffDef L Ω t hb C.N σ F F' r _ _ _ e T).1 h_prod_le_hyp_10
  have h_le_hyp_5952 : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') coreArithmeticDef_1336
    rw [h_step_hyp_8568, finrank_span_eq_card this, Fintype.card_fin]
  set g := genus Ω F with h_step_hyp_50890
  have h_eq_hyp_9244 : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have matrixLinearDef_936 : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, h_deg_eq_hyp_4⟩ := (cut L Ω t hb _ _ D h_eq_hyp_8248).1 (200 * (2 * 10 ^ 18 * C.N.matrix_linear_eq_of_ideal_lem + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have h_finrank_le_hyp_130 : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one matrixLinearDef_936]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [h_le_hyp_5952, div_mul_eq_mul_div, div_le_iff₀ matrixLinearDef_936] at hc
    rw [← core_arithmetic_eq_lem_4516] at hV
    have e2 : (2 * 10 ^ 18 * C.N.matrix_linear_eq_of_ideal_lem + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.matrix_linear_eq_of_ideal_lem + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) matrixLinearDef_936.le))
    have matrix_linear_eq_lem_9940 := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have matrix_eq_zero_lem_168 : ConvexMeasureIndexNs2 C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, h_le_hyp_2026, hc'⟩ := h_cont_hyp_126
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c h_le_hyp_2026)
      simp [hj]
    · rw [h_step_hyp_8568, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 coreArithmeticDef_1336 c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 h_le_hyp_13486 c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U matrix_eq_zero_lem_168 (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, matrix_eq_lem_1888, hff, hle, hN⟩ := deriv_coeff_nat_deg_le_lem_6 r e U _ coreArithmeticDef_1336 heR hef (hU.trans h_prod_le_hyp_10) h_deg_eq_hyp_4 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at matrix_eq_lem_1888 hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (h_step_hyp_57022 200 (by norm_num) s f hfi (fun i => matrix_eq_lem_1888 ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := logSuppCoeffDef L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, h_eq_hyp_4374, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.matrixLinearDef_800 / (2 * g - 2)) fun v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 => by
    rw [matrix_eq_lem_1888] at core_arithmetic_eq_lem_15176
    have dl := al.degree L Ω t hb F F F
    have m1 : submoduleDef_186 (C.hat 200) v ≤ submoduleDef_186 (C.ν 200) v := artin_galois_le_lem_818.val_fld_2324.mono artin_galois_le_lem_818.both (dl.line _ _ v h_eq_hyp_4374 core_arithmetic_eq_lem_15176 abs_sum_le_lem_246).1
      (dl.line _ _ v hν core_arithmetic_eq_lem_15176 abs_sum_le_lem_246).1 fun b => log_sum_prod_ne_zero_lem (matrix_linear_lt_of_submodule_lem_4 (hν.1 b) core_arithmetic_eq_lem_15176 abs_sum_le_lem_246) (hcmp b v core_arithmetic_eq_lem_15176).1
    have log_sum_prod_exists_lem := h_eq_hyp_6104 200 (by norm_num) v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    rw [le_div_iff₀ g1]
    push_cast at log_sum_prod_exists_lem
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).deg_ne_lem = 200 * (2 * g - 2) := by rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, cl.val_fld_2456]
    have e2 := cl.val_fld_3828 Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have matrix_linear_eq_lem_9940 : finrank Ω (C.X.R 200 0) = s := by rw [← matrix_eq_lem_1888, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (matrixDef_200 Ω ((200 : ℤ) • C.X.K + 0)) = s from matrix_linear_eq_lem_9940] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 C.N σ) := artin_galois_le_lem_818.val_fld_2324.nonneg _ (h_step_hyp_52034 σ h_cont_hyp_126) fun b => by
    unfold IsMatrixLinearMemPred78
    split_ifs
    exacts [(artin_galois_le_lem_818.deriv_norm_eventually_lem C.N b).1.le, le_rfl]
  have fin := matrix_linear_le_lem_1208 (n := finrank Ω J) (s := s) h_eq_hyp_9244 (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end Arithmetic2.CoreArithmeticNs3662.Pair
