import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CMatrixLinearIff
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1172.C
open IntermediateField Set
open UniformBounds (ArtinGaloisNs1316 ArtinGaloisNs1958 MatrixLinearNs556 MatrixLinearRingNs4 MatrixLinearNs1134 ht artin_galois_le_lem_100 val_le_lem_190 val_le_lem_114)
open UniformPoints2.C (submoduleAbsDef_18 IsNcardAbsEqZeroPred matrixLinearDef_666 coreArithmeticDef_2492)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open Fintype (card)
open scoped Classical

theorem artin_galois_exists_lem (IsCoreArithmeticExistsPred526 : UniformPoints2.C.IsValExistsPred30) (matrix_linear_exists_lem_146 : UniformPoints2.C.ValStruct58) (ext : UniformPoints2.C.IsMatrixExistsPred210) (artin_galois_eq_lem_6632 : UniformPoints2.C.CoreArithmeticNs2176) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformPoints2.C.IsPolynomialRingsExistsPred := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 _ Θ b w polynomial_rings_lt_lem_158 matrixMatrixDef_222 cs h_ne_zero_hyp_1596 kl tb
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, μ1, μ2, h_eq_hyp_5406⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → ArtinGaloisNs1958 D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ ArtinGaloisNs1958 D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if ArtinGaloisNs1958 D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [matrix_det_eq_lem_54 polynomial_rings_iff_lem_218, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ submoduleAbsDef_18 D μ w := fun o => (((matrix_linear_iff_lem_1256 k K fg σ z D polynomial_rings_iff_lem_218).1 μ w).1 _).2 fun O IsConvexMeasureLePred102 π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : ArtinGaloisNs1958 D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact matrix_linear_prop_lem_1660 un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [h_eq_hyp_5406 O q q']
        exact kl o O IsConvexMeasureLePred102 π un
    · rw [μ1 O q, ceilDiv_zero]
      exact matrix_linear_prop_lem_1660 un (kl o O IsConvexMeasureLePred102 π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have matrix_linear_eq_lem_4104 : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 MatrixLinearNs352 using surj_exists_lem_6 σ val_abs_ne_zero_lem_4 fg
  obtain ⟨O, u, i, A, m, t₀, m0, h_step_hyp_22642, nb, combinatoricsGraphDef_604, hμ, h_step_hyp_4318, witt_subspace_prop_lem_328⟩ := IsCoreArithmeticExistsPred526 k K fg σ z D polynomial_rings_iff_lem_218 (Option σ) b μ w w (card σ + 1) T artin_galois_mem_lem_526 (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact core_arithmetic_ne_zero_lem_264 O q
      · rw [if_neg q]; exact μ1 O q) ⟨polynomial_rings_lt_lem_158, _, b none * Θ ^ w, tb, mul_ne_zero matrix_linear_eq_lem_4104 (pow_ne_zero _ h_ne_zero_hyp_1596), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ matrix_linear_eq_lem_4104]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨val_iff_lem_160, un, ⟨core_arithmetic_mem_lem_1174, E, artinGaloisDef_1418, _⟩, LinearRecurrenceNs164, _⟩ := nb
  obtain ⟨ConvexMeasureNs1902, ch⟩ := polynomial_rings_prop_of_matrix_det_lem_6 matrixLinearDef_1116 polynomial_rings_iff_lem_218 artinGaloisDef_1418
  obtain ⟨IsConvexMeasureLePred102, artinGaloisDef_1218, -, -, -, q⟩ := val_abs_ne_zero_lem_4 k K fg σ O u i val_iff_lem_160
  obtain ⟨S, _, _, φ, sj, lo, IsAbelianHeightsLePred24, top⟩ := MatrixLinearNs352 O u i val_iff_lem_160
  obtain ⟨IsCoreArithmeticEqPred1338, coeffSumDef_6⟩ := q S φ (fun j => φ ⟨u j, artinGaloisDef_1218 j⟩) sj lo IsAbelianHeightsLePred24 fun j => ⟨artinGaloisDef_1218 j, rfl⟩
  obtain ⟨Δ, h_finite_hyp_72, -⟩ := (matrixLinearDef_1116 k S IsCoreArithmeticEqPred1338 _ _ coeffSumDef_6).1
  obtain ⟨t, gt, v1⟩ : ∃ t, MatrixLinearNs556 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / IsDerivExistsPred14 D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (h_step_hyp_4318 U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, witt_subspace_prop_lem_328, map_pow, div_self (pow_pos (matrix_linear_iff_lem_1166 ConvexMeasureNs1902) m).ne']⟩
  have core_arithmetic_le_lem_4728 : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ U)
  have ga : ∀ o : Option A, MatrixLinearNs556 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (core_arithmetic_le_lem_4728 U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (artin_galois_le_lem_100 _ U)
      | some a => exact val_le_lem_190 (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (val_le_lem_114 _ U).ne']
  choose r1 r2 matrix_linear_le_lem_238 using fun o => matrix_linear_exists_lem_146 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo IsAbelianHeightsLePred24 artinGaloisDef_1418 val_iff_lem_160 un (fun j => ⟨artinGaloisDef_1218 j, rfl⟩) h_finite_hyp_72 A μ _ m m0 nb artin_galois_mem_lem_526 hμ (ga o)
  obtain ⟨ν, h_lt_hyp_206, val_fld_3136, h_eq_hyp_9326⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have h_ne_hyp_244 : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (val_fld_3136 U x).ge) fun x => (h_eq_hyp_9326 U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((matrix_linear_iff_lem_1256 k K fg σ u E artinGaloisDef_1418).1 ν m).1 g)
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, -⟩ := matrix_linear_lt_lem_72 m0
  obtain ⟨combinatoricsGraphDef_634, -, combinatoricsGraphDef_290, -⟩ := matrix_linear_lt_lem_72 m.succ_pos
  have mvpolyPolySuppDef_90 : ∀ o : Option A, MatrixLinearNs556 E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (core_arithmetic_le_lem_4728 U)
    by_cases x : μ U = 1
    · rwa [val_fld_3136 U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [h_lt_hyp_206, ← h_step_hyp_22642]
      · rw [h_eq_hyp_9326 U y x, c2, ← matrix_linear_eq_lem_12938]
        exact (r1 o U y d).1 π p
  have g1 : MatrixLinearNs556 E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, artinGaloisDef_1218, ?_⟩
      rw [h_lt_hyp_206, ceilDiv_zero, Nat.sub_zero, matrix_det_eq_lem_54 artinGaloisDef_1418, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [val_fld_3136 U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [h_eq_hyp_9326 U y x, combinatoricsGraphDef_290]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (mvpolyPolySuppDef_90 none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact matrix_linear_prop_lem_1660 p this l.2
    · exact matrix_linear_prop_lem_1660 p (core_arithmetic_prop_lem_1306 matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 artinGaloisDef_1418 core_arithmetic_mem_lem_1174 i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have h_ne_zero_hyp_1158 : β none ≠ 0 := (eβ none).trans_ne ((val_iff_lem_428 lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have h_le_hyp_11092 : ∀ o, β o ∈ matrixLinearDef_666 φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (mvpolyPolySuppDef_90 o), rfl⟩, (eβ o).symm⟩
  have h_le_hyp_1686 : β none ∈ matrixLinearDef_666 φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have h_card_le_hyp_254 : ∀ o, UniformBounds.IsPolynomialRingsEqPred564 Δ m (β o) := fun o => (eβ o).symm ▸ matrix_linear_le_lem_238 o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, combinatoricsGraphDef_604 ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq h_ne_zero_hyp_1158 ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := matrix_linear_iff_lem_1256 k S IsCoreArithmeticEqPred1338 _ _ Δ h_finite_hyp_72
  obtain ⟨f1, f2⟩ := linear_recurrence_eq_lem_500 _ β m m0
  obtain ⟨n, matrix_linear_le_lem_1332, n0, y, g, ty, matrixLinearDef_936, hg⟩ := hp k S IsCoreArithmeticEqPred1338 _ _ Δ h_finite_hyp_72 (coreArithmeticDef_2492 Δ m β) m matrixMatrixDef_222 False.elim (val_exists_lem_152 cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((linear_recurrence_eq_lem_486 _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 h_card_le_hyp_254 none, h_ne_zero_hyp_1158⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (submoduleAbsDef_18 Δ (coreArithmeticDef_2492 Δ m β) m) (range_subset_iff.2 (f2 h_card_le_hyp_254))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo IsAbelianHeightsLePred24 artinGaloisDef_1418 val_iff_lem_160 un (fun j => ⟨artinGaloisDef_1218 j, rfl⟩) h_finite_hyp_72 ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 matrixMatrixDef_222 h_lt_hyp_206
    (fun e => h_ne_zero_hyp_1158 (congrFun e none)) (fun o => ⟨h_le_hyp_11092 o, h_card_le_hyp_254 o⟩) (gen _ subset_rfl) ⟨_, h_ne_zero_hyp_1158, h_le_hyp_1686⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := artin_galois_eq_lem_6632 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo IsAbelianHeightsLePred24 artinGaloisDef_1418 val_iff_lem_160 un (fun j => ⟨artinGaloisDef_1218 j, rfl⟩) h_finite_hyp_72 ν y g c a m n n0 matrixMatrixDef_222 h_lt_hyp_206 h_ne_hyp_244 ty matrixLinearDef_936 c0
    (fun j l => ⟨_, h_ne_zero_hyp_1158, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ h_le_hyp_11092 none) fun e => e ▸ h_le_hyp_1686⟩) fun J p q => hc J _ (submodule_le_lem_24 g y J p q)
  rw [val_exists_lem_152 cs i] at hh
  obtain ⟨N, coreArithmeticDef_782⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [coreArithmeticDef_782] at hh
  have MatrixLinearNs996 : 0 < N := coreArithmeticDef_782 ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), MatrixLinearNs556 E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x CoreArithmeticNs3954 G2 ArtinGaloisNs2546 using this
  have x1 : φ (x i) = h := by rw [ArtinGaloisNs2546, dif_pos rfl, mul_one]
  have core_arithmetic_le_lem_5742 := (val_iff_lem_428 lo _).1 (x1.trans_ne h0)
  have core_arithmetic_exists_lem_50 : (u i * (Θ / IsDerivExistsPred14 D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero h_ne_zero_hyp_1596 ConvexMeasureNs1902))
  have fa : ∀ j U, MatrixLinearRingNs4 k U → ∀ π, MatrixLinearNs1134 U π → ArtinGaloisNs1958 D U N (x j / (u i * (Θ / IsDerivExistsPred14 D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert CoreArithmeticNs3954 j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, MatrixLinearNs996, by rw [← coreArithmeticDef_782]; nlinarith, fun j => x j / (u i * (Θ / IsDerivExistsPred14 D u)) ^ N, matrix_linear_prop_of_val_lem_22 polynomial_rings_iff_lem_218.tb lo IsAbelianHeightsLePred24 (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (core_arithmetic_ne_zero_lem_264 O q).1.ne' h_step_hyp_22642
    have := ((val_exists_lem_172 k K fg σ u E artinGaloisDef_1418 O IsConvexMeasureLePred102).2.1 u i _ _ _ val_iff_lem_160 un).1 ((ch O _ _ _).1 (matrixDef_8 un ((matrix_linear_lt_lem_72 polynomial_rings_lt_lem_158).2.2.2 w polynomial_rings_lt_lem_158) (kl o O IsConvexMeasureLePred102 _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [matrix_det_eq_lem_54 artinGaloisDef_1418, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, core_arithmetic_le_lem_5742, one_lt_div₀ (matrix_linear_iff_lem_1166 core_arithmetic_exists_lem_50), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) MatrixLinearNs996.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at core_arithmetic_le_lem_5742
    have e : x j / (u i * (Θ / IsDerivExistsPred14 D u)) ^ N / (x i / (u i * (Θ / IsDerivExistsPred14 D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ core_arithmetic_exists_lem_50 _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, core_arithmetic_le_lem_5742, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := ArtinGaloisNs2546 j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact matrix_linear_prop_lem_1660 p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := deriv_norm_eventually_lem d.1
    have := fa j U d π p
    rwa [val_fld_3136 U (μ2 U q (matrixDef_8 p ((matrix_linear_lt_lem_72 MatrixLinearNs996).2.2.2 _ (h_ne_hyp_244 U fun e => (core_arithmetic_ne_zero_lem_264 U q).1.ne' (e ▸ h_step_hyp_22642))) this l)), (matrix_linear_lt_lem_72 MatrixLinearNs996).1, Nat.sub_self, pow_zero, mul_one] at this
end UniformPoints2.ArtinGaloisNs1172.C
