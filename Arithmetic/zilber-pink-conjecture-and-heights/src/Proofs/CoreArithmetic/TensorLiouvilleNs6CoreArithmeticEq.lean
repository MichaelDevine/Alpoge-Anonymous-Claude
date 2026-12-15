module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.CoreArithmetic.TensorLiouvilleNs6MatrixEq2466
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1500ConvexMeasureNs1880Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville CoreArithmeticNs3666
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

theorem core_arithmetic_eq_lem_23142 {T : PlacedTensorLiouville.Closed2} {U : T.Sub Unit} (hU : T.ConvexMeasureNs26 U) {t : ℝ} (ht : 0 ≤ t) :
    T.tensorPower (-t) U ⊓ T.o = U := by
  have h_step_hyp_12022 : T.o ∈ T.C Unit := by simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976 (T := T) (ι := Unit))
  have h1 : T.tensorPower (-t) (T.tensorPower t T.o) = T.o := by
    rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022, neg_add_cancel, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_12022]
  have h2 : T.tensorPower (-t) (T.tensorPower t U) = U := by
    rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hU.1, neg_add_cancel, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hU.1]
  have hp : U ⊓ T.tensorPower t T.o = T.tensorPower t U := by
    simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using hU.2.2 t ht
  calc T.tensorPower (-t) U ⊓ T.o = T.tensorPower (-t) U ⊓ T.tensorPower (-t) (T.tensorPower t T.o) := by rw [h1]
    _ = T.tensorPower (-t) (U ⊓ T.tensorPower t T.o) := (PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 _ hU.1 (T.submodule_lt_lem_10 t _ h_step_hyp_12022)).symm
    _ = U := by rw [hp, h2]

theorem convex_measure_mem_lem_102 {T : PlacedTensorLiouville.Closed2} : T.o ∈ T.C Unit := by
  simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976 (T := T) (ι := Unit))

theorem core_arithmetic_le_lem_2882 {T : PlacedTensorLiouville.Closed2} {S U n : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hU : T.ConvexMeasureNs26 U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (h_le_hyp_5800 : b ≤ N) (mvpoly_poly_ideal_exists_lem_42 : n ≤ T.tensorPower (1 - b) T.o ⊔ T.tensorPower (-N) U) :
    T.tensorPower b (n ⊓ T.tensorPower (-b) S) ≤ S ⊓ T.coreArithmeticDef_804 1 U := by
  have h_step_hyp_12022 := convex_measure_mem_lem_102 (T := T)
  have hSo : S ≤ T.o := by simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using hS.2.1
  have hmem : T.tensorPower (1 - b) T.o ⊔ T.tensorPower (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.submodule_lt_lem_10 _ _ h_step_hyp_12022) (T.submodule_lt_lem_10 _ _ hU.1)
  have e1 : T.tensorPower b (n ⊓ T.tensorPower (-b) S) = T.tensorPower b n ⊓ S := by
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 _ hn (T.submodule_lt_lem_10 _ _ hS.1), ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hS.1, add_neg_cancel,
      PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hS.1]
  have e2 : T.tensorPower b (T.tensorPower (1 - b) T.o ⊔ T.tensorPower (-N) U) = T.tensorPower 1 T.o ⊔ T.tensorPower (-(N - b)) U := by
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2176 _ (T.submodule_lt_lem_10 _ _ h_step_hyp_12022) (T.submodule_lt_lem_10 _ _ hU.1), ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022,
      ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.tensorPower b n ≤ T.tensorPower 1 T.o ⊔ T.tensorPower (-(N - b)) U := by
    rw [← e2]; exact (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 b hn hmem).2 mvpoly_poly_ideal_exists_lem_42
  have h2 : (T.tensorPower 1 T.o ⊔ T.tensorPower (-(N - b)) U) ⊓ T.o = T.tensorPower 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.polynomial_rings_le_lem_388 1 zero_le_one _ h_step_hyp_12022), core_arithmetic_eq_lem_23142 hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.tensorPower b n ⊓ S ≤ (T.tensorPower 1 T.o ⊔ T.tensorPower (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.tensorPower 1 T.o ⊔ U := h2
    _ = T.coreArithmeticDef_804 1 U := by simp [PlacedTensorLiouville.Closed2.coreArithmeticDef_804, PlacedTensorLiouville.Closed2.matrix_mem_lem_262, sup_comm]

theorem sum_le_lem_1206 {T : PlacedTensorLiouville.Closed2} {S n : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.ConvexMeasureNs26 (U b))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.tensorPower (1 - (b : ℝ)) T.o ⊔ T.tensorPower (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.tensorPower (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b))) := by
  have h_step_hyp_12022 := convex_measure_mem_lem_102 (T := T)
  have hSo : S ≤ T.o := by simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.tensorPower (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.tensorPower (-(m : ℝ)) S ≤ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S :=
      PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by push_cast; linarith) hS.1
    have a2 : T.tensorPower (-((m + 1 : ℕ) : ℝ)) S ⊓ T.tensorPower (-(m : ℝ)) T.o = T.tensorPower (-(m : ℝ)) S := by
      have : T.tensorPower (-((m + 1 : ℕ) : ℝ)) S = T.tensorPower (-(m : ℝ)) (T.tensorPower (-1) S) := by
        rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 _ (T.submodule_lt_lem_10 _ _ hS.1) h_step_hyp_12022, core_arithmetic_eq_lem_23142 hS zero_le_one]
    have h_step_hyp_35970 : (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.tensorPower (-(m : ℝ)) S) =
        (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.tensorPower (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.submodule_lt_lem_10 _ _ hS.1)
    have hle : T.tensorPower ((m + 1 : ℕ) : ℝ) (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U (m + 1)) :=
      (core_arithmetic_le_lem_2882 hS (hU _) hn (by exact_mod_cast hm) (mvpoly_poly_ideal_exists_lem_42 (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [PlacedTensorLiouville.Closed2.coreArithmeticDef_804]; exact le_sup_left))
    have hwo : T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
      exact inf_le_left.trans (sup_le hSo (by simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using T.polynomial_rings_le_lem_388 1 zero_le_one _ h_step_hyp_12022))
    have hfin := PlacedTensorLiouville.ConvexMeasureNs56.core_arithmetic_ne_lem_116 hwo zero_le_one
    have core_arithmetic_exists_lem_630 : T.rel (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.tensorPower (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U (m + 1)))) := by
      rw [CoreArithmeticNs3730.matrix_linear_le_lem_34 _ h_step_hyp_35970, ← PlacedTensorLiouville.Closed2.convex_measure_eq_lem_4098 ((m + 1 : ℕ) : ℝ) hXC (T.submodule_lt_lem_10 _ _ h_step_hyp_12022),
        ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, PlacedTensorLiouville.Closed2.artinGaloisDef_56, ENNReal.ofReal_toReal hfin]
      simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using CoreArithmeticNs3730.convex_measure_le_lem_2076 _ hle (T.tensorPower 1 T.o)
    calc T.rel (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.tensorPower (-(m : ℝ)) S) +
            T.rel (n ⊓ T.tensorPower (-(m : ℝ)) S) S := CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
      _ ≤ ENNReal.ofReal (T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b))) :=
          add_le_add core_arithmetic_exists_lem_630 (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem sum_le_lem_122 {T : PlacedTensorLiouville.Closed2} {S n : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.tensorPower (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.ConvexMeasureNs26 (U b))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.tensorPower (1 - (b : ℝ)) T.o ⊔ T.tensorPower (-(N : ℝ)) (U b)) :
    T.convexMeasureDef_562 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b)) := by
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_3988 hS hn hnN, PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.IsArtinGaloisLtPred2]
  have hch := sum_le_lem_1206 hS (T.prop_fld_1106 Unit hn) hon hU mvpoly_poly_ideal_exists_lem_42 N le_rfl
  have hnn : ∀ b, 0 ≤ T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.tensorPower (-(N : ℝ)) S))]

theorem core_arithmetic_le_lem_2480 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : PlacedTensorLiouville.Place 𝔏) {z : FilteredRingGrading 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : FilteredRingGrading.ConvexMeasureNs78 z N) :
    v.T.o ≤ (v.val_fld_6074 (z.convex_measure_eq_lem_126 N)).pt.1 ∧
    (v.val_fld_6074 (z.convex_measure_eq_lem_126 N)).pt.1 ≤ v.T.tensorPower (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.val_fld_6074 (z.convex_measure_eq_lem_126 N)).pt.1 ≤
      v.T.tensorPower (1 - (b : ℝ)) v.T.o ⊔ v.T.tensorPower (-((2 * N : ℕ) : ℝ)) (v.IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 N).step b)) := by
  have h_step_hyp_12022 : v.T.o ∈ v.T.C Unit := convex_measure_mem_lem_102
  have hfin : (Set.range (z.convex_measure_eq_lem_126 N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have h_eq_hyp_2112 := v.prop_fld_572 (z.convex_measure_eq_lem_126 N) hfin
  have h_mem_hyp_2730 : ∀ S, v.IsPolynomialRingsExistsPred102 S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h_le_hyp_10794 : ∀ S, v.IsPolynomialRingsExistsPred102 S ≤ v.T.o := fun S => by
    simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using (v.pure S).2.1
  have h_supp_eq_hyp_44 : ∀ β S, v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 S) ≤ v.T.tensorPower (-β) v.T.o := fun β S =>
    (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (h_mem_hyp_2730 S) h_step_hyp_12022).2 (h_le_hyp_10794 S)
  have h_eq_hyp_6070 : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 N).step β)) = ⊥ := by
    intro β hβ
    have : (z.convex_measure_eq_lem_126 N).step β = ⊥ := by
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.matrix_eq_lem_1346, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_446]
  refine ⟨?_, ?_, ?_⟩
  · apply h_eq_hyp_2112.1
    refine ⟨0, ?_⟩
    have : (z.convex_measure_eq_lem_126 N).step 0 = ⊤ := by
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.core_arithmetic_eq_lem_14748, neg_zero]
    exact PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_12022
  · apply h_eq_hyp_2112.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_eq_hyp_6070 β hβ]; exact bot_le
    · push Not at hβ
      exact (h_supp_eq_hyp_44 β _).trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022)
  · intro b hb1 hb2
    have h_det_ne_zero_hyp_60 := h_mem_hyp_2730 ((z.convex_measure_eq_lem_126 N).step b)
    apply h_eq_hyp_2112.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_eq_hyp_6070 β hβ]; exact bot_le
    · push Not at hβ
      by_cases h_log_hyp_264 : β ≤ (b : ℝ) - 1
      · exact ((h_supp_eq_hyp_44 β _).trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022)).trans le_sup_left
      · push Not at h_log_hyp_264
        refine le_sup_of_le_right ?_
        have core_arithmetic_exists_lem_630 : (z.convex_measure_eq_lem_126 N).step β ≤ (z.convex_measure_eq_lem_126 N).step b := by
          simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 N).step β))
            ≤ v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 N).step b)) :=
              (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (h_mem_hyp_2730 _) h_det_ne_zero_hyp_60).2 (v.IsPolynomialRingsExistsPred102.monotone core_arithmetic_exists_lem_630)
          _ ≤ v.T.tensorPower (-((2 * N : ℕ) : ℝ)) (v.IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 N).step b)) :=
              PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_det_ne_zero_hyp_60

theorem sum_mem_lem_1362 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem core_arithmetic_le_lem_6632 (Z : CoreArithmeticNs2216 B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 S) (B.norm_iff_lem.nu_2 z).pt.1 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (Z.red S)) (Z.primeDef_126 z).matrix_linear_eq_lem_3254 := by
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 hz
  set N : ℕ := ⌈(MatrixLinearNs1918 : ℝ)⌉₊ with h_step_hyp_57466
  have h_eq_hyp_1778 : (MatrixLinearNs1918 : ℝ) ≤ N := Nat.le_ceil _
  have hR : FilteredRingGrading.ConvexMeasureNs78 z N := ⟨fun a ha => h_step_hyp_14068.low a (by linarith), fun a ha => h_step_hyp_14068.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := core_arithmetic_le_lem_2480 B.norm_iff_lem hz hzi hR
  have hpure := B.prop_fld_224 S
  have h_norm_lt_hyp_26 := sum_le_lem_122 hpure.1 (B.norm_iff_lem.val_fld_6074 (z.convex_measure_eq_lem_126 N)).pt.2 h1 h2
    (U := fun b => B.IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 N).step b)) (fun b => (B.prop_fld_224 _).1) h3
  simp only [core_arithmetic_eq_lem_12926 Z] at h_norm_lt_hyp_26
  have hnz : (B.norm_iff_lem.val_fld_6074 z).pt.1 ∈ B.T.L Unit := (B.norm_iff_lem.val_fld_6074 z).pt.2
  have e2 : (B.norm_iff_lem.nu_2 z).pt.1 = B.T.tensorPower (-(-z.integrable_integral_eq_of_tendsto_lem)) (B.norm_iff_lem.val_fld_6074 z).pt.1 := by
    rw [neg_neg]; exact B.norm_iff_lem.convex_measure_eq_lem_2114 z
  have hna : (B.norm_iff_lem.val_fld_6074 (z.convex_measure_eq_lem_126 N)).pt.1 = B.T.tensorPower (-(N : ℝ)) (B.norm_iff_lem.val_fld_6074 z).pt.1 :=
    B.norm_iff_lem.convex_measure_eq_lem_3794 z N
  have polynomial_rings_eq_lem_4406 := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7230 hpure.1 hnz (-z.integrable_integral_eq_of_tendsto_lem)
  have polynomial_rings_eq_lem_3516 := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7230 hpure.1 hnz (N : ℝ)
  rw [hna, polynomial_rings_eq_lem_3516] at h_norm_lt_hyp_26
  have core_arithmetic_eq_lem_22782 : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
  have hIS : ConvexMeasureNs2026.ConvexMeasureNs1500.ConvexMeasureNs1880 (Z.primeDef_126 z) := by
    intro a; rw [CoreArithmeticNs2216.convex_measure_eq_lem_2754, CoreArithmeticNs2216.convex_measure_eq_lem_2754, hzi a]
  have h_norm_le_hyp_36 : FilteredRingGrading.ConvexMeasureNs78 (Z.primeDef_126 z) N :=
    ⟨fun a ha => by rw [CoreArithmeticNs2216.convex_measure_eq_lem_2754, hR.low a ha, Z.witt_subspace_eq_lem_2762],
     fun a ha => by rw [CoreArithmeticNs2216.convex_measure_eq_lem_2754, hR.high a ha, core_arithmetic_eq_lem_22782]⟩
  have hip := ConvexMeasureNs2026.ConvexMeasureNs1500.ConvexMeasureNs1880.sum_mem_lem_1380 hIS h_norm_le_hyp_36 (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), ConvexMeasureNs826.matrixLinearDef_900 (M := R)
      (Z.red S ⊓ Z.red ((z.convex_measure_eq_lem_126 N).step b)) =
      ∑ i ∈ Finset.range (2 * N), PlacedTensorLiouville.val (Z.red S ⊓ (Z.primeDef_126 z).step (N - i)) := by
    rw [sum_mem_lem_1362]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, CoreArithmeticNs2216.convex_measure_eq_lem_2754, FilteredRingGrading.convex_measure_eq_zero_lem_412, hc]
  have h_eq_hyp_8354 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (Z.red S)) (Z.primeDef_126 z).matrix_linear_eq_lem_3254 =
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (Z.red S)) (Z.primeDef_126 z) + (-(Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem) * (FilteredRingGrading.propIndicator (Z.red S)).integrable_integral_eq_of_tendsto_lem :=
    FilteredRingGrading.convex_measure_eq_lem_5708 _ _ _
  have zmodDef_48 : PlacedTensorLiouville.val (Z.red S) = ConvexMeasureNs826.matrixLinearDef_900 S := by rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, Z.convex_measure_eq_lem_6836]
  rw [FilteredRingGrading.convex_measure_eq_lem_3758, zmodDef_48, (Z.convex_measure_eq_lem_1674 z).1] at h_eq_hyp_8354
  have h_step_hyp_44020 : B.T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 S) (B.norm_iff_lem.nu_2 z).pt.1 =
      B.T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 S) (B.norm_iff_lem.val_fld_6074 z).pt.1 + -z.integrable_integral_eq_of_tendsto_lem * B.T.artinGaloisDef_56 (B.IsPolynomialRingsExistsPred102 S) := by
    rw [e2]; exact polynomial_rings_eq_lem_4406
  rw [h_step_hyp_44020, h_eq_hyp_8354, hpure.2]
  rw [hpure.2] at h_norm_lt_hyp_26
  rw [zmodDef_48] at hip
  linarith

end AnalyticZeroFree.Field.TensorLiouvilleNs6
