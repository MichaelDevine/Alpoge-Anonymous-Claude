module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeEqPred92
import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1500ConvexMeasureNs1880Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666

namespace Closed2
variable {T : PlacedTensorLiouville.Closed2}

theorem core_arithmetic_eq_lem_23142 {U : T.Sub Unit} (hU : T.ConvexMeasureNs26 U) {t : ℝ} (ht : 0 ≤ t) : T.tensorPower (-t) U ⊓ T.o = U := by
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

theorem convex_measure_mem_lem_102 : T.o ∈ T.C Unit := by
  simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976 (T := T) (ι := Unit))

theorem core_arithmetic_le_lem_2882 {S U n : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hU : T.ConvexMeasureNs26 U) (hn : n ∈ T.C Unit) {b N : ℝ}
    (h_le_hyp_5800 : b ≤ N) (mvpoly_poly_ideal_exists_lem_42 : n ≤ T.tensorPower (1 - b) T.o ⊔ T.tensorPower (-N) U) :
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

theorem sum_le_lem_1206 {S n : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n) {N : ℕ}
    {U : ℕ → T.Sub Unit} (hU : ∀ b, T.ConvexMeasureNs26 (U b))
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
    have hle : T.tensorPower ((m + 1 : ℕ) : ℝ) (n ⊓ T.tensorPower (-((m + 1 : ℕ) : ℝ)) S) ≤ T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U (m + 1)) :=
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

theorem sum_le_lem_122 {S n : T.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) {N : ℕ}
    (hnN : n ≤ T.tensorPower (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.ConvexMeasureNs26 (U b))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.tensorPower (1 - (b : ℝ)) T.o ⊔ T.tensorPower (-(N : ℝ)) (U b)) :
    T.convexMeasureDef_562 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b)) := by
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_3988 hS hn hnN, PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.IsArtinGaloisLtPred2]
  have hch := sum_le_lem_1206 hS (T.prop_fld_1106 Unit hn) hon hU mvpoly_poly_ideal_exists_lem_42 N le_rfl
  have hnn : ∀ b, 0 ≤ T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 S ⊓ T.coreArithmeticDef_804 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.tensorPower (-(N : ℝ)) S))]

end Closed2

section Arith
variable {A : MatrixLinearNs110}

theorem convex_measure_le_of_prime_lem_8 (P : Nat.Primes) {z : A.M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {R : ℕ} (hR : FilteredRingGrading.ConvexMeasureNs78 z R) :
    (A.pl P).T.o ≤ ((A.pl P).val_fld_6074 (z.convex_measure_eq_lem_126 R)).pt.1 ∧
    ((A.pl P).val_fld_6074 (z.convex_measure_eq_lem_126 R)).pt.1 ≤ (A.pl P).T.tensorPower (-((2 * R : ℕ) : ℝ)) (A.pl P).T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * R → ((A.pl P).val_fld_6074 (z.convex_measure_eq_lem_126 R)).pt.1 ≤
      (A.pl P).T.tensorPower (1 - (b : ℝ)) (A.pl P).T.o ⊔
        (A.pl P).T.tensorPower (-((2 * R : ℕ) : ℝ)) (A.IsPolynomialRingsExistsPred102 P ((z.convex_measure_eq_lem_126 R).step b)) := by
  have h_step_hyp_12022 : (A.pl P).T.o ∈ (A.pl P).T.C Unit := Closed2.convex_measure_mem_lem_102
  have hfin : (Set.range (z.convex_measure_eq_lem_126 R).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - R, by simp⟩
  have h_eq_hyp_2112 := (A.pl P).prop_fld_572 (z.convex_measure_eq_lem_126 R) hfin
  have h_mem_hyp_2730 : ∀ S, (A.pl P).IsPolynomialRingsExistsPred102 S ∈ (A.pl P).T.C Unit := fun S => ((A.pl P).pure S).1
  have h_le_hyp_10794 : ∀ S, (A.pl P).IsPolynomialRingsExistsPred102 S ≤ (A.pl P).T.o := fun S => by
    simpa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using ((A.pl P).pure S).2.1
  have h_supp_eq_hyp_44 : ∀ β S, (A.pl P).T.tensorPower (-β) ((A.pl P).IsPolynomialRingsExistsPred102 S) ≤ (A.pl P).T.tensorPower (-β) (A.pl P).T.o := fun β S =>
    (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (h_mem_hyp_2730 S) h_step_hyp_12022).2 (h_le_hyp_10794 S)
  have h_eq_hyp_6070 : ∀ β : ℝ, ((2 * R : ℕ) : ℝ) < β → (A.pl P).T.tensorPower (-β) ((A.pl P).IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 R).step β)) = ⊥ := by
    intro β hβ
    have : (z.convex_measure_eq_lem_126 R).step β = ⊥ := by
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, (A.pl P).matrix_eq_lem_1346, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_446]
  refine ⟨?_, ?_, ?_⟩
  · apply h_eq_hyp_2112.1
    refine ⟨0, ?_⟩
    have : (z.convex_measure_eq_lem_126 R).step 0 = ⊤ := by
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, (A.pl P).core_arithmetic_eq_lem_14748, neg_zero]
    exact PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_12022
  · apply h_eq_hyp_2112.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [h_eq_hyp_6070 β hβ]; exact bot_le
    · push_neg at hβ
      exact (h_supp_eq_hyp_44 β _).trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022)
  · intro b hb1 hb2
    rw [MatrixLinearNs110.prop_fld_2220]
    have h_det_ne_zero_hyp_60 := h_mem_hyp_2730 ((z.convex_measure_eq_lem_126 R).step b)
    apply h_eq_hyp_2112.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [h_eq_hyp_6070 β hβ]; exact bot_le
    · push_neg at hβ
      by_cases h_log_hyp_264 : β ≤ (b : ℝ) - 1
      · exact ((h_supp_eq_hyp_44 β _).trans (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022)).trans le_sup_left
      · push_neg at h_log_hyp_264
        refine le_sup_of_le_right ?_
        have core_arithmetic_exists_lem_630 : (z.convex_measure_eq_lem_126 R).step β ≤ (z.convex_measure_eq_lem_126 R).step b := by
          simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]
          rw [hzi (β - R)]
          apply z.anti
          have : ((b : ℤ) - R) ≤ ⌈β - R⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc (A.pl P).T.tensorPower (-β) ((A.pl P).IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 R).step β))
            ≤ (A.pl P).T.tensorPower (-β) ((A.pl P).IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 R).step b)) :=
              (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ (h_mem_hyp_2730 _) h_det_ne_zero_hyp_60).2 ((A.pl P).IsPolynomialRingsExistsPred102.monotone core_arithmetic_exists_lem_630)
          _ ≤ (A.pl P).T.tensorPower (-((2 * R : ℕ) : ℝ)) ((A.pl P).IsPolynomialRingsExistsPred102 ((z.convex_measure_eq_lem_126 R).step b)) :=
              PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith) h_det_ne_zero_hyp_60

theorem sum_mem_lem_1362 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem convex_measure_le_of_prime_lem_22 (hW : IsPrimeEqPred92 A) (P : Nat.Primes) (S : A.M.Sub Unit) {z : A.M.F}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    A.primePrimeDef_26 P S ((A.pl P).nu_2 z) ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.red P S)) (A.primeDef_126 P z).matrix_linear_eq_lem_3254 := by
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 hz
  set R : ℕ := ⌈(MatrixLinearNs1918 : ℝ)⌉₊ with h_eq_hyp_7114
  have h_eq_hyp_1778 : (MatrixLinearNs1918 : ℝ) ≤ R := Nat.le_ceil _
  have hR : FilteredRingGrading.ConvexMeasureNs78 z R := ⟨fun a ha => h_step_hyp_14068.low a (by linarith), fun a ha => h_step_hyp_14068.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := convex_measure_le_of_prime_lem_8 P hz hzi hR
  have hpure := A.prop_fld_224 P S
  have h_norm_lt_hyp_26 := Closed2.sum_le_lem_122 hpure.1 ((A.pl P).val_fld_6074 (z.convex_measure_eq_lem_126 R)).pt.2 h1 h2
    (U := fun b => A.IsPolynomialRingsExistsPred102 P ((z.convex_measure_eq_lem_126 R).step b)) (fun b => (A.prop_fld_224 P _).1) h3
  simp only [hW P S] at h_norm_lt_hyp_26
  have hnz := ((A.pl P).val_fld_6074 z).pt.2
  have e2 : ((A.pl P).nu_2 z).pt.1 = (A.pl P).T.tensorPower (-(-z.integrable_integral_eq_of_tendsto_lem)) ((A.pl P).val_fld_6074 z).pt.1 := by
    rw [neg_neg]; exact (A.pl P).convex_measure_eq_lem_2114 z
  have polynomial_rings_eq_lem_4406 := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7230 hpure.1 hnz (-z.integrable_integral_eq_of_tendsto_lem)
  have polynomial_rings_eq_lem_3516 := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7230 hpure.1 hnz (R : ℝ)
  rw [(A.pl P).convex_measure_eq_lem_3794 z R, polynomial_rings_eq_lem_3516] at h_norm_lt_hyp_26
  have core_arithmetic_eq_lem_22782 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by rw [A.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
  have hIS : ConvexMeasureNs2026.ConvexMeasureNs1500.ConvexMeasureNs1880 (A.primeDef_126 P z) := by
    intro a; rw [MatrixLinearNs110.convex_measure_eq_lem_2754, MatrixLinearNs110.convex_measure_eq_lem_2754, hzi a]
  have h_norm_le_hyp_36 : FilteredRingGrading.ConvexMeasureNs78 (A.primeDef_126 P z) R :=
    ⟨fun a ha => by rw [MatrixLinearNs110.convex_measure_eq_lem_2754, hR.low a ha, A.witt_subspace_eq_of_prime_lem_12 P],
     fun a ha => by rw [MatrixLinearNs110.convex_measure_eq_lem_2754, hR.high a ha, core_arithmetic_eq_lem_22782]⟩
  have hip := ConvexMeasureNs2026.ConvexMeasureNs1500.ConvexMeasureNs1880.sum_mem_lem_1380 hIS h_norm_le_hyp_36 (A.red P S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M)
      (A.red P S ⊓ A.red P ((z.convex_measure_eq_lem_126 R).step b)) =
      ∑ i ∈ Finset.range (2 * R), val (A.red P S ⊓ (A.primeDef_126 P z).step (R - i)) := by
    rw [sum_mem_lem_1362]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * R := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * R - i : ℕ) : ℝ) - R = R - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs110.convex_measure_eq_lem_2754, FilteredRingGrading.convex_measure_eq_zero_lem_412, hc]
  have h_eq_hyp_8354 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.red P S)) (A.primeDef_126 P z).matrix_linear_eq_lem_3254 =
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (A.red P S)) (A.primeDef_126 P z) + (-(A.primeDef_126 P z).integrable_integral_eq_of_tendsto_lem) * (FilteredRingGrading.propIndicator (A.red P S)).integrable_integral_eq_of_tendsto_lem :=
    FilteredRingGrading.convex_measure_eq_lem_5708 _ _ _
  have zmodDef_48 : val (A.red P S) = ConvexMeasureNs826.matrixLinearDef_900 S := by rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, A.convex_measure_eq_lem_6836]
  rw [FilteredRingGrading.convex_measure_eq_lem_3758, zmodDef_48, MatrixLinearNs110.convex_measure_eq_lem_1674] at h_eq_hyp_8354
  have h_step_hyp_44020 : A.primePrimeDef_26 P S ((A.pl P).nu_2 z) =
      (A.pl P).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 P S) ((A.pl P).val_fld_6074 z).pt.1 + -z.integrable_integral_eq_of_tendsto_lem * (A.pl P).T.artinGaloisDef_56 (A.IsPolynomialRingsExistsPred102 P S) := by
    rw [← polynomial_rings_eq_lem_4406, ← e2]; rfl
  rw [h_step_hyp_44020, h_eq_hyp_8354, hpure.2]
  rw [hpure.2] at h_norm_lt_hyp_26
  rw [zmodDef_48] at hip
  linarith

theorem convex_measure_le_lem_2774 (hW : IsPrimeEqPred92 A) (P : Nat.Primes) {y z : A.M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    (A.pl P).b y ((A.pl P).nu_2 z) ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z).matrix_linear_eq_lem_3254 := by
  have core_arithmetic_le_lem_1142 : (A.pl P).convex_measure_eq_lem_7024 ((A.pl P).nu_2 z) = 0 := ((A.pl P).abs_eq_zero_lem_218 z z).2.1
  rw [MatrixLinearNs110.integral_eq_of_prime_lem_2 P hy core_arithmetic_le_lem_1142]
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 hy
  have hR : (0 : ℝ) ≤ MatrixLinearNs1918 := MatrixLinearNs1918.2
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (A.primeDef_126 P y).step (-(MatrixLinearNs1918 : ℝ)) = ⊤ := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_2754, h_step_hyp_14068.low _ le_rfl, A.witt_subspace_eq_of_prime_lem_12 P]
  have core_arithmetic_eq_lem_22782 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by rw [A.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm
  have h_step_hyp_34514 : ∀ a > (MatrixLinearNs1918 : ℝ), (A.primeDef_126 P y).step a = ⊥ := fun a ha => by
    rw [MatrixLinearNs110.convex_measure_eq_lem_2754, h_step_hyp_14068.high a ha, core_arithmetic_eq_lem_22782]
  have h_le_hyp_10594 : mass_2 ((A.res P).M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact (A.res P).mass
  rw [FilteredRingGrading.integral_eq_lem_346 hR polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514, FilteredRingGrading.convex_measure_eq_zero_lem_532 h_le_hyp_10594, mul_zero, zero_add]
  have witt_subspace_eq_zero_lem_174 : ∀ a ∉ Set.Ioc (-(MatrixLinearNs1918 : ℝ)) MatrixLinearNs1918, A.primePrimeDef_26 P (y.step a) ((A.pl P).nu_2 z) = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [h_step_hyp_14068.low a ha]; exact MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem P core_arithmetic_le_lem_1142
    · rw [h_step_hyp_14068.high a ha]; exact MatrixLinearNs110.prime_eq_zero_lem_42 P _
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero witt_subspace_eq_zero_lem_174,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => A.primePrimeDef_26 P (y.step a) ((A.pl P).nu_2 z) :=
    FilteredRingGrading.integrable_eq_lem_136 hy (fun S => A.primePrimeDef_26 P S ((A.pl P).nu_2 z)) (MatrixLinearNs110.prime_eq_zero_lem_42 P _) (MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem P core_arithmetic_le_lem_1142)
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (FilteredRingGrading.integrable_eq_lem_222 (A.primeDef_126 P y) _ _ _) (fun a _ => ?_)
  rw [MatrixLinearNs110.convex_measure_eq_lem_2754]
  exact convex_measure_le_of_prime_lem_22 hW P _ hz hzi

theorem convex_measure_eq_zero_lem_748 {A : MatrixLinearNs110} (h : IsPrimeEqPred92 A) : ConvexMeasureNs224 A := by
  intro P y z hz hzi
  have core_arithmetic_le_lem_1142 : (A.pl P).convex_measure_eq_lem_7024 ((A.pl P).nu_2 z) = 0 := ((A.pl P).abs_eq_zero_lem_218 z z).2.1
  have h_le_hyp_10594 : mass_2 ((A.res P).M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact (A.res P).mass
  have h_le_hyp_14552 : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have hf : Continuous fun y : A.M.F => (A.pl P).b y ((A.pl P).nu_2 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist ((A.pl P).nu_2 z) Chain2.o))
      fun y y' => ?_).continuous
    have h4 := ((A.pl P).abs_eq_zero_lem_218 y y').2.2.2.2 _ Chain2.o core_arithmetic_le_lem_1142 (A.pl P).convex_measure_eq_zero_lem_570
    rw [(A.pl P).convex_measure_eq_zero_lem_268, (A.pl P).convex_measure_eq_zero_lem_268, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 h_le_hyp_14552 y y') dist_nonneg)
  have hg : Continuous fun y : A.M.F => tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 := by
    have hc : Continuous fun y : A.M.F => (A.primeDef_126 P y).matrix_linear_eq_lem_3254 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (FilteredRingGrading.abs_le_lem_1176 h_le_hyp_10594 _ _).trans (MatrixLinearNs370.convex_measure_le_lem_2554 P y y')).continuous
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126 CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
    fun_prop
  have polynomial_rings_eq_lem_148 : IsClosed {y : A.M.F | (A.pl P).b y ((A.pl P).nu_2 z) ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254} :=
    isClosed_le hf hg
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | (A.pl P).b y ((A.pl P).nu_2 z) ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254} := by
    intro y hy
    have e : tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z).matrix_linear_eq_lem_3254 := by
      rw [FilteredRingGrading.convex_measure_eq_lem_3122 h_le_hyp_10594]
      have := FilteredRingGrading.convex_measure_eq_lem_5708 (A.primeDef_126 P y) (A.primeDef_126 P z) (-(A.primeDef_126 P z).integrable_integral_eq_of_tendsto_lem)
      change _ = tensorLiouvilleDef_126 (A.primeDef_126 P y) ((A.primeDef_126 P z).convex_measure_eq_lem_126 (-(A.primeDef_126 P z).integrable_integral_eq_of_tendsto_lem))
      rw [this]; ring
    simp only [Set.mem_setOf_eq, e]
    exact convex_measure_le_lem_2774 h P hy hz hzi
  have hd : closure {y : A.M.F | (Set.range y.step).Finite} = Set.univ := FilteredRingGrading.abs_eq_lem_816.closure_eq
  exact polynomial_rings_eq_lem_148.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end Arith

end AnalyticZeroFree
