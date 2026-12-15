import Proofs.AbelianHeights.CoreArithmeticNs2522CombinatoricsGraphEq
import Proofs.ArtinGalois.CoreArithmeticNs2522SizeCoreArithmeticModel
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix264Part2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs414Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart34
import Proofs.TensorLiouville.CoreArithmeticNs2522TensorLiouvilleEq

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open Matrix Module NumberField IntermediateField

private theorem artin_galois_exists_of_matrix_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, CoreArithmeticNs2872 j E t := by
  obtain ⟨s, hs⟩ : (matrixMatrixDef_220 j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (matrixMatrixDef_10 E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (matrixMatrixDef_10 E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem artin_galois_prop_of_discr_finrank_lem {K : schemesCurvesDef_174} [NumberField K] (A : SchemesCurvesStruct128 K) : IsArtinGaloisExistsPred398 A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (core_arithmetic_eq_lem_4054 K A).1
  obtain ⟨Ω, fac, -⟩ :=
    abelian_heights_exists_of_discr_finrank_lem_2 (finrank ℚ K + schemesCurvesDef_674 A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.val_fld_6328
  obtain ⟨j, convex_measure_exists_lem_240, pr⟩ := matrix_linear_exists_of_matrix_lem_58 fac.1
  obtain ⟨t, span⟩ := artin_galois_exists_of_matrix_lem_6 j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * schemesCurvesDef_674 A) ⊕ Fin (8 * schemesCurvesDef_674 A))))
  obtain ⟨H, -, f⟩ := MatrixCardStruct
  obtain ⟨I, -, i⟩ := matrix_linear_eq_lem_11576 MatrixCardStruct10
  obtain ⟨χ, hχ⟩ := (matrix_linear_eq_lem_10028 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ CoreArithmeticNs522 F.complex d := ⟨_, Nat.factorial_pos _,
    MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40 fac F.val_fld_1082 F.kernel convex_measure_exists_lem_240 (MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, MatrixLinearNs780 F.complex E k := ⟨_, by positivity,
    CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem (fac.matrix_linear_prop_of_matrix_lem_76 convex_measure_exists_lem_240 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.val_fld_1082 F.kernel⟩
  obtain ⟨E', h_exp_le_hyp_114, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (ConvexMeasureNs60 (schemesCurvesDef_674 A))) le_add_self
    (dual.polynomial_rings_eq_lem_88 (Nat.dvd_factorial d₀ (by omega))) (hE.polynomial_rings_eq_lem_88 (Nat.dvd_factorial k₀ (by omega)))
    (matrix_linear_eq_lem_11408 K A e _ F χ hχ E _ hE) fun s a ha => (core_arithmetic_eq_lem_21912 K A A e _ F F a ha).1 s
  exact ⟨_, F.core_arithmetic_prop_lem_2340 hχ h_exp_le_hyp_114 (Nat.factorial_ne_zero _) inv⟩

private theorem computable_sum_mem_lem_16 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338
    (LinearRecurrenceNatNs4.computable_eq_lem_790 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_prop_lem_94 {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (artinGaloisDef_1416 M C) := by
  have p : Computable coreArithmeticDef_1242 := by
    unfold coreArithmeticDef_1242
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable ArtinGaloisNs2628.IsFinrankNeZeroPred := by
    unfold ArtinGaloisNs2628.IsFinrankNeZeroPred
    fun_prop
  have D := d.comp (LinearRecurrenceNatNs4.computable_eq_lem_1048 p (computable_sum_mem_lem_16 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    LinearRecurrenceNatNs4.computable_eq_lem_512 (hM.comp .snd) .snd
  exact LinearRecurrenceNatNs4.computable_eq_lem_1048 D (computable_sum_mem_lem_16 n (LinearRecurrenceNatNs4.computable_eq_lem_1048
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_1212 q q)
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 q q))
    (computable_sum_mem_lem_16 (LinearRecurrenceNatNs4.computable_eq_lem_1048 (D.comp .fst) (.const 1))
      (hC.comp (LinearRecurrenceNatNs4.computable_eq_lem_90 .fst) .snd).to₂)).to₂)

end CoreArithmeticNs2522
