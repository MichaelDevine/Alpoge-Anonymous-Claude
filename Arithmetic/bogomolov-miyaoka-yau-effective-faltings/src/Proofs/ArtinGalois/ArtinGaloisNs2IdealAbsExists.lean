import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs6

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem ideal_abs_exists_lem_14 {k K : Type} [Field k] [Field K] [Algebra k K] (x : Place k K) : x.nat_deg_exists_lem (0 : K) = 0 := by
  unfold Place.nat_deg_exists_lem
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold Place.IsIdealAbsExistsPred6
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem artin_galois_mem_lem_918 (x : Place Ω F) {a : F} (ha : a ∈ x.R) : x.suppSumProdDef 0 a := by
  right
  unfold Place.nat_deg_exists_lem
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem artin_galois_le_lem_1368 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.CoreArithmeticNs16 β := by
  have core_arithmetic_eq_lem_15176 : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : Place Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => artin_galois_mem_lem_918 x (hR x), core_arithmetic_eq_lem_15176 _, core_arithmetic_eq_lem_15176 _⟩

theorem ncard_norm_sum_le_lem {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem artin_galois_eq_lem_1302 {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b M) (β : S.CoreArithmeticNs3758) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.core_arithmetic_eq_zero_lem_196 β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, ideal_abs_exists_lem_14] at h1
  exact absurd h1 zero_ne_one

theorem artin_galois_eq_lem_6090 {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b M) {β : S.CoreArithmeticNs3758}
    (hβ : β ∈ S.convexMeasureDef_14) : M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, artin_galois_eq_lem_1302 hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem val_eq_lem_172 (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem artin_galois_eq_lem_6396 {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b M) {β : S.CoreArithmeticNs3758}
    (hβ : β ∈ S.convexMeasureDef_14) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.matrix_linear_eq_lem_3368 β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.matrix_linear_eq_lem_3368 β)) < M.v β.1 (M.par β) := by
    rw [map_mul, val_eq_lem_172 _ hω, one_mul, artin_galois_eq_lem_1302 hM β]
    exact artin_galois_eq_lem_6090 hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, artin_galois_eq_lem_1302 hM β]

theorem artin_galois_eq_lem_7020 {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b M) {β : S.CoreArithmeticNs3758}
    (hβ : β ∈ S.convexMeasureDef_14) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.matrix_linear_eq_lem_3368 β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.matrix_linear_eq_lem_3368 β)) < 1 := by
    rw [map_mul, val_eq_lem_172 _ hω, one_mul]
    exact artin_galois_eq_lem_6090 hM hβ
  rw [hM.zmod_le_lem_42 β.1 _ _ (artin_galois_eq_lem_1302 hM β).le hlt.le, (hM.core_arithmetic_eq_zero_lem_196 β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : MatrixLinearNs2202 L} (P : Finset S.CoreArithmeticNs3758) : Finset S.CoreArithmeticNs3758 := P ∪ P.image S.matrix_linear_eq_lem_3368

theorem core_arithmetic_iff_lem_1056 {S : MatrixLinearNs2202 L} (P : Finset S.CoreArithmeticNs3758) (β : S.CoreArithmeticNs3758) : β ∈ both P ↔ β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.matrix_linear_eq_lem_3368 β, h, S.prop_fld_1118 β⟩⟩
  rw [← h, S.prop_fld_1118]
  exact hγ

theorem core_arithmetic_iff_lem_542 {S : MatrixLinearNs2202 L} (β : S.CoreArithmeticNs3758) : β ∈ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β ≠ β := by
  unfold MatrixLinearNs2202.convexMeasureDef_14
  rw [Set.Finite.mem_toFinset]
  rfl

theorem artin_galois_mem_lem_1112 {S : MatrixLinearNs2202 L} {P : Finset S.CoreArithmeticNs3758} (hP : P ⊆ S.convexMeasureDef_14) {β : S.CoreArithmeticNs3758} (h : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) :
    β ∈ S.convexMeasureDef_14 := by
  rcases h with h | h
  · exact hP h
  · have h' := (core_arithmetic_iff_lem_542 _).mp (hP h)
    rw [S.prop_fld_1118] at h'
    exact (core_arithmetic_iff_lem_542 _).mpr fun e => h' e.symm

theorem artin_galois_iff_lem_32 {S : MatrixLinearNs2202 L} {P : Finset S.CoreArithmeticNs3758} {β : S.CoreArithmeticNs3758} :
    (S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P) ↔ (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) := by
  rw [S.prop_fld_1118, or_comm]

end ArtinGaloisNs6

open _root_.Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs6 in
theorem artin_galois_eq_lem_5254 : IsMatrixLinearEqPred256 := by
  intro k abs_exists_lem_148 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.artin_galois_prop_lem_12 hB hM
  have core_arithmetic_eq_lem_15176 : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact artin_galois_eq_lem_6396 hM (artin_galois_mem_lem_1112 hP h) hω
    · exact map_one _
  have coeff_ne_zero_of_val_lem : ∀ β, q β ≠ 0 := fun β h0 => by
    have := core_arithmetic_eq_lem_15176 β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have polynomial_rings_eq_lem_5442 : ∀ β, M.idealIdealDef Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((core_arithmetic_iff_lem_1056 P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact core_arithmetic_eq_lem_15176 β
      rw [hK.matrix_linear_eq_of_ideal_lem_72 β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), artin_galois_eq_lem_7020 hM (artin_galois_mem_lem_1112 hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((core_arithmetic_iff_lem_1056 P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.combinatorics_graph_lt_lem_382 β 1 one_ne_zero
  have h_step_hyp_4112 : ∀ x : Place Ω F, x.nat_deg_exists_lem (1 : F) = 0 := fun x => by
    simpa using k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 Ω F x 1 one_ne_zero
  refine ⟨⟨coeff_ne_zero_of_val_lem, fun β => ?_, fun i P₁ P₂ => by rw [core_arithmetic_eq_lem_15176 ⟨i, P₁⟩, core_arithmetic_eq_lem_15176 ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (artin_galois_iff_lem_32.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.prop_fld_1118]
      have polynomial_rings_eq_lem_1442 : M.par β + ω * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by
        have := coeff_ne_zero_of_val_lem β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.matrix_linear_eq_lem_3368 β) + ω * M.par β = ω * (M.par β + ω * M.par (S.matrix_linear_eq_lem_3368 β)) := by
        rw [mul_add, ← mul_assoc, ncard_norm_sum_le_lem hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self polynomial_rings_eq_lem_1442, mul_one]
      exact artin_galois_le_lem_1368 M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (artin_galois_iff_lem_32.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact artin_galois_le_lem_1368 M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : Place Ω F | x.nat_deg_exists_lem (q β) ≠ 0}.Finite := fun β => by
      simpa using ((abs_exists_lem_148.mul L Ω F t hB X b S M hM).1 (q β) (coeff_ne_zero_of_val_lem β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((core_arithmetic_iff_lem_1056 P _).mpr h')), h_step_hyp_4112] at hx
    exact hx rfl
  ·
    set D := artinGaloisDef_404 M q i with hD
    have h_eq_hyp_7458 : ∀ P' : Place L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.CoreArithmeticNs3758) ∈ both P) := by
      intro P'
      rw [hD]
      unfold artinGaloisDef_404 SchemesCurvesNs8.wittCoeffWittDef
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, polynomial_rings_eq_lem_5442 ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have IsPolyCoeffNatDegLePred6 : artinGaloisDef_464 M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases h_eq_hyp_7458 P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold MatrixLinearNs2202.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.CoreArithmeticNs3758)) ?_ ?_
      · intro P' hP'
        rcases h_eq_hyp_7458 P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨artin_galois_mem_lem_1112 hP ((core_arithmetic_iff_lem_1056 P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [IsPolyCoeffNatDegLePred6, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end Arithmetic2.Parshin.ArtinGaloisNs2
