module

public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.ConvexMeasureNs90

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D] (L : CoreArithmeticNs2822 S D)

theorem core_arithmetic_eq_lem_13080 (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : IsCombinatoricsGraphIffPred P j a T = IsCombinatoricsGraphIffPred P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold IsCombinatoricsGraphIffPred
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem core_arithmetic_eq_lem_17888 (j : ℕ) (ω : towerBound) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - IsCombinatoricsGraphIffPred S.P j (L.IsAbsEqZeroPred22 j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - IsCombinatoricsGraphIffPred S.P j (L.IsAbsEqZeroPred22 j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, MatrixLinearNs116.core_arithmetic_eq_lem_3888, sub_self, Int.zero_emod]
  simp only [CoreArithmeticNs2822.T]
  exact Int.mul_ediv_cancel' hd

theorem core_arithmetic_eq_lem_8414 (ω ω' : towerBound) (c : D) (i : ℕ)
    (h : ∀ l < i, IsCombinatoricsGraphIffPred S.P l (L.IsAbsEqZeroPred22 l ω c) (L.T l ω c) = IsCombinatoricsGraphIffPred S.P l (L.IsAbsEqZeroPred22 l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := core_arithmetic_eq_lem_17888 L i ω c
    have e2 := core_arithmetic_eq_lem_17888 L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem artin_galois_iff_lem_296 (k : ℕ) (ω ω' : towerBound) (c : D) :
    L.tensor_liouville_le_lem_2 k ω c = L.tensor_liouville_le_lem_2 k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ h_step_hyp_22558 : towerBound, L.tensor_liouville_le_lem_2 k h_step_hyp_22558 c = ((L.T 0 h_step_hyp_22558 c : ℤ) : ZMod (S.P ^ k)) := fun h_step_hyp_22558 => by
    simp [CoreArithmeticNs2822.tensor_liouville_le_lem_2, zmodDef_106, CoreArithmeticNs2822.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem core_arithmetic_iff_lem_320 (l : ℕ) (ω ω' : towerBound) (c : D) (ha : L.IsAbsEqZeroPred22 l ω c = L.IsAbsEqZeroPred22 l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : TensorLiouvilleStruct26 l * TensorLiouvilleStruct26 l = 1 := by
    unfold TensorLiouvilleStruct26
    rw [← mul_pow]
    norm_num
  simp only [CoreArithmeticNs2822.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.IsAbsEqZeroPred22 l ω' c) h).mul_left (TensorLiouvilleStruct26 l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (TensorLiouvilleStruct26 l)).add_left (L.IsAbsEqZeroPred22 l ω' c)

theorem core_arithmetic_eq_lem_8260 (j : ℕ) (hj : j < S.r) :
    IsConvexMeasureEqPred184 (fun ω => (L.tensor_liouville_le_lem_2 (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.IsAbsEqZeroPred22 l ω c = L.IsAbsEqZeroPred22 l ω' c := fun l => by simp only [CoreArithmeticNs2822.IsAbsEqZeroPred22, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (core_arithmetic_iff_lem_320 L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have h_step_hyp_27402 : ∀ l < j + 1,
      IsCombinatoricsGraphIffPred S.P l (L.IsAbsEqZeroPred22 l ω' c) (L.T l ω' c) = IsCombinatoricsGraphIffPred S.P l (L.IsAbsEqZeroPred22 l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact core_arithmetic_eq_lem_13080 _ _ _ _ _ (hT l (by omega)).symm
  rw [artin_galois_iff_lem_296 L, core_arithmetic_eq_lem_8414 L ω' ω c (j + 1) h_step_hyp_27402]
  exact dvd_mul_right _ _

theorem core_arithmetic_eq_lem_4686 (j : ℕ) (hj : j < S.r) :
    IsConvexMeasureEqPred184 (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.tensor_liouville_le_lem_2 (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.IsAbsEqZeroPred22 l ω c = L.IsAbsEqZeroPred22 l ω' c := fun l => by simp only [CoreArithmeticNs2822.IsAbsEqZeroPred22, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (artin_galois_iff_lem_296 L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have h_step_hyp_27402 : ∀ l' < m,
            IsCombinatoricsGraphIffPred S.P l' (L.IsAbsEqZeroPred22 l' ω' c) (L.T l' ω' c) = IsCombinatoricsGraphIffPred S.P l' (L.IsAbsEqZeroPred22 l' ω c) (L.T l' ω c) := by
          intro l' h_step_hyp_2158
          rw [ha l']
          exact core_arithmetic_eq_lem_13080 _ _ _ _ _ (ih' l' h_step_hyp_2158).symm
        rw [core_arithmetic_eq_lem_8414 L ω' ω c m h_step_hyp_27402] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (core_arithmetic_iff_lem_320 L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.ConvexMeasureNs90
