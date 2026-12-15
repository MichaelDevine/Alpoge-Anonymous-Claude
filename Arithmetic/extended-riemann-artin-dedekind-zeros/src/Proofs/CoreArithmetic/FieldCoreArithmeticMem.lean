module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart7

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]


namespace CoreArithmeticNs1512

theorem core_arithmetic_mem_of_tendsto_lem_4 {T : Closed2} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := Closed2.convex_measure_le_lem_3976
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [core_arithmetic_le_lem_5056 A (le_sup_right : P ≤ A' ⊔ P)]
    exact core_arithmetic_le_lem_2124 A le_sup_left
  have h_le_hyp_860 : ∀ N : ℕ, Y ⊔ T.tensorPower N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.tensorPower N (T.o.pow ι)) _ (fun n => T.prop_fld_1992 N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.tensorPower n (T.o.pow ι) =
      (Y ⊔ T.tensorPower (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.tensorPower n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (Closed2.convex_measure_le_lem_3892 (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', h_step_hyp_56864⟩ := T.limit (fun n => Y ⊔ T.tensorPower n (T.o.pow ι)) h_le_hyp_860 hcomp
  have h_step_hyp_55742 : ∀ n : ℕ, Y' ⊔ T.tensorPower n (T.o.pow ι) = Y ⊔ T.tensorPower n (T.o.pow ι) := h_step_hyp_56864
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.card_eq_of_matrix_lem_10 Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, h_step_hyp_55742 φ, sup_right_comm, sup_assoc, core_arithmetic_eq_lem_2972]
    exact core_arithmetic_le_lem_2124 Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.card_eq_of_matrix_lem_10 (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, h_step_hyp_55742 φ, core_arithmetic_eq_lem_2972]
    exact core_arithmetic_le_lem_2124 (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.convex_measure_le_lem_2974 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.convex_measure_le_lem_2974 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end CoreArithmeticNs1512

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_hyp_174 : CoreArithmeticStableNs T ω f} {B : MatrixLinearNs1482 T ω f}

theorem core_arithmetic_mem_of_tendsto_lem_10 (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι) (A' : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι)
    (hA : ∀ n, A n ∈ matrixLinearDef_298 h_ne_hyp_174 B ι)
    (h : Tendsto (fun n => h_ne_hyp_174.Q.rel (A n) A' + h_ne_hyp_174.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ matrixLinearDef_298 h_ne_hyp_174 B ι := by
  have hT : Tendsto (fun n => T.rel (h_ne_hyp_174.J ι (A n)) (h_ne_hyp_174.J ι A') + T.rel (h_ne_hyp_174.J ι A') (h_ne_hyp_174.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [h_ne_hyp_174.prop_fld_1316, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : h_ne_hyp_174.J ι A' ∈ T.C (ι × D) := CoreArithmeticNs1512.core_arithmetic_mem_of_tendsto_lem_4 _ _ (fun n => (hA n).1.1) hT
  have hIn : B.ArtinGaloisNs846 (h_ne_hyp_174.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (h_ne_hyp_174.J ι A') (T.tensorPower (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (h_ne_hyp_174.J ι A') (T.tensorPower (-φ) (B.u ι))
        ≤ T.rel (h_ne_hyp_174.J ι A') (h_ne_hyp_174.J ι (A n)) + T.rel (h_ne_hyp_174.J ι (A n)) (T.tensorPower (-φ) (B.u ι)) := T.convex_measure_le_lem_2974 _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.convex_measure_le_lem_2974 _ (h_ne_hyp_174.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem core_arithmetic_eq_lem_19892 (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub ι) (hS : ∀ n, S n ∈ matrixLinearDef_298 h_ne_hyp_174 B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ matrixLinearDef_270 h_ne_hyp_174 (n : ℝ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι)) :
    ∃ S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι, ∀ n : ℕ, S' ⊔ matrixLinearDef_270 h_ne_hyp_174 (n : ℝ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := Closed2.convex_measure_le_lem_3976
  have hu := B.core_arithmetic_mem_lem_318 (κ := ι)
  have hu' := B.core_arithmetic_mem_lem_544 (κ := ι)
  have h_eq_hyp_5660 : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, h_ne_hyp_174.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have h_step_hyp_6832 : ∀ n, B.ArtinGaloisNs846 (h_ne_hyp_174.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, h_ne_hyp_174.J ι (S n) = h_ne_hyp_174.J ι (S (n + 1)) ⊔ T.tensorPower n (B.u ι) := fun n => by
    rw [h n, h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_11894]
  have hanti : ∀ n, h_ne_hyp_174.J ι (S n) ≤ h_ne_hyp_174.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have h_le_hyp_12244 : ∀ N : ℕ, h_ne_hyp_174.J ι (S N) ⊔ T.tensorPower N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have h_le_hyp_4622 : h_ne_hyp_174.J ι (S N) ⊔ T.tensorPower N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.submodule_lt_lem_10 _ _ hu')
    refine (Closed2.convex_measure_iff_lem_172 h_le_hyp_4622).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (core_arithmetic_le_lem_2424 _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (core_arithmetic_le_lem_2124 _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (core_arithmetic_le_lem_2124 _ le_sup_right)
      rw [(B.pure' ι).convex_measure_eq_lem_4098 (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, h_ne_hyp_174.J ι (S n) ⊔ T.tensorPower n (B.u' ι) =
      (h_ne_hyp_174.J ι (S (n + 1)) ⊔ T.tensorPower (n + 1 : ℕ) (B.u' ι)) ⊔ T.tensorPower n (T.o.pow (ι × D)) := by
    intro n
    rw [B.convex_measure_mem_lem_80, hX n]
    have hle : T.tensorPower ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.tensorPower n (B.u' ι) :=
      Closed2.convex_measure_le_lem_3892 (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, h_det_ne_zero_hyp_60, h_eq_hyp_8038⟩ := T.limit (fun N => h_ne_hyp_174.J ι (S N) ⊔ T.tensorPower N (B.u' ι)) h_le_hyp_12244 hcomp
  have h_step_hyp_20674 : ∀ n : ℕ, U ⊔ T.tensorPower n (T.o.pow (ι × D)) = h_ne_hyp_174.J ι (S n) ⊔ T.tensorPower n (B.u' ι) := h_eq_hyp_8038
  have h_le_hyp_6554 : U ≤ h_ne_hyp_174.J ι (S 0) := by
    refine Closed2.convex_measure_le_lem_3230 h_det_ne_zero_hyp_60 (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.tensorPower φ (T.o.pow (ι × D)) := le_sup_left
      _ = h_ne_hyp_174.J ι (S φ) ⊔ T.tensorPower φ (B.u' ι) := h_step_hyp_20674 φ
      _ ≤ h_ne_hyp_174.J ι (S 0) ⊔ T.tensorPower φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((Closed2.submodule_abs_le_lem_32 _ hu' ho).2 h_eq_hyp_5660)
  have h_step_hyp_60410 : B.ArtinGaloisNs846 U := MatrixLinearNs1482.ArtinGaloisNs846.mono B (h_step_hyp_6832 0) h_le_hyp_6554
  have h_step_hyp_54262 : IsMatrixLePred38 T ω U := fun a => by
    have h_step_hyp_32800 : ∀ φ : ℕ, IsMatrixLePred38 T ω (h_ne_hyp_174.J ι (S φ) ⊔ T.tensorPower φ (B.u' ι)) := fun φ =>
      core_arithmetic_prop_lem_3068 T ω (h_ne_hyp_174.core_arithmetic_exists_lem_1260 _) (core_arithmetic_prop_lem_2086 hu' (B.prop_fld_476 ι) _)
    refine Closed2.convex_measure_le_lem_3230 (T.matrix_mem_fld_2 _ _ h_det_ne_zero_hyp_60) h_det_ne_zero_hyp_60 fun φ => ?_
    calc matrixDef_708 T ω a U ≤ matrixDef_708 T ω a (h_ne_hyp_174.J ι (S φ) ⊔ T.tensorPower φ (B.u' ι)) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_sup_left.trans (h_step_hyp_20674 φ).le)
      _ ≤ h_ne_hyp_174.J ι (S φ) ⊔ T.tensorPower φ (B.u' ι) := h_step_hyp_32800 φ a
      _ = U ⊔ T.tensorPower φ (T.o.pow (ι × D)) := (h_step_hyp_20674 φ).symm
  have h_ideal_norm_ideal_hyp_2 : ∀ n : ℕ, U ⊔ T.tensorPower n (B.u ι) = h_ne_hyp_174.J ι (S n) := by
    intro n
    have h_step_hyp_42080 : B.ArtinGaloisNs846 (U ⊔ T.tensorPower n (B.u ι)) :=
      MatrixLinearNs1482.ArtinGaloisNs846.abs_eq_lem_14 B h_step_hyp_60410 (MatrixLinearNs1482.ArtinGaloisNs846.tensorPower B hu (MatrixLinearNs1482.core_arithmetic_eq_lem_15882 B) _)
    have he : U ⊔ T.tensorPower n (B.u ι) ⊔ T.tensorPower n (B.u' ι) = h_ne_hyp_174.J ι (S n) ⊔ T.tensorPower n (B.u' ι) := by
      rw [sup_assoc, ← B.convex_measure_mem_lem_80, h_step_hyp_20674]
    have h1 := MatrixLinearNs1482.core_arithmetic_eq_lem_17320 B h_step_hyp_42080 (h_step_hyp_6832 n) (n : ℝ)
    have h2 := MatrixLinearNs1482.core_arithmetic_eq_lem_17320 B (h_step_hyp_6832 n) h_step_hyp_42080 (n : ℝ)
    rw [he, T.convex_measure_eq_zero_lem_766 (le_refl (h_ne_hyp_174.J ι (S n) ⊔ T.tensorPower n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have matrix_eq_zero_lem_168 : h_ne_hyp_174.J ι (h_ne_hyp_174.IsIdealPrimeIffPred4 U) = U := h_ne_hyp_174.core_arithmetic_eq_lem_3298 h_step_hyp_54262
  refine ⟨h_ne_hyp_174.IsIdealPrimeIffPred4 U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [matrix_eq_zero_lem_168]
    exacts [h_det_ne_zero_hyp_60, h_step_hyp_60410]
  · apply (h_ne_hyp_174.J ι).injective
    rw [h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_11894, matrix_eq_zero_lem_168, h_ideal_norm_ideal_hyp_2 n]

end CoreArithmeticNs994

end AnalyticZeroFree.Field
