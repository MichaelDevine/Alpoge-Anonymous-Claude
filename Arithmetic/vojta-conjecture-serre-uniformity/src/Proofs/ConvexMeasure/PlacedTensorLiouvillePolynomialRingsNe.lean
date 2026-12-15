module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812
import Proofs.CoreArithmetic.MatrixLinearNs62CoreArithmeticNs262
import Proofs.CoreArithmetic.CoreArithmeticNs786CoreArithmeticNs2202

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs1682.polynomial_rings_ne_lem_18 (N : ConvexMeasureNs1682.{0} ℤ) (h : N.ArtinGaloisNs2378) :
    ∃ T : Closed2, Nonempty (N.MatrixLinearNs62 T.toConvexMeasureNs1682) :=
  (CoreArithmeticNs786.core_arithmetic_exists_of_abs_lem CoreArithmeticNs786.core_arithmetic_eq_lem_822).elim fun r => ⟨CoreArithmeticNs786.submodule_mem_lem_6 r h, ⟨CoreArithmeticNs786.prime_spectrum_ideal_norm_ideal_le_lem_2 r h⟩⟩

namespace Closed2
variable {C : Closed2} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem convex_measure_mem_lem_80 (φ : ℝ) : C.tensorPower φ (C.o.pow ι) = C.toConvexMeasureNs1682.convexMeasureDef_204 φ ι := C.prop_fld_156 φ ⟨_, C.matrix_mem_lem_52 ι⟩

private theorem convex_measure_mem_lem_22 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.coreArithmeticDef_804 φ S = C.coreArithmeticDef_804 φ S') : S = S' :=
  le_antisymm (convex_measure_le_lem_3230 hS hS' fun φ => h φ ▸ le_sup_left) (convex_measure_le_lem_3230 hS' hS fun φ => h φ ▸ le_sup_left)

private theorem convex_measure_le_lem_918 (t φ : ℝ) (hS : S ∈ C.C ι) : C.coreArithmeticDef_804 φ (C.tensorPower t S) = C.tensorPower t (C.coreArithmeticDef_804 (φ - t) S) :=
  C.core_arithmetic_eq_lem_20178 t φ S hS

private theorem convex_measure_eq_lem_7530 {φ : ℝ} (h : 0 ≤ φ) : C.coreArithmeticDef_804 φ C.o = C.o := by
  rw [coreArithmeticDef_804, convex_measure_mem_lem_80, sup_eq_left]
  simpa only [CoreArithmeticNs786.core_arithmetic_eq_lem_11204, CoreArithmeticNs170.Sub.matrix_mem_lem_262] using CoreArithmeticNs786.core_arithmetic_eq_lem_3852 (N := C.toConvexMeasureNs1682) (ι := Unit) h
end Closed2

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

private theorem ConvexMeasureNs462.core_arithmetic_eventually_lem_4 {τ : ConvexMeasureNs1812 T} (P : τ.ConvexMeasureNs462) {C : Closed2} (e : P.N.MatrixLinearNs62 C.toConvexMeasureNs1682) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.CoreArithmeticNs262 (P.U l ⊔ P.N.convexMeasureDef_204 φ Unit) (C.coreArithmeticDef_804 φ V) := by
  have self : ∀ φ : ℝ, e.CoreArithmeticNs262 (P.U l ⊔ P.N.convexMeasureDef_204 φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.CoreArithmeticNs262 (P.U l ⊔ P.N.convexMeasureDef_204 φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.tensorPower φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').abs_eq_lem_14 (e.core_arithmetic_eq_lem_1024 φ)
    rwa [sup_assoc, sup_eq_right.2 (CoreArithmeticNs786.core_arithmetic_eq_lem_3852 h), ← Closed2.convex_measure_mem_lem_80] at this
  obtain ⟨V, hV, h_le_hyp_860⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).convex_measure_mem_lem_12)
    fun n => (self n).convex_measure_mem_lem_14 (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← h_le_hyp_860, sup_assoc, sup_eq_right.2 (Closed2.convex_measure_le_lem_3892 (Nat.le_ceil φ) Closed2.convex_measure_le_lem_3976)] at this

theorem ConvexMeasureNs462.convex_measure_nonempty_lem_12 {τ : ConvexMeasureNs1812 T} (P : τ.ConvexMeasureNs462) {C : Closed2} (e : P.N.MatrixLinearNs62 C.toConvexMeasureNs1682) :
    Nonempty τ.Real := by
  choose V mem hV using P.core_arithmetic_eventually_lem_4 e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, prop_fld_522 := ?_, prop_fld_1348 := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact Closed2.convex_measure_le_lem_3230 (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← CoreArithmeticNs786.core_arithmetic_eq_lem_11204, ← P.prop_fld_522, neg_zero]
      exact le_antisymm (P.mono (τ.matrix_eq_zero_lem_258 0 le_rfl _)) (P.mono (τ.convex_measure_le_lem_3750 _))
    refine Closed2.convex_measure_mem_lem_22 (mem _) (CoreArithmeticNs170.Sub.matrix_mem_lem_262 C.o ▸ Closed2.convex_measure_le_lem_3976) fun φ => (hV τ.o φ).convex_measure_mem_lem_14 ?_
    rw [ho, Closed2.coreArithmeticDef_804, Closed2.convex_measure_mem_lem_80]
    simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using e.core_arithmetic_mem_lem_356.abs_eq_lem_14 (e.core_arithmetic_eq_lem_1024 (ι := Unit) φ)
  · refine Closed2.convex_measure_mem_lem_22 (mem _) (C.submodule_lt_lem_10 _ _ (mem l)) fun φ => (hV _ φ).convex_measure_mem_lem_14 ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.prop_fld_156] at this
    rw [Closed2.convex_measure_le_lem_918 _ _ (mem l)]
    simpa only [neg_neg] using this
  · have witt_subspace_le_lem_306 : ∀ {M : CoreArithmeticNs170.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U i ⊔ O) ⊔ O.pow ρ = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U ⊔ O.pow ρ := fun U O => by
      rw [CoreArithmeticNs786.core_arithmetic_prop_of_matrix_lem_128, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => CoreArithmeticNs786.matrix_le_lem_28 _ O))
    have := (ConvexMeasureNs1682.MatrixLinearNs62.CoreArithmeticNs262.core_arithmetic_prop_of_matrix_lem_128 v (fun i => hV (l i) φ) (e.core_arithmetic_eq_lem_1024 φ)).convex_measure_eq_lem_7024
    simp only [Closed2.coreArithmeticDef_804, Closed2.convex_measure_mem_lem_80] at this ⊢
    rw [← CoreArithmeticNs786.core_arithmetic_eq_lem_2274 (ι := ρ), ← CoreArithmeticNs786.core_arithmetic_eq_lem_2274 (ι := ρ), witt_subspace_le_lem_306, witt_subspace_le_lem_306, CoreArithmeticNs786.core_arithmetic_eq_lem_2274, CoreArithmeticNs786.core_arithmetic_eq_lem_2274] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem matrix_eq_lem_954 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem matrix_eq_lem_140 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.tensorPower (φ i) R.C.o) :
    (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.C.coreArithmeticDef_804 (φ i) (R.U (l i))) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [CoreArithmeticNs786.matrix_eq_lem_180, h₁, h₂, Closed2.coreArithmeticDef_804, CoreArithmeticNs786.core_arithmetic_prop_of_matrix_lem_128, CoreArithmeticNs170.Sub.matrix_mem_lem_262]

private theorem convex_measure_eq_of_matrix_lem_130 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.U (l i)) = R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (Closed2.tendsto_eq_lem_68 hl)
    ((Closed2.tendsto_eq_lem_68 hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.convex_measure_eq_lem_5202 {τ : ConvexMeasureNs1812 T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.ConvexMeasureNs1594 Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have h_coeff_eq_hyp_48 : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.tensorPower t (R.U (ψ g l)) := fun g t l => by
    rw [R.matrix_eq_lem_954 (shift g _ l), R.prop_fld_1348, neg_neg]
  have h_le_hyp_860 : ∀ t φ l, R.C.coreArithmeticDef_804 (φ + t) (R.C.tensorPower t (R.U l)) = R.C.tensorPower t (R.C.coreArithmeticDef_804 φ (R.U l)) := fun t φ l => by
    rw [Closed2.convex_measure_le_lem_918 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.convex_measure_eq_lem_5202 (fun p : T × ℝ => R.C.coreArithmeticDef_804 p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.matrix_eq_lem_954 (one p.1)]) (fun g h p => by simp only [R.matrix_eq_lem_954 (mul g h p.1)])
    (fun g ρ κ _ _ v α core_arithmetic_eq_lem_15176 => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.matrix_eq_lem_140 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.prop_fld_1348, neg_neg, R.prop_fld_522]
      have e₂ := R.matrix_eq_lem_140 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, h_coeff_eq_hyp_48, R.matrix_eq_lem_954 (base g), R.prop_fld_522]
      rw [e₁, e₂]
      exact R.convex_measure_eq_of_matrix_lem_130 _ (e₂ ▸ R.C.toConvexMeasureNs1682.abs_le_lem_318 core_arithmetic_eq_lem_15176 fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toConvexMeasureNs1682.abs_le_lem_318 core_arithmetic_eq_lem_15176 fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.prop_fld_522, Closed2.convex_measure_eq_lem_7530 le_rfl], fun g => by
      simp only [R.matrix_eq_lem_954 (base g), R.prop_fld_522, Closed2.convex_measure_eq_lem_7530 le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.prop_fld_1348, neg_neg, h_le_hyp_860], fun g => by simp only [h_coeff_eq_hyp_48, h_le_hyp_860]⟩
  refine ⟨a, fun g l => Closed2.convex_measure_mem_lem_22 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), Closed2.coreArithmeticDef_804, Closed2.coreArithmeticDef_804, a.sup g _ (R.mem l) _ (R.C.submodule_lt_lem_10 _ _ Closed2.convex_measure_le_lem_3976),
    a.tensorPower g _ _ Closed2.convex_measure_le_lem_3976, a.o]
end ConvexMeasureNs1812

end PlacedTensorLiouville
