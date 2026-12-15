module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812
import Proofs.CoreArithmetic.MatrixLinearNs62CoreArithmeticNs262Part2
import Proofs.CoreArithmetic.CoreArithmeticNs786CoreArithmeticLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs1682.polynomial_rings_ne_lem_18 (N : ConvexMeasureNs1682.{0} ℤ) (h : N.ArtinGaloisNs2378) :
    ∃ T : Closed2, Nonempty (N.MatrixLinearNs62 T.toConvexMeasureNs1682) := by
  obtain ⟨r⟩ := CoreArithmeticNs786.core_arithmetic_exists_of_abs_lem (M := N.toCoreArithmeticNs3730) (CoreArithmeticNs786.core_arithmetic_eq_lem_822 (N := N))
  exact ⟨CoreArithmeticNs786.submodule_mem_lem_6 r h, ⟨CoreArithmeticNs786.prime_spectrum_ideal_norm_ideal_le_lem_2 r h⟩⟩

namespace Closed2
variable {C : Closed2} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem convex_measure_mem_lem_80 (φ : ℝ) : C.tensorPower φ (C.o.pow ι) = C.toConvexMeasureNs1682.convexMeasureDef_204 φ ι := C.prop_fld_156 φ ⟨_, C.matrix_mem_lem_52 ι⟩
private theorem convex_measure_mem_lem_22 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.coreArithmeticDef_804 φ S = C.coreArithmeticDef_804 φ S') : S = S' :=
  le_antisymm (convex_measure_le_lem_3230 hS hS' fun φ => h φ ▸ le_sup_left) (convex_measure_le_lem_3230 hS' hS fun φ => h φ ▸ le_sup_left)
private theorem convex_measure_le_lem_918 (t φ : ℝ) (hS : S ∈ C.C ι) : C.coreArithmeticDef_804 φ (C.tensorPower t S) = C.tensorPower t (C.coreArithmeticDef_804 (φ - t) S) :=
  C.core_arithmetic_eq_lem_20178 t φ S hS
private theorem convex_measure_le_lem_3012 : C.o ∈ C.C Unit := matrix_mem_lem_262 C.o ▸ convex_measure_le_lem_3976 (T := C) (ι := Unit)
private theorem convex_measure_eq_lem_7530 {φ : ℝ} (h : 0 ≤ φ) : C.coreArithmeticDef_804 φ C.o = C.o :=
  sup_eq_left.2 ((C.polynomial_rings_le_lem_388 φ h _ (convex_measure_le_lem_3976 (ι := Unit))).trans (matrix_mem_lem_262 C.o).le)
end Closed2

private theorem convex_measure_eq_of_matrix_lem_122 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => U i ⊔ W) ⊔ W.pow ρ = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v U ⊔ W.pow ρ := by
  have : (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => CoreArithmeticNs786.matrix_le_lem_28 _ _
  rw [CoreArithmeticNs786.core_arithmetic_prop_of_matrix_lem_128, sup_assoc, sup_eq_right.2 this]

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

private theorem ConvexMeasureNs462.core_arithmetic_eventually_lem_4 {τ : ConvexMeasureNs1812 T} (P : τ.ConvexMeasureNs462) {C : Closed2} (e : P.N.MatrixLinearNs62 C.toConvexMeasureNs1682)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.CoreArithmeticNs262 (P.U l ⊔ P.N.convexMeasureDef_204 φ Unit) (C.coreArithmeticDef_804 φ V) := by
  have hc : ∀ n : ℕ, e.CoreArithmeticNs262 (P.U l ⊔ P.N.convexMeasureDef_204 n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.CoreArithmeticNs262 (P.N.convexMeasureDef_204 φ Unit) (C.tensorPower φ (C.o.pow Unit)) := fun φ => by rw [Closed2.convex_measure_mem_lem_80]; exact e.core_arithmetic_eq_lem_1024 φ
  obtain ⟨V, hV, h_le_hyp_5670⟩ := C.limit _ (fun n => (hc n).convex_measure_mem_lem_12) fun n => (hc n).convex_measure_mem_lem_14 (by
    have := (hc (n + 1)).abs_eq_lem_14 (hp n)
    rwa [sup_assoc, sup_eq_right.2 (CoreArithmeticNs786.core_arithmetic_eq_lem_3852 (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).abs_eq_lem_14 (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (CoreArithmeticNs786.core_arithmetic_eq_lem_3852 hn), ← h_le_hyp_5670, sup_assoc,
    sup_eq_right.2 (Closed2.convex_measure_le_lem_3892 hn Closed2.convex_measure_le_lem_3976)] at this

theorem ConvexMeasureNs462.convex_measure_nonempty_lem_12 {τ : ConvexMeasureNs1812 T} (P : τ.ConvexMeasureNs462) {C : Closed2} (e : P.N.MatrixLinearNs62 C.toConvexMeasureNs1682) :
    Nonempty τ.Real := by
  choose V hV h_step_hyp_13384 using P.core_arithmetic_eventually_lem_4 e
  have h_le_hyp_860 : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.CoreArithmeticNs262 (P.U l ⊔ P.N.convexMeasureDef_204 n Unit) (C.coreArithmeticDef_804 n S)) → V l = S :=
    fun hS h => Closed2.convex_measure_mem_lem_22 (hV _) hS fun n => (h_step_hyp_13384 _ n).convex_measure_mem_lem_14 (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => Closed2.convex_measure_le_lem_3230 (hV l) (hV l') fun n =>
      le_sup_left.trans ((h_step_hyp_13384 l n).mono (h_step_hyp_13384 l' n) (sup_le_sup_right (P.mono hl) _))
    prop_fld_522 := h_le_hyp_860 Closed2.convex_measure_le_lem_3012 fun n => ?_
    prop_fld_1348 := fun ϑ l => h_le_hyp_860 (C.submodule_lt_lem_10 _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => h_step_hyp_13384 p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.convexMeasureDef_204 0 Unit := by
      rw [← P.prop_fld_522 0, neg_zero]
      exact le_antisymm (P.mono (τ.matrix_eq_zero_lem_258 0 le_rfl _)) (P.mono (τ.convex_measure_le_lem_3750 _))
    rw [Closed2.convex_measure_eq_lem_7530 n.cast_nonneg, ho, sup_eq_left.2 (CoreArithmeticNs786.core_arithmetic_eq_lem_3852 n.cast_nonneg), ← Closed2.matrix_mem_lem_262 C.o,
      ← Closed2.convex_measure_mem_lem_46 Closed2.convex_measure_le_lem_3976, Closed2.convex_measure_mem_lem_80]
    exact e.core_arithmetic_eq_lem_1024 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (h_step_hyp_13384 l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.convexMeasureDef_204 (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.prop_fld_156 (-ϑ) ⟨_, (h_step_hyp_13384 l (n + ϑ)).convex_measure_mem_lem_12⟩
    rw [neg_neg] at h2
    have := (h_step_hyp_13384 l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← Closed2.convex_measure_le_lem_918 _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := ConvexMeasureNs1682.MatrixLinearNs62.CoreArithmeticNs262.core_arithmetic_prop_of_matrix_lem_128 v (fun i => h_step_hyp_13384 (l i) φ) (e.core_arithmetic_eq_lem_1024 (ι := ρ) φ)
    simp only [Closed2.coreArithmeticDef_804] at key
    rw [← CoreArithmeticNs786.core_arithmetic_eq_lem_2274 (N := P.N) (ι := ρ) φ, convex_measure_eq_of_matrix_lem_122, ← CoreArithmeticNs786.core_arithmetic_eq_lem_2274 (N := C.toConvexMeasureNs1682) (ι := ρ) φ,
      ← Closed2.convex_measure_mem_lem_80 (ι := Unit), Closed2.matrix_mem_lem_262 C.o, convex_measure_eq_of_matrix_lem_122] at key
    rw [Closed2.coreArithmeticDef_804, Closed2.convex_measure_eq_lem_7308 φ Closed2.convex_measure_le_lem_3012, ← CoreArithmeticNs786.core_arithmetic_eq_lem_2274 (N := P.N) (ι := ρ) φ]
    exact key.convex_measure_eq_lem_7024

namespace Real
variable {τ} (R : τ.Real)

private theorem matrix_eq_lem_954 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem matrix_eq_lem_140 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.tensorPower (φ i) R.C.o) :
    (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.C.coreArithmeticDef_804 (φ i) (R.U (l i))) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [CoreArithmeticNs786.matrix_eq_lem_180]
  simp only [Closed2.coreArithmeticDef_804, Closed2.matrix_mem_lem_262, h₁, h₂]
  exact CoreArithmeticNs786.core_arithmetic_prop_of_matrix_lem_128 v _ _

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
  have h_eq_hyp_6708 : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.tensorPower φ R.C.o := fun φ => by rw [R.prop_fld_1348, R.prop_fld_522, neg_neg]
  have h_eq_hyp_30 : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.tensorPower φ R.C.o := fun g φ => by
    rw [R.matrix_eq_lem_954 (shift g _ _), R.prop_fld_1348, R.matrix_eq_lem_954 (base g), R.prop_fld_522, neg_neg]
  obtain ⟨a, ha⟩ := R.C.convex_measure_eq_lem_5202 (fun p : T × ℝ => R.C.coreArithmeticDef_804 p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.matrix_eq_lem_954 (one p.1)])
    (fun g h p => by simp only [R.matrix_eq_lem_954 (mul g h p.1)])
    (fun g ρ κ _ _ v α core_arithmetic_eq_lem_15176 => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.matrix_eq_lem_140 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => h_eq_hyp_30 g _
      have e₂ := R.matrix_eq_lem_140 v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => h_eq_hyp_6708 _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.C.coreArithmeticDef_804 (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.toConvexMeasureNs1682.abs_le_lem_318 core_arithmetic_eq_lem_15176 fun i => R.C.prop_fld_1992 _ _ (R.mem _)
      show R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.C.coreArithmeticDef_804 (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.convex_measure_eq_of_matrix_lem_130 _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.prop_fld_522, Closed2.convex_measure_eq_lem_7530 le_rfl], fun g => by
      simp only [R.matrix_eq_lem_954 (base g), R.prop_fld_522, Closed2.convex_measure_eq_lem_7530 le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.prop_fld_1348, neg_neg, Closed2.convex_measure_le_lem_918 _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.matrix_eq_lem_954 (shift g _ _), R.prop_fld_1348, neg_neg, Closed2.convex_measure_le_lem_918 _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => Closed2.convex_measure_mem_lem_22 (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.submodule_lt_lem_10 _ _ Closed2.convex_measure_le_lem_3976), a.convex_measure_mem_lem_80]
  rfl
end ConvexMeasureNs1812

end PlacedTensorLiouville
