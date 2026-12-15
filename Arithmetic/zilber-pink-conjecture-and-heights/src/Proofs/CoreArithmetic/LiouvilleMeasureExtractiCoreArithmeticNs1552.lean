module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs760Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def CoreArithmeticNs1552 (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : WittSubspaceNs78 V, CoreArithmeticNs1324 w.sum_iff_lem_44 T

namespace CoreArithmeticNs1552

theorem sum_iff_lem_44 (z : WittSubspaceNs78 V) : CoreArithmeticNs1552 z.sum_iff_lem_44 := ⟨z, CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _, CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _⟩

theorem congr (h : CoreArithmeticNs1552 S) (e : CoreArithmeticNs1324 S T) : CoreArithmeticNs1552 T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem matrix_linear_ne_zero_lem_18 (h : CoreArithmeticNs1552 T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 w.witt_subspace_ne_zero_lem_298

theorem witt_subspace_eq_lem_48 (h : CoreArithmeticNs1552 T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.witt_subspace_eq_lem_48 w.witt_subspace_eq_lem_48

private theorem matrix_linear_le_lem_16 {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    CoreArithmeticNs1552 (sum_eq_lem_390 (X := fun i _ => Fin (n i + 1)) fun i => core_arithmetic_prop_lem_1934 (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, CoreArithmeticNs1324.core_arithmetic_prop_lem_14
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, CoreArithmeticNs1552 (T i)) :
    CoreArithmeticNs1552 (sum_eq_lem_390 T) := by
  choose w hw using h
  refine ((matrix_linear_le_lem_16 (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨CoreArithmeticNs1646.sum_eq_lem_390 fun i => (hw i).1, CoreArithmeticNs1646.sum_eq_lem_390 fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem tensorPower (h : CoreArithmeticNs1552 T) (n : ℕ) : CoreArithmeticNs1552 (tensorPower n T) :=
  CoreArithmeticNs1552.sum_eq_lem_390 fun _ => h

protected theorem tensorKronecker (hS : CoreArithmeticNs1552 S) (hT : CoreArithmeticNs1552 T) : CoreArithmeticNs1552 (tensorKronecker S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (CoreArithmeticNs1552.sum_eq_lem_390 (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨CoreArithmeticNs1646.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      CoreArithmeticNs1646.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [sum_eq_lem_390, Fintype.prod_bool]; rfl⟩

protected theorem core_arithmetic_prop_lem_1934 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    CoreArithmeticNs1552 (core_arithmetic_prop_lem_1934 (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((CoreArithmeticNs1552.sum_iff_lem_44 ⟨1, fun _ => S, fun _ => n⟩).congr
    (core_arithmetic_eq_lem_22838 (core_arithmetic_prop_lem_1934 (A := Fin (n + 1)) S))).congr
    ⟨core_arithmetic_prop_of_card_lem_10 S ?_, core_arithmetic_prop_of_card_lem_10 S ?_⟩ <;> simp [hn]

end CoreArithmeticNs1552
end PlacedTensorLiouville.LiouvilleMeasureExtraction
