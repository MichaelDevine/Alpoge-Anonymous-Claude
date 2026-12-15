module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs760

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem core_arithmetic_eq_lem_15878 (h : CoreArithmeticNs1324 S T) (h' : CoreArithmeticNs1324 T U) : CoreArithmeticNs1324 S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def CoreArithmeticNs1552 (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : WittSubspaceNs78 V, CoreArithmeticNs1324 w.sum_iff_lem_44 T

namespace CoreArithmeticNs1552

theorem sum_iff_lem_44 (z : WittSubspaceNs78 V) : CoreArithmeticNs1552 z.sum_iff_lem_44 := ⟨z, CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _, CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _⟩

theorem congr (h : CoreArithmeticNs1552 S) (e : CoreArithmeticNs1324 S T) : CoreArithmeticNs1552 T := let ⟨w, hw⟩ := h; ⟨w, core_arithmetic_eq_lem_15878 hw e⟩

theorem matrix_linear_ne_zero_lem_18 (h : CoreArithmeticNs1552 T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 w.witt_subspace_ne_zero_lem_298

theorem witt_subspace_eq_lem_48 (h : CoreArithmeticNs1552 T) : Integral T := let ⟨w, hw⟩ := h; hw.2.witt_subspace_eq_lem_48 w.witt_subspace_eq_lem_48

private theorem matrix_linear_le_lem_16 {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    CoreArithmeticNs1552 (sum_eq_lem_390 (X := fun i _ => Fin (n i + 1)) fun i => core_arithmetic_prop_lem_1934 (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [sum_eq_lem_390, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, CoreArithmeticNs1552 (T i)) : CoreArithmeticNs1552 (sum_eq_lem_390 T) := by
  choose z hz using h
  refine CoreArithmeticNs1552.congr ?_ ⟨CoreArithmeticNs1646.sum_eq_lem_390 fun i => (hz i).1, CoreArithmeticNs1646.sum_eq_lem_390 fun i => (hz i).2⟩
  refine (matrix_linear_le_lem_16 (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [sum_eq_lem_390, Fintype.prod_sigma]
  rfl

protected theorem tensorPower (h : CoreArithmeticNs1552 T) (n : ℕ) : CoreArithmeticNs1552 (tensorPower n T) := CoreArithmeticNs1552.sum_eq_lem_390 (X := fun _ : Fin n => Y) fun _ => h

protected theorem tensorKronecker (hS : CoreArithmeticNs1552 S) (hT : CoreArithmeticNs1552 T) : CoreArithmeticNs1552 (tensorKronecker S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine CoreArithmeticNs1552.congr ?_ ⟨hz.1.tensorKronecker hw.1, hz.2.tensorKronecker hw.2⟩
  exact (CoreArithmeticNs1552.sum_eq_lem_390 fun b : Bool => sum_iff_lem_44 (cond b z w)).congr
    ⟨CoreArithmeticNs1646.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      CoreArithmeticNs1646.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [PlacedTensorLiouville.sum_eq_lem_390, Fintype.prod_bool]
        rfl⟩

protected theorem core_arithmetic_prop_lem_1934 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    CoreArithmeticNs1552 (core_arithmetic_prop_lem_1934 (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine CoreArithmeticNs1552.congr (S := core_arithmetic_prop_lem_1934 (A := Fin (n + 1)) S) ?_
    ⟨core_arithmetic_prop_of_card_lem_10 S (by simp [hn]), core_arithmetic_prop_of_card_lem_10 S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, core_arithmetic_eq_lem_22838 _⟩

end CoreArithmeticNs1552
end PlacedTensorLiouville.LiouvilleMeasureExtraction
