module

public import Proofs.Topology.FilterExpFinset4
public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
import Proofs.Finset.ExpLogFinsetLe26

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : AuxNs5159} [Nonempty V]

theorem AuxNs3436.sum_lem_123 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, AuxNs3436 O (S i) (T i)) : AuxNs3436 O (∑ i, S i) (aux_sym_3244 T) :=
  OrderDual.sum_lem_162 hT h

theorem AuxStruct18.AuxNs462.le' {P : Type} {F : AuxStruct18 P} (hF : F.AuxNs462 O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : AuxNs3436 O S T) (y : V → P) :
    F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.aux_sym_189 _
  obtain ⟨q, hq, hI⟩ := aux_lem_3193 S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.aux_lem_238 _) hI (smul_ne_zero hq' hS) y

theorem AuxNs3436.aux_lem_24432 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.AuxNs462 O → F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) : AuxNs3436 O S T := by
  inhabit V
  exact OrderDual.aux_lem_16323 hT h0 h

end aux_sym_4249
