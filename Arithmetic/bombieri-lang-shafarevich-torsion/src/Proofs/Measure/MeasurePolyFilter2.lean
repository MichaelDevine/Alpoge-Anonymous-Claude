module

public import Proofs.Measure.MeasurePolyRingHomEq2
public import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs6303

section Lattice
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_32928 {n n' z z' : aux_sym_6440 L} (hn : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.aux_sym_9799 z z') (k : aux_sym_6440.AuxNs5301 n n' z)
    (k' : aux_sym_6440.AuxNs5301 n n' z') : aux_sym_6440.AuxNs5301 z z' n ∧ aux_sym_6440.AuxNs5301 z z' n' := by
  have h₁ := (hn.aux_sym_6701 z).1 k
  have h₂ := (hn.aux_sym_6701 z').1 k'
  have h₃ := hz.aux_le_lem_6218 n
  have h₄ := hz.aux_le_lem_6218 n'
  rw [hz.aux_sym_6701, hz.aux_sym_6701]
  rw [aux_sym_876 z n, aux_sym_876 z n'] at h₁
  rw [aux_sym_876 z' n, aux_sym_876 z' n'] at h₂
  constructor <;> linarith

theorem aux_le_lem_6878 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [AuxStruct315.aux_sym_4634 A B, aux_sym_7861.aux_sym_10201 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

variable [Infinite K]

theorem aux_le_lem_8128 (x : aux_sym_8690 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ aux_sym_8690.aux_sym_2745 Λ S) ≤ val (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) + val (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) :=
  le_of_tendsto_of_tendsto' (aux_sym_8690.tendsto_nhds_lem_5 x (aux_sym_8690.aux_sym_2745 Λ S))
    ((aux_sym_8690.tendsto_nhds_lem_5 x (aux_sym_8690.aux_sym_2745 Λ A)).add (aux_sym_8690.tendsto_nhds_lem_5 x (aux_sym_8690.aux_sym_2745 Λ B))) h

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c : AuxNs66 M} {F F' : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

theorem aux_eq_lem_15234 (x : aux_sym_8690 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (aux_sym_5822 : aux_sym_6440.AuxNs6352 c.z c.z' A) (aux_sym_878 : aux_sym_6440.AuxNs6352 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ aux_sym_8690.aux_sym_2745 Λ S) = F (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) ⊔ F (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) :=
  aux_sym_7861.eq_of_sum_lem_8 F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (aux_le_lem_8128 x fun t => aux_le_lem_6878 (h t))
    (hAB.mono (hF.aux_le_lem_7028 aux_sym_5822 inf_le_right) (hF.aux_le_lem_7028 aux_sym_878 inf_le_right))

theorem aux_lem_11535 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.AuxNs5301 n n' c.z) (hz' : aux_sym_6440.AuxNs5301 n n' c.z')
    {x : aux_sym_8690 Λ M} (hx : ∀ t, aux_sym_6440.AuxNs6352 n n' (x.1 t)) : aux_sym_6440.AuxNs6352 n n' (F x) := by
  obtain ⟨k, k'⟩ := aux_lem_32928 hn c.aux_sym_2786 hz hz'
  refine (hn.aux_iff_lem_110 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.aux_eq_lem_15234 x le_top le_top (hn.aux_lem_330 ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.aux_iff_lem_110 _).1 (hx t) a ha
  rw [aux_sym_8690.aux_eq_lem_1504, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.aux_le_lem_7028 (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.aux_le_lem_7028 (k' (-a)) inf_le_right)))

end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
