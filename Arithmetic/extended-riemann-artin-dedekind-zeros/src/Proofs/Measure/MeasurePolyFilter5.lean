module
public import Proofs.Measure.MeasurePolyMatrixEq19
public import Proofs.Measure.MeasurableMeasureIntegrableLe61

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
  rw [aux_sym_6440.aux_sym_9799.aux_sym_6701 hn] at k k'
  rw [aux_sym_6440.aux_sym_9799.aux_sym_6701 hz, aux_sym_6440.aux_sym_9799.aux_sym_6701 hz]
  constructor <;> linarith [aux_sym_6440.aux_sym_9799.aux_le_lem_6218 hz n, aux_sym_6440.aux_sym_9799.aux_le_lem_6218 hz n', aux_sym_876 n z, aux_sym_876 n z', aux_sym_876 n' z, aux_sym_876 n' z']

theorem aux_le_lem_6878 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [AuxStruct315.aux_sym_4634 A B, aux_sym_7861.aux_sym_10201 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

variable [Infinite K]

theorem aux_le_lem_8128 (x : aux_sym_8690 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ aux_sym_8690.aux_sym_2745 Λ S) ≤ val (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) + val (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (aux_sym_8690.tendsto_nhds_lem_5 x _) ((aux_sym_8690.tendsto_nhds_lem_5 x _).add (aux_sym_8690.tendsto_nhds_lem_5 x _)) h

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c : AuxNs66 M} {F F' : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

theorem aux_eq_lem_15234 (x : aux_sym_8690 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (aux_sym_5822 : aux_sym_6440.AuxNs6352 c.z c.z' A) (aux_sym_878 : aux_sym_6440.AuxNs6352 c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ aux_sym_8690.aux_sym_2745 Λ S) = F (x ⊓ aux_sym_8690.aux_sym_2745 Λ A) ⊔ F (x ⊓ aux_sym_8690.aux_sym_2745 Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ aux_sym_8690.aux_sym_2745 Λ T) ≤ F (x ⊓ aux_sym_8690.aux_sym_2745 Λ S) := fun {T} hT => by
    have hc : aux_sym_8690.aux_sym_2745 Λ T ≤ aux_sym_8690.aux_sym_2745 Λ S := by rw [← inf_eq_left.2 hT, aux_sym_8690.aux_eq_lem_15572]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.aux_le_lem_7028 aux_sym_5822 (x := x ⊓ aux_sym_8690.aux_sym_2745 Λ A) inf_le_right
  have hQ := hF.aux_le_lem_7028 aux_sym_878 (x := x ⊓ aux_sym_8690.aux_sym_2745 Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (AuxStruct315.aux_eq_lem_1841 (sup_le (up hA) (up hB)) ?_).symm
  have mod := AuxStruct315.aux_sym_4634 (F (x ⊓ aux_sym_8690.aux_sym_2745 Λ A)) (F (x ⊓ aux_sym_8690.aux_sym_2745 Λ B))
  rw [bot, aux_sym_7861.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ aux_sym_8690.aux_sym_2745 Λ S), aux_le_lem_8128 x fun t => aux_le_lem_6878 (h t)]

theorem aux_lem_11535 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.AuxNs5301 n n' c.z) (hz' : aux_sym_6440.AuxNs5301 n n' c.z')
    {x : aux_sym_8690 Λ M} (hx : ∀ t, aux_sym_6440.AuxNs6352 n n' (x.1 t)) : aux_sym_6440.AuxNs6352 n n' (F x) := by
  have hk := aux_lem_32928 hn c.aux_sym_2786 hz hz'
  refine (aux_sym_6440.aux_sym_9799.aux_iff_lem_110 hn (F x)).2 fun a ha => ?_
  have e := hF.aux_eq_lem_15234 x le_top le_top (aux_sym_6440.aux_sym_9799.aux_lem_330 hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (aux_sym_6440.aux_sym_9799.aux_iff_lem_110 hn _).1 (hx t) a ha
  rw [aux_sym_8690.aux_eq_lem_1504, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, aux_sym_6440.AuxNs6352 c.z c.z' T → F (x ⊓ aux_sym_8690.aux_sym_2745 Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.aux_le_lem_7028 hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
