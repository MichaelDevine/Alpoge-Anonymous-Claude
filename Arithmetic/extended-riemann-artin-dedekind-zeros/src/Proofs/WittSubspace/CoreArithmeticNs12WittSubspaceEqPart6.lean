module

public import Proofs.CoreArithmetic.CoreArithmeticNs12WittSubspaceNs710Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 convexMeasureDef_40)

namespace WittSubspaceNs710

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_eq_lem_3328 (u v : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : wittTeichmullerDef_2 (u ++ v) = wittTeichmullerDef_2 u + wittTeichmullerDef_2 v := by
  simp [wittTeichmullerDef_2, List.map_append, List.sum_append]

theorem witt_subspace_eq_lem_2204 {ι : Type} (L : List ι) (f : ι → List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    wittTeichmullerDef_2 (L.flatMap f) = (L.map fun i => wittTeichmullerDef_2 (f i)).sum := by
  induction L with
  | nil => simp [wittTeichmullerDef_2]
  | cons a L ih => simp [List.flatMap_cons, witt_subspace_eq_lem_3328, ih]

theorem zmod_eq_lem_126 (l c : ℕ) (hc : c < m + 1) :
    mvpolyPolyMvpolyDef_18 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : IsSubmoduleIffPred42 p m) = Finsupp.single l ((p : WittSubspaceNs46 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvpolyPolyMvpolyDef_18
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def IsZmodLePred4 (l : ℕ) (t : ℕ → AlgClosureLoc6 p) (n : ℕ) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem witt_subspace_prop_lem_716 (l : ℕ) (t : ℕ → AlgClosureLoc6 p) (n : ℕ) (hn : n ≤ m + 1) :
    wittTeichmullerDef_2 (IsZmodLePred4 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [IsZmodLePred4, wittTeichmullerDef_2]
  | succ n ih =>
    have hlast := zmod_eq_lem_126 (p := p) (m := m) l n (by omega)
    rw [IsZmodLePred4, List.range_succ, List.map_append, witt_subspace_eq_lem_3328, ← IsZmodLePred4, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittTeichmullerDef_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end WittSubspaceNs710

open WittSubspaceNs710 in
theorem supp_eq_lem_56 : WittSubspaceNs710 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => IsZmodLePred4 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, IsZmodLePred4, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have h_ne_zero_hyp_608 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [h_ne_zero_hyp_608]
  · intro l
    rw [witt_subspace_eq_lem_2204, Finset.sum_map_toList w.support fun i => wittTeichmullerDef_2 (IsZmodLePred4 (m := m) i (t i) (m + 1))]
    simp only [witt_subspace_prop_lem_716 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
