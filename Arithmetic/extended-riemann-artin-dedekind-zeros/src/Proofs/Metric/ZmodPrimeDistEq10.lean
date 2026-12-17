module
public import Proofs.Measure.MeasurePolyZmodDefs2
public import Proofs.Topology.PrimeTendstoEventuallyEq3

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_3539 : aux_sym_138 (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [aux_sym_138]
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_8146 : aux_sym_138 (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [aux_sym_138]
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_2753 : aux_sym_138 (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [aux_sym_138]

variable {L : OnePoint K → aux_sym_6424 M}

open Classical in
theorem nnreal_lem_35 (hL : AuxNs1729 p L) (e : ℕ) :
    aux_sym_10283 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (aux_sym_138 p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, aux_sym_3539, aux_sym_8146, aux_sym_2753]
  have h := nnreal_of_zmod_finset_lem p L (aux_sym_138 p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(eq_of_zmod_lem_126 p e _).1, hN, hL.aux_sym_4357, aux_sym_8146] at h
  exact h

theorem dist_le_lem_139 (hL : AuxNs1729 p L) (e : ℕ) (T : aux_sym_6093 M) : dist (T.aux_decl_135.aux_sym_228.aux_sym_347 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → aux_sym_6424 M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have h_step_23817 : aux_sym_10283 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.aux_decl_135.aux_sym_228.aux_sym_347 (1, 1) := by
    refine aux_eq_lem_16461 p _ z _ T.aux_decl_135 ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [aux_sym_6093.aux_decl_135, aux_sym_6093.aux_decl_114, AuxStruct29.aux_sym_378, aux_sym_283]
    · intro v
      fin_cases v <;> simp [aux_sym_6093.aux_decl_135, z]
  rw [← h_step_23817, ← nnreal_lem_35 p hL e]
  refine (dist_sum_le_lem_6 p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    nnreal_lem_35 p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end aux_sym_4249.aux_sym_1256.AuxNs1007
