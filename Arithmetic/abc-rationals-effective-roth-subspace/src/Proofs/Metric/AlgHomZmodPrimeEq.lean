module

public import Proofs.Measure.MeasurePolyZmodDefs
public import Proofs.Topology.PrimeTendstoEventuallyEq

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_3539 : aux_sym_138 (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_8146 : aux_sym_138 (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_2753 : aux_sym_138 (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → aux_sym_6424 M}

open Classical in
theorem nnreal_lem_35 (hL : AuxNs1729 p L) (e : ℕ) :
    aux_sym_10283 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (aux_sym_138 p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, aux_sym_3539, aux_sym_8146, aux_sym_2753]
  have h := nnreal_of_zmod_finset_lem p L (aux_sym_138 p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(eq_of_zmod_lem_126 p e _).1, nodes, hL.aux_sym_4357, aux_sym_8146] at h

theorem dist_le_lem_139 (hL : AuxNs1729 p L) (e : ℕ) (T : aux_sym_6093 M) : dist (T.aux_decl_135.aux_sym_228.aux_sym_347 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → aux_sym_6424 M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : aux_sym_10283 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.aux_decl_135.aux_sym_228.aux_sym_347 (1, 1) := by
    refine aux_eq_lem_16461 p _ z _ T.aux_decl_135 ![(0 : K), OnePoint.infty, (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [AuxStruct29.aux_sym_378, aux_sym_6093.aux_decl_135, aux_sym_6093.aux_decl_114, aux_sym_283]
    · fin_cases v <;> simp [aux_sym_6093.aux_decl_135, z]
  rw [← fib]
  conv_lhs => rw [← nnreal_lem_35 p hL e]
  refine (dist_sum_le_lem_6 p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end aux_sym_4249.aux_sym_1256.AuxNs1007
