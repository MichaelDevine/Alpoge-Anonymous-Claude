module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq8

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
  {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι)

private theorem alg_hom_aeval_of_mvpoly_lem_5 {m : ℕ} {G : MvPolynomial ι B} (hG : G.IsHomogeneous m) :
    aeval (fun a => (auxDef_4159 B T hy o a : T ⊗[B] aux_sym_2624 B y)) (map (algebraMap B T) G) =
      1 ⊗ₜ linearMapDef_50 B y o m ⟨aeval y G, aux_iff_lem_1640.2 ⟨G, hG, rfl⟩⟩ := by
  rw [aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (R := B) (A := T)]
  refine ((comp_aeval_apply (f := fun a => (auxDef_6989 B hy o a : aux_sym_2624 B y)) _ G).symm.trans ?_)
  congr 1
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, comp_aeval_apply]
  change aeval (fun a => y a / y o) G = aeval y G / y o ^ m
  simp_rw [div_eq_inv_mul, aeval_lem_22 hG, inv_pow]

private theorem aux_iff_lem_1274 (m : ℕ) (z : T ⊗[B] aux_sym_2624 B y) :
    z ∈ LinearMap.range ((linearMapDef_50 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (auxDef_4159 B T hy o a : T ⊗[B] aux_sym_2624 B y)) G = z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul t s =>
      obtain ⟨_, hs⟩ := s
      obtain ⟨G, hG, rfl⟩ := aux_iff_lem_1640.1 hs
      refine ⟨C t * map (algebraMap B T) G, (hG.map _).C_mul t, ?_⟩
      rw [map_mul, aeval_C, alg_hom_aeval_of_mvpoly_lem_5 hy o hG, LinearMap.baseChange_tmul,
        ← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      obtain ⟨G, hG, h_step_4985⟩ := hw
      obtain ⟨G', hG', h_step_43912⟩ := hw'
      exact ⟨G + G', hG.add hG', by rw [map_add, h_step_4985, h_step_43912, map_add]⟩
  · rintro ⟨G, hG, rfl⟩
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hm : (monomial d (1 : B)).IsHomogeneous m := isHomogeneous_monomial 1 <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    rw [← mul_one (G.coeff d), ← C_mul_monomial, map_mul, aeval_C, ← map_one (algebraMap B T),
      ← map_monomial, alg_hom_aeval_of_mvpoly_lem_5 hy o hm, ← Algebra.smul_def, smul_tmul', smul_eq_mul,
      mul_one, ← LinearMap.baseChange_tmul]
    exact LinearMap.mem_range_self _ _

theorem aux_lem_17089 : mvpolyLinearMapAevalDef_2 := by
  intro B K ι T _ _ _ _ _ y hy o m z
  refine ⟨aux_iff_lem_1274 hy o m z, fun hz c => ?_⟩
  obtain ⟨G, hG, rfl⟩ := (aux_iff_lem_1274 hy o m z).1 hz
  rw [← aeval_lem_22 hG, subalgebraDef_21, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, by simp [mul_comm]⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
