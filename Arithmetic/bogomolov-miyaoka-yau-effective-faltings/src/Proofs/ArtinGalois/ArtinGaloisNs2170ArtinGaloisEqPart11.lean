module
public import Proofs.ArtinGalois.ArtinGaloisNs2170SumExistsPred154

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

section MatrixLinearNs1722

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_of_sum_lem_36 {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : IsSumExistsPred152 p y h = c := by
  unfold IsSumExistsPred152
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_of_separable_lem_2 {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem artin_galois_eq_lem_8344 {x : F} (hx : IsDerivCoeffExistsPred2 k x) [CoreArithmeticNs2252 k k⟮x⟯] (w : k⟮x⟯)
    (hwK : IsDerivCoeffExistsPred2 k w) (h_step_hyp_40286 : IsDerivCoeffExistsPred2 k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (primeDef_122 p (w : F) h) = primeDef_122 p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := artin_galois_prop_of_sum_lem_68 p h_step_hyp_40286 h
  have hcx : IsSumExistsPred152 p (w : F) h = c :=
    artin_galois_eq_of_sum_lem_36 p (artin_galois_prop_of_sum_lem_68 p h_step_hyp_40286 h) hc
  have matrix_linear_mem_lem_1702 : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p, Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, artin_galois_eq_of_separable_lem_2, mul_comm]
  have hu := artin_galois_prop_of_sum_lem_68 p hwK (Algebra.trace k⟮x⟯ F h)
  unfold primeDef_122
  rw [artin_galois_eq_of_sum_lem_36 p hu matrix_linear_mem_lem_1702, hcx]

end MatrixLinearNs1722

end ArtinGaloisNs2170
