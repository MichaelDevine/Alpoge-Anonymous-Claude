module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly17

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

section AuxNs4263

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem eq_of_sum_lem_36 {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : sumDef_230 p y h = c := by
  unfold sumDef_230
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem trace_eq_lem_13 {K L : Type} [Field K] [Field L] [Algebra K L]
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

theorem trace_eq_lem_74 {x : F} (hx : auxDef_12956 k x) [aux_sym_6047 k k⟮x⟯] (w : k⟮x⟯)
    (hwK : auxDef_12956 k w) (h_step_35565 : auxDef_12956 k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (primeDef_79 p (w : F) h) = primeDef_79 p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := sum_eq_lem_833 p h_step_35565 h
  have hcx : sumDef_230 p (w : F) h = c :=
    eq_of_sum_lem_36 p (sum_eq_lem_833 p h_step_35565 h) hc
  have aux_sym_6778 : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p, Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_eq_lem_13, mul_comm]
  have hu := sum_eq_lem_833 p hwK (Algebra.trace k⟮x⟯ F h)
  unfold primeDef_79
  rw [eq_of_sum_lem_36 p hu aux_sym_6778, hcx]

end AuxNs4263

end AuxNs4718
