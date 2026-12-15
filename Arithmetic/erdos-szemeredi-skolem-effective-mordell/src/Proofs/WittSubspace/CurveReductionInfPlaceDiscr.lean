module
public import Proofs.MatrixLinear.MatrixLinearNs1396MatrixLinearEq
public import Proofs.WittSubspace.CurveReductionWittSubspaceLePart2
import all Proofs.WittSubspace.CurveReductionWittSubspaceLePart2

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

theorem MatrixLinearNs2876.inf_place_discr_finrank_exists_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : MatrixLinearNs2876 E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (matrix_linear_le_lem_250 : ∀ v s t, N v (s + t) ≤ N v s + N v t) (supp_deg_mem_lem : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      ArtinGaloisNs2306 E Λ N ((jump G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (wittSubspaceDef_600 h)
  have h_step_hyp_43500 : finrank F E = m := by simpa using Module.finrank_eq_card_basis (wittSubspaceDef_600 h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, h_step_hyp_46074, h_le_hyp_7460, h_le_hyp_9172⟩ :=
    MatrixLinearNs1396.finrank_exists_of_submodule_lem_2 hG hd (h_step_hyp_43500 ▸ hm) (wittSubspaceDef_424 h matrix_linear_le_lem_250 supp_deg_mem_lem) (witt_subspace_eq_lem_802 h)
      (submodule_eq_lem_212 h)
  subst h_step_hyp_43500
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, h_le_hyp_7460, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ submoduleSubmoduleDef_10 E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := h_step_hyp_46074 a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right h_le_hyp_9172 (witt_subspace_le_of_inf_place_lem_10 matrix_linear_le_lem_250 supp_deg_mem_lem v _)

end Arithmetic2.CurveReduction
