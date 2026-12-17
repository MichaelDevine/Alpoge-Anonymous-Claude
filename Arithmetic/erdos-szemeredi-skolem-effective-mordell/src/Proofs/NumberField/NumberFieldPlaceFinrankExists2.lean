module
public import Proofs.NumberField.NumberFieldFinrankSubmodule8
public import Proofs.NumberField.NumberFieldPlaceFinrankLe41
import all Proofs.NumberField.NumberFieldPlaceFinrankLe41

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain aux_sym_4157
open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096

theorem AuxNs6812.aux_lem_14362 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : AuxNs6812 E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (aux_sym_1264 : ∀ v s t, N v (s + t) ≤ N v s + N v t) (aux_sym_2955 : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      AuxStruct253 E Λ N ((aux_sym_1727 G b : ℕ) * ((discr F).natAbs : ℝ) ^ aux_sym_1727 G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (linearMapDef_75 h)
  have h_step_38414 : finrank F E = m := by simpa using Module.finrank_eq_card_basis (linearMapDef_75 h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, h_step_40667, h_step_26681, h_step_32698⟩ :=
    AuxNs3460.finrank_le_of_number_field_submodule_lem hG hd (h_step_38414 ▸ hm) (finsetSumDef_53 h aux_sym_1264 aux_sym_2955) (aux_lem_7591 h)
      (submodule_eq_lem_28 h)
  subst h_step_38414
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, h_step_26681, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ submoduleComapDef_5 E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := h_step_40667 a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_32698 (le_of_place_lem_27 aux_sym_1264 aux_sym_2955 v _)

end aux_sym_5167.aux_sym_3096
