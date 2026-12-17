import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_13314 : auxDef_8183 := by
  intro cl hK hSK aux_sym_10652 aux_sym_9857 h_step_54327 h_step_2826 k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have aux_sym_6199 := (hK k F X).2
  obtain ⟨inj, aux_sym_10976, -⟩ := aux_sym_10652 k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have aux_sym_5505 := (aux_sym_9857 k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.AuxNs2755 R → ∀ t, R.aux_decl_218 0 (Q.ι t) := fun R hR t => of_submodule_lem_39 (p := fun t => R.aux_decl_218 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.alg_hom_eq_lem_187] using R.aux_sym_1014 cl.aux_sym_7194 (R.aux_sym_1816 cl.fld_124 (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.aux_sym_3120 _ _ R 0 _ _ h h') (submodule_mem_lem_31 t)
  have lift : ∀ (n : ℤ) (E : AuxNs84 k F), ∀ t ∈ box (aux_sym_2217 k E) (aux_sym_2217 k E), aux_sym_2928 k F + E.aux_sym_377 ≤ n * (2 * aux_sym_2928 k F - 2) →
      Δ.aux_decl_218 i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ aux_sym_8373 X n n i, s' ≠ 0 ∧ P.aux_sym_61 (Q.ι s') = P.aux_sym_61 (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, h_step_25833⟩ := (aux_sym_6199 (n • X.K + 0 - E)).2.2.2.1 (by rw [aux_lem_22815, add_zero, aux_eq_lem_11932, cl.fld_1093]; omega)
    have mul : ∀ f ∈ aux_sym_2217 k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (aux_sym_6199 _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using h_step_25833
    have h4 : Q.i η ≠ 0 := by simpa using h_step_25833
    refine ⟨η ⊗ₜ η * t, ⟨aux_mem_lem_1640 mul mul ht, (aux_sym_5505 _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.aux_sym_1014 cl.aux_sym_7194 (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.alg_hom_eq_lem_187, h_step_25833, h2] at this
    · rw [map_mul, Q.alg_hom_eq_lem_187, mul_assoc, P.alg_hom_eq_lem_51 cl.aux_sym_7194 cl.fld_124 h4, cl.aux_sym_7194 _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.aux_iff_lem_967 hι).1 (reg P hP s)
  have high : P.aux_sym_61 (Q.ι s) ≤ 6 * aux_sym_2928 k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [finsupp_eq_lem_38]; omega) ((aux_sym_5505 _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (aux_sym_10976 3 s' (aux_lem_19508 le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, aux_eq_lem_11932, cl.fld_1093, Q.aux_sym_9579, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [finsupp_eq_lem_38]; omega) ((aux_sym_5505 _).1 hs.2) hι, fun aux_sym_8036 => ?_⟩
  obtain ⟨tan, cross⟩ := h_step_2826 k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP aux_sym_8036
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.aux_sym_1508 d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.aux_sym_61 (Q.ι s) → ∃ t ∈ box (aux_sym_2217 k (.single o (m + n) + .single y (2 * n)))
      (aux_sym_2217 k (.single o (m + n) + .single y (2 * n))),
        Δ.aux_decl_218 i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.aux_sym_61 (Q.ι t) = P.aux_sym_61 (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (aux_sym_5505 _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := h_step_54327 k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.aux_sym_61 (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, aux_sym_10106⟩ := lift 12 _ t ht (by rw [aux_lem_25787, finsupp_eq_lem_38, finsupp_eq_lem_38]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end aux_sym_5167.AuxNs6291.AuxNs417
