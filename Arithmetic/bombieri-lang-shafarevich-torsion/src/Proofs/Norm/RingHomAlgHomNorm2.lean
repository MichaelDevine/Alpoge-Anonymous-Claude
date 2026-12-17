import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly5
import Proofs.Polynomial.PolyLocalRingAlgHom2
set_option autoImplicit false

namespace aux_sym_4033

theorem aux_lem_19247 : auxDef_3446 → algHomComapDef_2 := by
  intro desc k K _ _ _ _ p m τ s m0 s0 h_step_23458
  obtain ⟨M, f, aux_sym_1305, hσ, e⟩ := aux_sym_5200.norm (K := K) s0
  choose σ hσ using hσ
  refine ⟨m * (M.card + 1), f, aux_sym_1305, fun O Z h => ?_⟩
  obtain ⟨h_step_47882, e₀⟩ := aux_sym_5200.ext (L := AlgebraicClosure K) O
  have n : ∀ i, s * algebraMap K _ (aux_sym_62 τ i) ≠ 0 := fun i => mul_ne_zero s0 ((map_ne_zero _).2 (Fin.cases one_ne_zero h_step_23458 i))
  have c : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (h_step_47882.comap (g : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun g => by
    rw [← e₀]
    ext x
    show g (algebraMap K _ x) ∈ h_step_47882 ↔ algebraMap K _ x ∈ h_step_47882
    rw [g.commutes]
  have : Finite {t // t ∈ M} := M.finite_toSet
  obtain ⟨ρ, fr, hρ⟩ := desc k K (AlgebraicClosure K) (Fin (p + 1) ⊕ {t // t ∈ M}) p m O Z τ
    (Sum.elim (fun _ => h_step_47882) fun t => h_step_47882.comap (σ t.1 t.2 : AlgebraicClosure K →+* AlgebraicClosure K))
    (Sum.elim (fun i => s * algebraMap K _ (aux_sym_62 τ i)) fun _ => s * algebraMap K _ (aux_sym_62 τ 0)) m0 (by
      rintro (i | t)
      exacts [⟨e₀, n i, h _ e₀ i⟩, ⟨c _, n 0, h _ (c _) 0⟩])
  refine ⟨ρ, fr, fun i => ?_⟩
  have a : s * algebraMap K _ (aux_sym_62 τ i) * algebraMap K _ ρ ^ m ∈ h_step_47882 := hρ (.inl i)
  have b := aux_sym_5200.pm h_step_47882 (algebraMap K _ ρ ^ m) M fun t ht => by
    have q : σ t ht (s * algebraMap K _ 1 * algebraMap K _ ρ ^ m) ∈ h_step_47882 := hρ (.inr ⟨t, ht⟩)
    rwa [map_one, mul_one, map_mul, map_pow, AlgEquiv.commutes, hσ] at q
  rw [← e₀]
  show algebraMap K (AlgebraicClosure K) _ ∈ h_step_47882
  rw [map_mul, map_mul, map_pow, e, pow_mul, pow_succ]
  convert neg_mem (mul_mem a b) using 1
  ring

end aux_sym_4033
