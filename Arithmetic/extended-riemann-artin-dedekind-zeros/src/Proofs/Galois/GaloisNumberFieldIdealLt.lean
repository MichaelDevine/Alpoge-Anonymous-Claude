import Mathlib
import Proofs.Galois.GaloisNumberFieldPlace25

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

namespace AuxNs6527

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem ideal_comap_lt_of_subgroup_lem (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
      (∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ∧ π ^ orderOf σ = 1 ∧
      (∀ Q Q', ∃ i : ℕ, (π ^ i) Q = Q') ∧
      Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} ∧
      0 < idealCardDef K M p ∧ idealCardDef K M p ∣ orderOf σ := by
  classical
  have := hp
  set g := galRestrict (𝓞 K) K M (𝓞 M) with hg
  have hcomp : ∀ (τ₁ τ₂ : Gal(M/K)) (Q : Ideal (𝓞 M)),
      Q.comap (g (τ₁ * τ₂)) = (Q.comap (g τ₁)).comap (g τ₂) := by
    intro τ₁ τ₂ Q
    ext x
    simp [Ideal.mem_comap, map_mul, AlgEquiv.mul_apply]
  have aux_sym_3753 : ∀ Q : Ideal (𝓞 M), Q.comap (g 1) = Q := by
    intro Q
    ext x
    simp [Ideal.mem_comap, map_one, AlgEquiv.one_apply]
  have hmem : ∀ (τ : Gal(M/K)) (Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}),
      (Q.1.comap (g τ)).IsMaximal ∧ (Q.1.comap (g τ)).under (𝓞 K) = p := by
    rintro τ ⟨Q, h_step_30683, rfl⟩
    have := h_step_30683
    refine ⟨Ideal.comap_isMaximal_of_surjective _ (g τ).surjective, ?_⟩
    ext x
    simp [Ideal.under_def, Ideal.mem_comap, AlgEquiv.commutes]
  let φ : Gal(M/K) → {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} →
      {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    fun τ Q => ⟨Q.1.comap (g τ), hmem τ Q⟩
  have h_step_41744 : ∀ τ₁ τ₂ Q, φ (τ₁ * τ₂) Q = φ τ₂ (φ τ₁ Q) :=
    fun τ₁ τ₂ Q => Subtype.ext (hcomp τ₁ τ₂ Q.1)
  have h_step_51254 : ∀ Q, φ 1 Q = Q := fun Q => Subtype.ext (aux_sym_3753 Q.1)
  let π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    { toFun := φ σ
      invFun := φ σ⁻¹
      left_inv := fun Q => by rw [← h_step_41744, mul_inv_cancel, h_step_51254]
      right_inv := fun Q => by rw [← h_step_41744, inv_mul_cancel, h_step_51254] }
  have aux_sym_5406 : ∀ (i : ℕ) Q, (π ^ i) Q = φ (σ ^ i) Q := by
    intro i
    induction i with
    | zero => intro Q; rw [pow_zero, pow_zero, h_step_51254]; rfl
    | succ i ih =>
      intro Q
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ', h_step_41744]
      rfl
  have hn : 0 < orderOf σ := orderOf_pos σ
  have h_step_24119 : π ^ orderOf σ = 1 := by
    refine Equiv.ext fun Q => ?_
    rw [aux_sym_5406, pow_orderOf_eq_one, h_step_51254, Equiv.Perm.one_apply]
  have h_step_11660 : ∀ Q Q' : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
      ∃ i : ℕ, (π ^ i) Q = Q' := by
    intro Q Q'
    have hQ : Q.1 ∈ Ideal.primesOver p (𝓞 M) := ⟨Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩
    have hQ' : Q'.1 ∈ Ideal.primesOver p (𝓞 M) := ⟨Q'.2.1.isPrime, ⟨Q'.2.2.symm⟩⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K M (𝓞 M) hQ hQ'
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ τ)
    refine ⟨(j % (orderOf σ : ℤ)).toNat, Subtype.ext ?_⟩
    rw [aux_sym_5406]
    show Q.1.comap (g (σ ^ (j % (orderOf σ : ℤ)).toNat)) = Q'.1
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne')),
      zpow_mod_orderOf, hτ]
  obtain ⟨Q₀, h_step_13217, h_step_52415⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) p
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
      exact bot_le)
  let q₀ : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := ⟨Q₀, h_step_13217, h_step_52415⟩
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    refine Finite.of_surjective (fun i : Fin (orderOf σ) => (π ^ (i : ℕ)) q₀) ?_
    intro Q'
    obtain ⟨i, hi⟩ := h_step_11660 q₀ Q'
    refine ⟨⟨i % orderOf σ, Nat.mod_lt _ hn⟩, ?_⟩
    show (π ^ (i % orderOf σ)) q₀ = Q'
    rw [aux_sym_5406, pow_mod_orderOf, ← aux_sym_5406, hi]
  have hdvd : Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} ∣ orderOf σ := by
    have h_step_9405 : MulAction.orbit (Subgroup.zpowers π) q₀ = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := h_step_11660 q₀ Q
      exact ⟨⟨π ^ i, Subgroup.npow_mem_zpowers π i⟩, hi⟩
    have h1 := MulAction.index_stabilizer (Subgroup.zpowers π) q₀
    rw [h_step_9405, Set.ncard_univ] at h1
    rw [← h1]
    refine (Subgroup.index_dvd_card _).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one h_step_24119
  refine ⟨π, fun Q => rfl, h_step_24119, h_step_11660, hfin, ?_, hdvd⟩
  have : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := ⟨q₀⟩
  unfold idealCardDef
  exact Nat.card_pos (α := {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})

end AuxNs6527

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
