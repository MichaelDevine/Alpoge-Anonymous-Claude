module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace GaloisNumberFieldNs88

variable [IsGalois K L]

theorem card_mem_of_ideal_lem_2 {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem mem_of_ideal_alg_hom_lem_4 {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime]
    (aux_sym_6589 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) : (Q, σ ^ j) ∈ idealAlgHomCardDef_3 (L := L) v j := by
  refine ⟨hQ, aux_sym_6589, fun y => ?_⟩
  have h := card_mem_of_ideal_lem_2 hσ j y
  rwa [show Q.under (𝓞 K) = v.asIdeal from aux_sym_6589] at h

theorem mem_of_ideal_lem {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {Q : Ideal (𝓞 L)}
    {g τ : Gal(L/K)} (hg : (Q, g) ∈ idealAlgHomCardDef_3 (L := L) v j)
    (hτ : (Q, τ) ∈ idealAlgHomCardDef_3 (L := L) v j) : g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg.2.2 (τ⁻¹ • x)) (hτ.2.2 (τ⁻¹ • x))

theorem aux_mem_lem_20 {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {x : Ideal (𝓞 L) × Gal(L/K)}
    (hx : x ∈ idealAlgHomCardDef_3 (L := L) v j) {h : Gal(L/K)} (hh : h ∈ x.1.inertia Gal(L/K)) :
    (x.1, h * x.2) ∈ idealAlgHomCardDef_3 (L := L) v j := by
  refine ⟨hx.1, hx.2.1, fun y => ?_⟩
  have h2 := add_mem (hh (x.2 • y)) (hx.2.2 y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

end GaloisNumberFieldNs88

theorem complex_eq_of_galois_lem [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : aux_sym_851 K)
    (hc : galoisIdealComplexDef ψ c) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    complexSumDef_3 (fun g => (ψ g : ℂ)) v j = c.toFun v.asIdeal ^ j := by
  classical
  simp only [complexSumDef_3]
  set S := idealAlgHomCardDef_3 (L := L) v j with h_step_38171
  have h_step_39743 : S.Finite := by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod
      (Set.finite_univ (α := Gal(L/K)))).subset ?_
    rintro ⟨Q, g⟩ ⟨hQ, aux_sym_6589, -⟩
    exact ⟨⟨hQ, ⟨aux_sym_6589.symm⟩⟩, Set.mem_univ _⟩
  have h_step_45363 := v.isMaximal
  obtain ⟨Q₀, h_step_13217, h_step_45368⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ₀, h_step_36334⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q₀
  have h_step_27533 : (Q₀, σ₀ ^ j) ∈ S := GaloisNumberFieldNs88.mem_of_ideal_alg_hom_lem_4 h_step_45368.over.symm h_step_36334 j
  have hcard : (S.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem h_step_27533 h_step_39743)
  set F := h_step_39743.toFinset with h_step_29193
  have hmaps : ∀ x ∈ F, Prod.fst x ∈ F.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  have key : ∀ Q ∈ F.image Prod.fst, ∑ x ∈ F with x.1 = Q, (ψ x.2 : ℂ) =
      ∑ x ∈ F with x.1 = Q, c.toFun v.asIdeal ^ j := by
    intro Q hQ
    obtain ⟨x₀, h_step_34163, rfl⟩ := Finset.mem_image.mp hQ
    have hx₀ : x₀ ∈ S := h_step_39743.mem_toFinset.mp h_step_34163
    haveI : x₀.1.IsPrime := hx₀.1
    have h_step_31812 : x₀.1.under (𝓞 K) = v.asIdeal := hx₀.2.1
    haveI : x₀.1.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under x₀.1 (by rw [h_step_31812]; exact h_step_45363)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) x₀.1
    have hrec := hc x₀.1 σ hσ
    rw [h_step_31812] at hrec
    have hτ : (x₀.1, σ ^ j) ∈ S := GaloisNumberFieldNs88.mem_of_ideal_alg_hom_lem_4 hx₀.2.1 hσ j
    by_cases aux_sym_8846 : ∀ g ∈ x₀.1.inertia Gal(L/K), ψ g = 1
    · rw [if_pos aux_sym_8846] at hrec
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
      have hxS : (x₀.1, x.2) ∈ S := by rw [← hxQ]; exact h_step_39743.mem_toFinset.mp hxF
      have h1 := aux_sym_8846 _ (GaloisNumberFieldNs88.mem_of_ideal_lem hxS hτ)
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h1
      rw [hrec, h1, Units.val_pow_eq_pow_val]
    · rw [if_neg aux_sym_8846] at hrec
      rw [hrec, zero_pow (by omega), Finset.sum_const_zero]
      push_neg at aux_sym_8846
      obtain ⟨h₀, hh₀, hψ⟩ := aux_sym_8846
      have h_step_45126 : ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) =
          ∑ x ∈ F with x.1 = x₀.1, (ψ h₀ : ℂ) * (ψ x.2 : ℂ) := by
        refine Finset.sum_nbij' (fun x => (x.1, h₀⁻¹ * x.2)) (fun x => (x.1, h₀ * x.2))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_step_39743.mem_toFinset.mpr ?_, hxQ⟩
          exact GaloisNumberFieldNs88.aux_mem_lem_20 (h_step_39743.mem_toFinset.mp hxF) (hxQ ▸ inv_mem hh₀)
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_step_39743.mem_toFinset.mpr ?_, hxQ⟩
          exact GaloisNumberFieldNs88.aux_mem_lem_20 (h_step_39743.mem_toFinset.mp hxF) (hxQ ▸ hh₀)
        · intro x _
          simp
        · intro x _
          simp
        · intro x _
          simp
      have ha : (ψ h₀ : ℂ) ≠ 1 := fun h => hψ (Units.val_eq_one.mp h)
      rw [← Finset.mul_sum] at h_step_45126
      have h2 : ((ψ h₀ : ℂ) - 1) * ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) = 0 := by
        rw [sub_mul, one_mul, ← h_step_45126, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
  have hsum : ∑ᶠ x ∈ S, (ψ x.2 : ℂ) = S.ncard * c.toFun v.asIdeal ^ j := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_step_39743, Set.ncard_eq_toFinset_card S h_step_39743, ← h_step_29193,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

end aux_sym_10207.AuxNs135
