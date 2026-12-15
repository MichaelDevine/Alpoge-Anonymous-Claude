import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmetic1248
import Proofs.CoreArithmetic.DeductionCoreArithmeticEqPart7
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.WittSubspace.DeductionWittSubspaceEqPart5

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

private theorem artin_galois_eq_lem_144 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((artinGaloisDef_230 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (artinGaloisDef_230 φ H h x)

private theorem artin_galois_eq_of_inf_place_galois_lem (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((infPlaceDef_14 K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem inf_place_finrank_card_eq_lem_2 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    IsCoreArithmeticEqPred2728 (artinGaloisDef_230 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (sumDef_206 (InfinitePlace M))
        (witt_subspace_mem_lem_448 _)) (Module.finrank K M) ∧
      cardDef_8 (artinGaloisDef_230 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (sumDef_206 (InfinitePlace M))
        (witt_subspace_mem_lem_448 _)) (Module.finrank K M) =
        (2 ^ (IsInfPlaceIdealExistsPred K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have h_ne_zero_hyp_852 : infPlaceDef_14 K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [artin_galois_eq_of_inf_place_galois_lem, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (infPlaceDef_14 K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have h_not_hyp_46 : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (infPlaceDef_14 K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [artin_galois_eq_of_inf_place_galois_lem]; exact hg⟩
  obtain ⟨h_step_hyp_49982, h_supp_finite_hyp_4, h_step_hyp_25968⟩ := card_eq_of_surj_prod_lem (infPlaceDef_14 K M σ) (Module.finrank K M) hn h_ne_zero_hyp_852
    (fun w => w.comap (algebraMap K M)) hc hsurj h_not_hyp_46
  have h_step_hyp_45094 : cardDef_8 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := h_step_hyp_25968
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ sumDef_206 (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let poly_coeff_nat_deg_mem_lem_2 : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have h_step_hyp_2834 : ∀ b, poly_coeff_nat_deg_mem_lem_2 b = ∑ x, b x := fun b => rfl
  have hex := core_arithmetic_prop_of_inj_surj_lem
    (artinGaloisDef_230 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (sumDef_206 (InfinitePlace M))
      (witt_subspace_mem_lem_448 _)) (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (sumDef_206 (InfinitePlace M)).subtype poly_coeff_nat_deg_mem_lem_2 Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [h_step_hyp_2834]⟩)
    (by
      intro b
      rw [h_step_hyp_2834]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (infPlaceDef_14 K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := artin_galois_eq_lem_144 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (sumDef_206 (InfinitePlace M))
        (witt_subspace_mem_lem_448 _) (Module.finrank K M) a
      rw [h_step_hyp_49982] at h
      exact h)
    h_step_hyp_49982 (one_pow _)
  obtain ⟨h_finite_hyp_14, hq⟩ := hex.2.2 h_supp_finite_hyp_4 (core_arithmetic_eq_lem_18576 _ hn).1
  refine ⟨h_finite_hyp_14, ?_⟩
  rw [(core_arithmetic_eq_lem_18576 _ hn).2, h_step_hyp_45094] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have h_step_hyp_26934 : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have primeSpectrumIdealDef_6 : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [h_step_hyp_26934]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at primeSpectrumIdealDef_6
      rw [primeSpectrumIdealDef_6, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at primeSpectrumIdealDef_6
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at primeSpectrumIdealDef_6
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast primeSpectrumIdealDef_6.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (IsInfPlaceIdealExistsPred K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [IsInfPlaceIdealExistsPred, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [IsInfPlaceIdealExistsPred, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [mvpoly_poly_tot_deg_le_lem_206] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
