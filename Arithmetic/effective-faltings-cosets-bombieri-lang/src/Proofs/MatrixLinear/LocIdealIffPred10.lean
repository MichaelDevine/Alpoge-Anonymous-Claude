module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

section
variable {L : Type} [Field L] [NumberField L]

def IsIdealIffPred10 (w : CoreArithmeticInjNs2 L) (γ : L ≃ₐ[ℚ] L) : Ideal (𝓞 L) :=
  w.asIdeal.comap (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L)

theorem ideal_iff_lem_118 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} {x : 𝓞 L} :
    x ∈ IsIdealIffPred10 w γ ↔ RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal := Iff.rfl

theorem ideal_mem_lem_154 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} {n : ℕ} {x : 𝓞 L}
    (hx : x ∈ IsIdealIffPred10 w γ ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  Ideal.mem_comap.mp (Ideal.le_comap_pow (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L) n hx)

theorem matrix_linear_eq_lem_4882 (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ.symm x) = x :=
  RingOfIntegers.ext (γ.apply_symm_apply (x : L))

theorem matrix_linear_eq_lem_1544 (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ.symm (RingOfIntegers.mapAlgEquiv γ x) = x :=
  RingOfIntegers.ext (γ.symm_apply_apply (x : L))

theorem prime_eq_lem_176 (w : CoreArithmeticInjNs2 L) (γ : L ≃ₐ[ℚ] L) : Prime (IsIdealIffPred10 w γ) := by
  haveI := w.isPrime
  refine Ideal.prime_of_isPrime ?_ (Ideal.comap_isPrime _ _)
  intro hbot
  obtain ⟨z, hz, h_step_hyp_21172⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h1 : RingOfIntegers.mapAlgEquiv γ.symm z ∈ IsIdealIffPred10 w γ := by
    rw [ideal_iff_lem_118, matrix_linear_eq_lem_4882]; exact hz
  rw [hbot, Ideal.mem_bot] at h1
  apply h_step_hyp_21172
  rw [← matrix_linear_eq_lem_4882 γ z, h1, map_zero]

theorem ideal_mem_lem_48 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (h : IsIdealIffPred10 w γ = w.asIdeal)
    {n : ℕ} {x : 𝓞 L} (hx : x ∈ w.asIdeal ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  ideal_mem_lem_154 (by rw [h]; exact hx)

theorem ideal_eq_lem_478 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (h : IsIdealIffPred10 w γ = w.asIdeal) :
    IsIdealIffPred10 w γ.symm = w.asIdeal := by
  ext x
  rw [ideal_iff_lem_118]
  nth_rewrite 1 [← h]
  rw [ideal_iff_lem_118, matrix_linear_eq_lem_4882]

theorem matrix_linear_le_of_ideal_lem_60 (w : CoreArithmeticInjNs2 L) {a b : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ n : ℕ, a ∈ w.asIdeal ^ n → b ∈ w.asIdeal ^ n) : w.intValuation b ≤ w.intValuation a := by
  have matrix_linear_eq_lem_5150 := (WithZero.exp_log (w.intValuation_ne_zero a ha)).symm
  set m := WithZero.log (w.intValuation a)
  have hm : m ≤ 0 := by
    have := w.intValuation_le_one a
    rw [matrix_linear_eq_lem_5150, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  have hn : (-((-m).toNat : ℤ)) = m := by omega
  have hle : w.intValuation a ≤ WithZero.exp (-((-m).toNat : ℤ)) := by rw [hn, ← matrix_linear_eq_lem_5150]
  have hb := (w.intValuation_le_pow_iff_mem b _).mpr (h _ ((w.intValuation_le_pow_iff_mem a _).mp hle))
  rw [hn, ← matrix_linear_eq_lem_5150] at hb
  exact hb

theorem matrix_linear_eq_of_ideal_lem_48 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (h : IsIdealIffPred10 w γ = w.asIdeal) : WittSubspacePointsNs4 w γ := by
  have hint : ∀ a : 𝓞 L, w.intValuation (RingOfIntegers.mapAlgEquiv γ a) = w.intValuation a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero]
    have ha' : RingOfIntegers.mapAlgEquiv γ a ≠ 0 := by
      intro h0
      apply ha
      rw [← matrix_linear_eq_lem_1544 γ a, h0, map_zero]
    refine le_antisymm (matrix_linear_le_of_ideal_lem_60 w ha fun n hn =>
      ideal_mem_lem_48 h hn) (matrix_linear_le_of_ideal_lem_60 w ha' fun n hn => ?_)
    rw [← matrix_linear_eq_lem_1544 γ a]
    exact ideal_mem_lem_48 (ideal_eq_lem_478 h) hn
  intro y
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have e1 : ∀ c : 𝓞 L, γ (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (RingOfIntegers.mapAlgEquiv γ c) :=
    fun _ => rfl
  rw [map_div₀, e1, e1, map_div₀, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.valuation_of_algebraMap, w.valuation_of_algebraMap, hint, hint]

theorem witt_subspace_le_of_fin_place_lem_2 (w : CoreArithmeticInjNs2 L) {q : ℕ} (hq : q ≠ 0) (N : ℤ) :
    ∃ M : ℕ, ∀ x : 𝓞 L, x ∈ w.asIdeal ^ M → ArtinGaloisNs3068 w q N (x : L) := by
  have core_arithmetic_eq_lem_15176 : w.valuation L ((q : L) ^ N) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq))
  refine ⟨(WithZero.log (w.valuation L ((q : L) ^ N))).natAbs, fun x hx => ?_⟩
  unfold ArtinGaloisNs3068
  rw [show (x : L) = algebraMap (𝓞 L) L x from rfl, w.valuation_of_algebraMap,
    ← WithZero.exp_log core_arithmetic_eq_lem_15176]
  refine ((w.intValuation_le_pow_iff_mem x _).mpr hx).trans (WithZero.exp_le_exp.mpr ?_)
  rcases Int.natAbs_eq (WithZero.log (w.valuation L ((q : L) ^ N))) with h | h <;> omega

theorem prod_mem_lem_16 {R κ : Type} [CommRing R] (I : Ideal R) (s : Finset κ) (f : κ → R)
    (h : ∀ k ∈ s, f k - 1 ∈ I) : (∏ k ∈ s, f k) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun k hk => by rw [Ideal.Quotient.eq.mpr (h k hk), map_one]

end

theorem matrix_linear_eq_lem_1274 : IsCoreArithmeticEqPred2706 := by
  intro hI L _ _ _ ι _ Φ w q N hq
  classical
  obtain ⟨M, hM⟩ := witt_subspace_le_of_fin_place_lem_2 w hq.1.ne_zero (N : ℤ)
  let CoreArithmeticNs3170 : (L ≃ₐ[ℚ] L) → Prop := fun γ => ∃ d : L ≃ₐ[ℚ] L, WittSubspacePointsNs4 w d ∧ d (Φ.ρ Φ.i₀) = γ (Φ.ρ Φ.i₀)
  have h_step_hyp_50286 : ∀ γ γ', IsIdealIffPred10 w γ' = IsIdealIffPred10 w γ → CoreArithmeticNs3170 γ' → CoreArithmeticNs3170 γ := by
    rintro γ γ' hP ⟨d, hd, h_norm_le_hyp_120⟩
    have hδ : IsIdealIffPred10 w (γ'.symm.trans γ) = w.asIdeal := by
      ext x
      have e1 : RingOfIntegers.mapAlgEquiv (γ'.symm.trans γ) x =
          RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ'.symm x) := RingOfIntegers.ext rfl
      rw [ideal_iff_lem_118, e1, ← ideal_iff_lem_118, ← hP, ideal_iff_lem_118, matrix_linear_eq_lem_4882]
    have hk := matrix_linear_eq_of_ideal_lem_48 hδ
    refine ⟨d.trans (γ'.symm.trans γ), fun y => ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hk, hd]
    · rw [AlgEquiv.trans_apply, h_norm_le_hyp_120, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  let S : Finset (Ideal (𝓞 L)) := Finset.univ.image (IsIdealIffPred10 w)
  have h_mem_hyp_2586 : ∀ P ∈ S, Prime (id P) := by
    intro P hP
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hP
    exact prime_eq_lem_176 w γ
  obtain ⟨e, he⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => M) h_mem_hyp_2586
    (fun _ _ _ _ h => h) (fun P => if ∃ γ, CoreArithmeticNs3170 γ ∧ IsIdealIffPred10 w γ = P.1 then 1 else 0)
  have hmem : ∀ γ, IsIdealIffPred10 w γ ∈ S := fun γ => Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  have h_step_hyp_58940 : ∀ γ, CoreArithmeticNs3170 γ → RingOfIntegers.mapAlgEquiv γ e - 1 ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (IsIdealIffPred10 w γ) (hmem γ)
    rw [if_pos ⟨γ, hγ, rfl⟩] at h1
    have h2 := ideal_mem_lem_154 h1
    rwa [map_sub, map_one] at h2
  have h_step_hyp_23802 : ∀ γ, ¬ CoreArithmeticNs3170 γ → RingOfIntegers.mapAlgEquiv γ e ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (IsIdealIffPred10 w γ) (hmem γ)
    rw [if_neg (fun ⟨γ', hγ', hP⟩ => hγ (h_step_hyp_50286 γ γ' hP hγ')), sub_zero] at h1
    exact ideal_mem_lem_154 h1
  let F : ι → Finset (L ≃ₐ[ℚ] L) := fun i => Finset.univ.filter fun γ => γ (Φ.ρ Φ.i₀) = Φ.ρ i
  let y : ι → L := fun i => if ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then
    algebraMap (𝓞 L) L (∏ γ ∈ F i, RingOfIntegers.mapAlgEquiv γ e) else 0
  have hequiv : ∀ (γ' : L ≃ₐ[ℚ] L) i j, γ' (Φ.ρ i) = Φ.ρ j → γ' (y i) = y j := by
    intro γ' i j hij
    have hji : γ'⁻¹ (Φ.ρ j) = Φ.ρ i := by
      rw [← hij, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        obtain ⟨γ, hγ⟩ := hi
        exact ⟨γ' * γ, by rw [AlgEquiv.mul_apply, hγ, hij]⟩
      simp only [y, if_pos hi, if_pos hj, map_prod]
      refine Finset.prod_nbij' (fun γ => γ' * γ) (fun δ => γ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        rw [AlgEquiv.mul_apply, hγ, hij]
      · intro δ hδ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        rw [AlgEquiv.mul_apply, hδ, hji]
      · intro γ _
        exact inv_mul_cancel_left γ' γ
      · intro δ _
        exact mul_inv_cancel_left γ' δ
      · intro γ _
        rfl
    · have hj : ¬ ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ'⁻¹ * δ, by rw [AlgEquiv.mul_apply, hδ, hji]⟩
      simp only [y, if_neg hi, if_neg hj, map_zero]
  obtain ⟨a, IsPolyCoeffNatDegLePred6, ha⟩ := hI L ι Φ y hequiv
  refine ⟨a, IsPolyCoeffNatDegLePred6, fun i => ⟨fun h_step_hyp_47996 => ?_, fun h_norm_le_hyp_172 => ?_⟩⟩
  · obtain ⟨d, hd, hdi⟩ := h_step_hyp_47996
    have hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i := ⟨d, hdi⟩
    rw [ha i]
    simp only [y, if_pos hi]
    rw [← map_one (algebraMap (𝓞 L) L), ← map_sub]
    refine hM _ (prod_mem_lem_16 _ _ _ fun γ hγ => h_step_hyp_58940 γ ⟨d, hd, ?_⟩)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [hdi, hγ]
  · rw [ha i]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · simp only [y, if_pos hi]
      refine hM _ ?_
      obtain ⟨γ, hγ⟩ := hi
      have h_mem_hyp_414 : γ ∈ F i := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ
      rw [← Finset.mul_prod_erase _ _ h_mem_hyp_414]
      exact Ideal.mul_mem_right _ _ (h_step_hyp_23802 γ fun ⟨d, hd, h_ne_hyp_162⟩ => h_norm_le_hyp_172 ⟨d, hd, h_ne_hyp_162.trans hγ⟩)
    · simp only [y, if_neg hi]
      unfold ArtinGaloisNs3068
      rw [map_zero]
      exact zero_le'

end Arithmetic2.WittSubspaceWeightNs10.Loc
