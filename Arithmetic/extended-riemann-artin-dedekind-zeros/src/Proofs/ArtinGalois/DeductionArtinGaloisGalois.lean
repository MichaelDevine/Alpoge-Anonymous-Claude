import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart5
import Proofs.ArtinGalois.DeductionIdealCoprimeExists
import Proofs.ArtinGalois.DeductionArtinGaloisIff
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart15

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem artin_galois_prop_of_galois_ideal_lem_10 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < cardIdealDef_2 K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : cardIdealDef_2 K L m ∣ k) : IsIdealCoprimeIdealExistsPred K L m (q ^ k) ⊤ := by
  have hfin : Finite (WittSubspaceNs4.IdealCoprimeStruct K L m) :=
    Nat.finite_of_card_ne_zero (by rw [WittSubspaceNs4.card_eq_lem_450]; omega)
  have := WittSubspaceNs4.artin_galois_eq_lem_6314 K L m
  let s : WittSubspaceNs4.idealDef_70 K m := ⟨q, hq⟩
  have hfo : ∀ y : WittSubspaceNs4.IdealCoprimeStruct K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have h_card_eq_hyp_72 : Nat.card (WittSubspaceNs4.IdealCoprimeStruct K L m)ˣ = cardIdealDef_2 K L m := by
    rw [← WittSubspaceNs4.card_eq_lem_450 K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : WittSubspaceNs4.IdealCoprimeStruct K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((WittSubspaceNs4.artinGaloisDef_658 K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((WittSubspaceNs4.artinGaloisDef_658 K L m).mk' s)).unit ^ cardIdealDef_2 K L m = 1 := by
      rw [← h_card_eq_hyp_72]
      exact pow_card_eq_one'
    have h2 : ((WittSubspaceNs4.artinGaloisDef_658 K L m).mk' s) ^ cardIdealDef_2 K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (WittSubspaceNs4.artinGaloisDef_658 K L m).mk' (s ^ k) = (WittSubspaceNs4.artinGaloisDef_658 K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : IsIdealCoprimeIdealExistsPred K L m (s ^ k).1 (1 : WittSubspaceNs4.idealDef_70 K m).1 :=
    (Con.eq (WittSubspaceNs4.artinGaloisDef_658 K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem ideal_coprime_iff_of_galois_lem (hH : DiffNormStruct) (h₁ : GaloisIdealFinrankStruct6)
    (h₂ : GaloisIdealFinrankStruct8) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IsInfPlaceIdealIdealExistsPred K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (idealIdealDef_26 K L ψ I = 1 ↔ IsIdealCoprimeIdealExistsPred K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := witt_subspace_prop_of_inj_lem_2 ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm h_le_hyp_2606
  have hidx : cardIdealDef_2 K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm h_le_hyp_2606)
  have h_step_hyp_58514 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K L p → m ≤ p :=
    fun p hp hr => h_le_hyp_2606.trans ((hsupp p hp).2 hr)
  have hsurj := ideal_coprime_exists_of_galois_lem h₁ hc m hm
  refine ideal_prop_of_finrank_lem ψ hψ hm h_step_hyp_58514 hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have h_step_hyp_46588 : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, h_coprime_hyp, -, u, hu, hfq⟩ := coprime_eq_of_galois_ideal_lem hab g hm
  have hgen : orderOf (convexMeasureDef_12 K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, h_step_hyp_46588]
  have coeff_ne_zero_of_val_lem : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, convexMeasureDef_12 K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (convexMeasureDef_12 K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (convexMeasureDef_12 K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have core_arithmetic_exists_lem_630 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, IsIdealCoprimeIdealExistsPred K L m I (q₀ ^ k) ∧
        idealIdealDef_26 K L ψ I = ((ψ (convexMeasureDef_12 K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact WittSubspaceNs4.ideal_coprime_lt_lem _
      · rw [ideal_ne_lem_40, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨matrix_linear_eq_lem_7668, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := ih ha0 ham
      have h_step_hyp_17222 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (convexMeasureDef_12 K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact WittSubspaceNs4.artin_galois_prop_of_ideal_lem_2 (artin_galois_prop_of_galois_ideal_lem_6 hH h₁ h₂ ψ hψ m hm h_step_hyp_58514 hidx
          h_step_hyp_17222 hq₀ matrix_linear_eq_lem_7668 h_coprime_hyp hgen b hb.symm) schemes_curves_mem_lem_272
      · rw [artin_galois_eq_of_ideal_lem_72 ψ hp0 ha0, artin_galois_eq_of_ideal_lem_70 ψ h_step_hyp_17222 hp0, core_arithmetic_eq_lem_1694, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := core_arithmetic_exists_lem_630 I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (convexMeasureDef_12 K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← core_arithmetic_eq_lem_1694, h1, Units.val_one]
  have hpos : 0 < cardIdealDef_2 K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact WittSubspaceNs4.artin_galois_prop_of_ideal_lem_12 schemes_curves_mem_lem_272 (artin_galois_prop_of_galois_ideal_lem_10 hpos ⟨coeff_ne_zero_of_val_lem q₀ hq₀, h_coprime_hyp⟩ (hidx ▸ hdvd))

end

end ArtinGaloisNs1706

end Deduction
