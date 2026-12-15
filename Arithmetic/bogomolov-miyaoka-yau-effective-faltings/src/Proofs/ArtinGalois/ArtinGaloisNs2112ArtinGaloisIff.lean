import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace ArtinGaloisNs376

theorem artin_galois_iff_lem_106 {L K : Type} [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm L K p m) :
    (PolynomialRingsNs1372.empty X).LinearRecurrenceNs O ω ↔ IsRegularOn L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, convexMeasureDef_462, val_fld_5684, hc, rfl⟩
    have hnone : ∀ a e i, convexMeasureDef_462 a e i = none := fun a e i => by
      rcases convexMeasureDef_462 a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := val_fld_5684 a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, PolynomialRingsNs1372.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, wedgeD L p (z' a e) = wedgeD L p (z a e) := by
      intro a e
      unfold wedgeD
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have coeff_ne_zero_of_val_lem : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [PolynomialRingsNs1372.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (coeff_ne_zero_of_val_lem a), mul_one]
      simp only [hD]

theorem artin_galois_eq_lem_8002 {L K : Type} [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) :
    IsValExistsPred4 (PolynomialRingsNs1372.empty X) = 1 := by
  funext O
  simp [IsValExistsPred4, PolynomialRingsNs1372.empty]

theorem artin_galois_prop_lem_648 (hP : IsCoreArithmeticLePred478) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : ArtinGaloisNs80 L K) (n : ℕ) (hn : HasTrdeg L K n) (hX : IsArtinGaloisEqPred2 X) :
    IsIdealPrimeExistsPred22 (PolynomialRingsNs1372.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem artin_galois_exists_lem_246 (h_mem_hyp_3486 : PolynomialRingsStruct294) (hP : IsCoreArithmeticLePred478) (hT : PolynomialRingsStruct386)
    (h_prod_eq_hyp_14 : PolynomialRingsStruct428) (h_step_hyp_51326 : PolynomialRingsStruct442) (h_step_hyp_56208 : ArtinGaloisStruct546) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : ArtinGaloisNs80 L K) (E : IntermediateField L K)
    (hE : IsArtinGaloisExistsPred324 E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios L p m (fun i => power_2 L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn L p m (O : Set K) (power_2 L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := h_mem_hyp_3486 L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have h_step_hyp_18170 := artin_galois_prop_lem_648 hP X n hn hX
  have hB := h_prod_eq_hyp_14 L K X E hE
  obtain ⟨h_le_hyp_2016, p, -, h_eq_hyp_6414, -⟩ := id hB
  obtain ⟨m, τ, f, h_mem_hyp_3206⟩ := ((h_step_hyp_56208 L K X (PolynomialRingsNs1372.empty X) n h_step_hyp_18170).2 E p h_le_hyp_2016 h_eq_hyp_6414).1 hB
  have hF := (h_step_hyp_51326 L K X (PolynomialRingsNs1372.empty X) n p m _ _ h_step_hyp_18170).1 h_mem_hyp_3206
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (artin_galois_iff_lem_106 X O _).1 (hF.2.2 i O hO)⟩

theorem artin_galois_prop_lem_824 (hR : PolynomialRingsStruct54) (h_step_hyp_32350 : PolynomialRingsStruct256) (core_arithmetic_eq_lem_21894 : WittSubspaceStruct322)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : ArtinGaloisNs80 L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : IndependentRatios L p m (fun i => power_2 L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      IsRegularOn L p m (O : Set K) (power_2 L m τ (f i))) :
    ∃ E : IntermediateField L K, IsArtinGaloisMemPred60 E ∧ IsArtinGaloisExistsPred324 E := by
  have h_step_hyp_26934 : ∀ X : ArtinGaloisNs80 L K, (PolynomialRingsNs1372.empty X).IsFinPlaceEqZeroPred m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (artin_galois_iff_lem_106 X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, h_le_hyp_2016, hconn, hbasis, hτ, hf⟩ := core_arithmetic_eq_lem_21894 L K X₀ (PolynomialRingsNs1372.empty X₀) p m τ f (h_step_hyp_26934 X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, h_le_hyp_2016, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => power_2 L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have matrix_linear_eq_lem_9940 : (fun i => power_2 L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => power_2 L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [matrix_linear_eq_lem_9940]
    exact hind
  · have hF : (PolynomialRingsNs1372.empty X').IsFinPlaceEqZeroPred m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact h_step_hyp_26934 X'
    have h := h_step_hyp_32350 L K X' (PolynomialRingsNs1372.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [artin_galois_eq_lem_8002] at h
    exact h

end ArtinGaloisNs376

open ArtinGaloisNs376 in
theorem ArtinGaloisNs376 : IsArtinGaloisEqPred390 := by
  intro h_mem_hyp_3486 hP hT hR h_step_hyp_32350 core_arithmetic_eq_lem_21894 h_prod_eq_hyp_14 h_step_hyp_51326 h_step_hyp_56208 L K _ _ _ _ coeff_ne_zero_of_val_lem
  obtain ⟨X₀⟩ := coeff_ne_zero_of_val_lem
  have hA := fun E hE => artin_galois_exists_lem_246 h_mem_hyp_3486 hP hT h_prod_eq_hyp_14 h_step_hyp_51326 h_step_hyp_56208 X₀ E hE
  have hB := fun p m τ f hp hind hreg => artin_galois_prop_lem_824 hR h_step_hyp_32350 core_arithmetic_eq_lem_21894 X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun h_ne_zero_hyp_980 E _ hg => h_ne_zero_hyp_980 (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end Arithmetic2.ArtinGaloisNs2112
