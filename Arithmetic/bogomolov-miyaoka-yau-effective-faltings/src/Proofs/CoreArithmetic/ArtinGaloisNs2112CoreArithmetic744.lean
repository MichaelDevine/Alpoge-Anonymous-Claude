import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem core_arithmetic_prop_lem_744 {L K : Type} [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.artin_galois_eq_lem_7100 b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold ArtinGaloisNs80.artin_galois_eq_lem_7100
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem core_arithmetic_prop_of_prime_lem_40 {L K : Type} [Field L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.localRing b q) : IsNoetherianRing O := by
  have := core_arithmetic_prop_lem_744 X b
  have hmem : ∀ y ∈ X.localRing b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have h_step_hyp_260 : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O := fun a ha => hmem a (ideal_prime_mem_lem_18 q ha)
  let f : X.artin_galois_eq_lem_7100 b →+* O :=
    { toFun := fun a => ⟨a, h_step_hyp_260 a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have matrix_linear_eq_lem_2406 : (a : K) ∈ X.localRing b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := matrix_linear_eq_lem_2406
    let c : X.artin_galois_eq_lem_7100 b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (artin_galois_mem_of_ideal_prime_lem_4 hs)
    have hs0 : (s : K) ≠ 0 := zmod_exists_lem_38 hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem core_arithmetic_mem_lem_368 : ArtinGaloisCoreNs := by
  intro L K _ _ _ X O ⟨coeff_ne_zero_of_val_lem, b, q, hO⟩
  have hmem : ∀ y ∈ X.localRing b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (ideal_prime_mem_lem_18 q ((X.artin_galois_eq_lem_7100 b).algebraMap_mem a)), ?_⟩
  have := core_arithmetic_prop_of_prime_lem_40 X b q O hO
  have h_step_hyp_18522 : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply coeff_ne_zero_of_val_lem
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have h_eq_hyp_2426 : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at h_eq_hyp_2426
    exact inv_ne_zero hx0 (congrArg Subtype.val h_eq_hyp_2426)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := h_step_hyp_18522 }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h_mem_hyp_2074 := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h_ne_zero_hyp_1776 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h_val_hyp_236 : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, h_mem_hyp_2074]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨h_ne_zero_hyp_1776, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha h_val_hyp_236⟩⟩,
    fun a ha0 => ?_⟩
  · have h_mem_hyp_1278 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, h_mem_hyp_1278⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, h_mem_hyp_1278⟩).2 ha
    rw [h_mem_hyp_2074, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with h_mem_hyp_1278 | h_mem_hyp_1278
    · have h_step_hyp_11710 : (⟨a, h_mem_hyp_1278⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_step_hyp_11710 hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have h_step_hyp_11710 : (⟨a⁻¹, h_mem_hyp_1278⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_step_hyp_11710 hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have core_arithmetic_eq_lem_15176 : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at core_arithmetic_eq_lem_15176
      rw [zpow_neg, zpow_natCast, ← core_arithmetic_eq_lem_15176, inv_inv]

end Arithmetic2.ArtinGaloisNs2112
