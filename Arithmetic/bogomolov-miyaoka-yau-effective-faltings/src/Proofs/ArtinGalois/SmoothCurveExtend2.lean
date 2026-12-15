import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace ArtinGaloisNs1430

open MilnorWood KaehlerDifferential PiTensorProduct
open scoped LaurentSeries

theorem extend_2 {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = W := by
  obtain ⟨O, hle, hloc⟩ := (W.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨O, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxW
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
    let y : (W.toLocalSubring.map f).toSubring := ⟨f x⁻¹, Subring.mem_map.mpr ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := isUnit_iff_exists_inv.mpr
      ⟨⟨f x, hx⟩, Subtype.ext (by
        change f x⁻¹ * f x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit _ y hu)
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.mp z.2
    have h1 : f (x⁻¹ * w) = f 1 := by
      rw [map_mul, hwz, map_one]
      exact congrArg Subtype.val hz
    have h2 : x = w := (inv_mul_eq_one₀ hx0).mp (f.injective h1)
    exact hxW (h2 ▸ hw)
  · intro hx
    exact hle (Subring.mem_map.mpr ⟨x, hx, rfl⟩)

end ArtinGaloisNs1430

theorem ArtinGaloisNs1430 : IsCoreArithmeticEqPred1094 := by
  intro b powers chain F K _ _ _ _ hK j t m hz ht hm v s
  have : PerfectField F := PerfectField.ofCharZero
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F K := hK.1
  have : FiniteDimensional (IntermediateField.adjoin F ({t} : Set K)) K :=
    (b.val_fld_3932 F K h_step_hyp_31830).1 t ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero (IntermediateField.adjoin F ({t} : Set K)) :=
    RingHom.charZero (algebraMap (IntermediateField.adjoin F ({t} : Set K)) K)
  have hsep : IsDerivCoeffExistsPred2 F t := ⟨ht, Algebra.IsSeparable.of_integral _ _⟩
  obtain ⟨hbij, mvpoly_poly_tot_deg_le_lem_206⟩ := powers F K h_step_hyp_31830 t m hsep
  have hD := (b.val_fld_3932 F K h_step_hyp_31830).2.2 t hsep
  obtain ⟨h_step_hyp_24056, hch⟩ := chain F K hK j t m hz ht hm
  choose d hd using fun u : K => hD.2 (KaehlerDifferential.D F K u)
  have artin_galois_eq_lem_6348 : ∀ c u : K, s • power_2 F m (KaehlerDifferential.D F K t) =
      c • power_2 F m (u⁻¹ • KaehlerDifferential.D F K u) ↔ s = c * (u⁻¹ * d u) ^ m := by
    intro c u
    have e1 : u⁻¹ • KaehlerDifferential.D F K u = (u⁻¹ * d u) • KaehlerDifferential.D F K t := by
      rw [← hd u, smul_smul]
    have e2 : power_2 F m ((u⁻¹ * d u) • KaehlerDifferential.D F K t) =
        (u⁻¹ * d u) ^ m • power_2 F m (KaehlerDifferential.D F K t) := by
      have := mvpoly_poly_tot_deg_le_lem_206 fun _ => u⁻¹ * d u
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact this
    rw [e1, e2, smul_smul]
    exact hbij.1.eq_iff
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ u : K, j (u⁻¹ * d u) * LaurentSeries.derivative F (j t) =
      LaurentSeries.derivative F (j u) / j u := by
    intro u
    rw [(hch u (d u)).mp (hd u).symm, map_mul, map_inv₀, div_eq_inv_mul, mul_assoc]
  obtain ⟨g, hg⟩ : ∃ g, MilnorWood.IsFinrankEventuallyPred F K g := ⟨_, ((b.val_fld_2050 F K).1 _).2 ⟨hK, rfl⟩⟩
  have polynomial_rings_eq_lem_148 : ∀ u : K, j u ∈ Subfield.closure (MilnorWood.regularOff j : Set (LaurentSeries F)) := by
    intro u
    obtain ⟨c, hc0, hc, hcu⟩ := (b.card_le_of_prime_lem_16 F K g j hg hz).2.2 u
    have h1 : j c ∈ MilnorWood.regularOff j := ((b.prime_abs_eq_lem F K g j hg hz).1 _).2 ⟨c, hc, rfl⟩
    have h2 : j (c * u) ∈ MilnorWood.regularOff j :=
      ((b.prime_abs_eq_lem F K g j hg hz).1 _).2 ⟨_, hcu, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j u = j (c * u) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hrange : ∀ y ∈ Subfield.closure (MilnorWood.regularOff j : Set (LaurentSeries F)),
      ∃ u, j u = y := by
    have hsub : (MilnorWood.regularOff j : Set (LaurentSeries F)) ⊆
        (j : K →+* (LaurentSeries F)).fieldRange := by
      have hle : MilnorWood.regularOff j ≤ j.range :=
        Algebra.adjoin_le (by rintro _ ⟨f, -, rfl⟩; exact ⟨f, rfl⟩)
      intro y hy
      obtain ⟨u, rfl⟩ := hle hy
      exact ⟨u, rfl⟩
    intro y hy
    exact (Subfield.closure_le.mpr hsub) hy
  have hjs : ∀ a : F,
      (j : K →+* (LaurentSeries F)) (algebraMap F K a) = algebraMap F (LaurentSeries F) a :=
    fun a => j.commutes a
  constructor
  · intro hI W hW
    obtain ⟨O, hO⟩ := ArtinGaloisNs1430.extend_2 (j : K →+* (LaurentSeries F)) W
    have h_step_hyp_27448 : ∀ a, algebraMap F (LaurentSeries F) a ∈ O ↔ v a ≤ 1 := by
      intro a
      rw [← hW a, ← hO, ValuationSubring.mem_comap, hjs]
    obtain ⟨y, hy, hle⟩ := hI O h_step_hyp_27448
    obtain ⟨u, rfl⟩ := hrange y hy
    rw [← map_pow O.valuation, ValuationSubring.valuation_le_iff, ← core_arithmetic_eq_of_matrix_lem_356] at hle
    obtain ⟨a, ha⟩ := hle
    have h_eq_hyp_8532 : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ h_step_hyp_24056
    have hsa : j s = a * j (u⁻¹ * d u) ^ m := by
      apply mul_right_cancel₀ h_eq_hyp_8532
      rw [← ha, mul_pow, mul_assoc]
    by_cases hl : u⁻¹ * d u = 0
    · refine ⟨0, W.zero_mem, u, ?_⟩
      rw [artin_galois_eq_lem_6348, zero_mul]
      rw [hl, map_zero, zero_pow hm.ne', mul_zero] at hsa
      exact (map_eq_zero j).mp hsa
    · refine ⟨s / (u⁻¹ * d u) ^ m, ?_, u, ?_⟩
      · rw [← hO, ValuationSubring.mem_comap]
        have hjl : j (u⁻¹ * d u) ^ m ≠ 0 := pow_ne_zero _ ((map_ne_zero j).mpr hl)
        have : (j : K →+* (LaurentSeries F)) (s / (u⁻¹ * d u) ^ m) = a := by
          change j (s / (u⁻¹ * d u) ^ m) = a
          rw [map_div₀, map_pow, hsa]
          exact mul_div_cancel_right₀ _ hjl
        rw [this]
        exact a.2
      · rw [artin_galois_eq_lem_6348]
        exact (div_mul_cancel₀ s (pow_ne_zero _ hl)).symm
  · intro hL O hO
    have hW : ∀ a, algebraMap F K a ∈ O.comap (j : K →+* (LaurentSeries F)) ↔ v a ≤ 1 := by
      intro a
      rw [ValuationSubring.mem_comap, hjs]
      exact hO a
    obtain ⟨c, hc, u, he⟩ := hL _ hW
    rw [artin_galois_eq_lem_6348] at he
    refine ⟨j u, polynomial_rings_eq_lem_148 u, ?_⟩
    have : j s * LaurentSeries.derivative F (j t) ^ m =
        j c * (LaurentSeries.derivative F (j u) / j u) ^ m := by
      rw [he, ← core_arithmetic_eq_of_matrix_lem_356, map_mul, map_pow, mul_pow]
      ring
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr
      (ValuationSubring.mem_comap.mp hc))

end Arithmetic2.SmoothCurve
