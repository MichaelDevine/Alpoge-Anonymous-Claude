import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1014CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs2018PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1336PolynomialRingsIff
import Proofs.PolynomialRings.PolynomialRingsNs364PolynomialRingsEq

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

private lemma schemes_curves_eq_of_mvpoly_poly_lem_112 {O S : Type} [CommRing O] [CommRing S] {P : PolynomialRingsNs232 O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_266 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : PolynomialRingsNs232 A) : value_2 Δ (map f G) = f (value_2 Δ G) := by
  simp only [value_2, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma deriv_eq_lem_676 {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : PolynomialRingsNs232 O) (y : Fin 3 → S) (l : Fin 3) :
    deriv_sum_eq_lem_42 (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [deriv_sum_eq_lem_42, pderiv_map, aeval_def, eval₂_map]

theorem polynomial_rings_eq_lem_6108 : IsCoreArithmeticEqPred1336 := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG h_step_hyp_44586 hx hB hc hW
  obtain ⟨h_eq_hyp_1560, h_step_hyp_61424, h_step_hyp_27742, -, h_step_hyp_10702⟩ := hB
  set f := algebraMap O E with h_step_hyp_3754
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with h_step_hyp_39250
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with h_eq_hyp_2040
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with h_step_hyp_61404
  have hι : Function.Injective ι := hκ.comp hm
  set matrix_linear_eq_of_cont_lem_18 : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with h_step_hyp_43432
  choose P hP using fun j => ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.polynomial_rings_eq_of_coeff_lem_4 (X j) (h_step_hyp_61424 j).2
  obtain ⟨r, hr⟩ := ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.polynomial_rings_eq_of_coeff_lem_4 ρ h_step_hyp_27742
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (h_step_hyp_61424 j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have h_step_hyp_20284 : ∀ (y : Fin 3 → PowerSeries E) (F : PolynomialRingsNs232 O),
      κ (eval₂ matrix_linear_eq_of_cont_lem_18 y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have h_le_hyp_14620 : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst h_le_hyp_14620
  have hPG : eval₂ matrix_linear_eq_of_cont_lem_18 P G = 0 := by
    apply hκ
    rw [h_step_hyp_20284, map_zero, ← h_eq_hyp_1560, aeval_def, eval₂_map]
  have h_step_hyp_13648 : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ matrix_linear_eq_of_cont_lem_18 P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun h_step_hyp_10702 l
    have h2 := congrFun (ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.witt_subspace_eq_lem_1910 κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.deriv_eq_lem_162 (P k)
    rw [map_mul, h_step_hyp_20284, hr, ← deriv_eq_lem_676]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with h_step_hyp_31654
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have h_le_hyp_10350 : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have h_subset_hyp_160 : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [h_subset_hyp_160, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with h_step_hyp_40460
  have h_mem_hyp_2948 : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := Function.ne_iff.mp hx
  have h_diff_hyp : Z ≠ 0 := by
    intro IsConvexMeasureExistsPred82
    have h := congrArg PowerSeries.constantCoeff (h_mem_hyp_2948 ideal_zmod_eventually_lem)
    rw [IsConvexMeasureExistsPred82, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero h_le_hyp_10350 hj0 h.symm
  obtain ⟨g, hg0, Y, h_step_hyp_32948, h_le_hyp_10358⟩ := ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs1014.core_arithmetic_eq_lem_278 Z h_diff_hyp
  have h_mem_hyp_2608 : Y ≠ 0 := by
    rintro rfl
    apply h_diff_hyp
    funext j
    simp [h_le_hyp_10358 j]
  set v := m g with h_step_hyp_56988
  have core_arithmetic_eq_lem_15176 : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with h_step_hyp_1792
  have h_step_hyp_30728 : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← h_le_hyp_10358 k, h_mem_hyp_2948]
  have h_step_hyp_1078 : ∀ F : PolynomialRingsNs232 O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ matrix_linear_eq_of_cont_lem_18 Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, matrix_linear_eq_of_cont_lem_18, PowerSeries.coeff_C]
  have h_step_hyp_59642 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [h_step_hyp_1078, map_zero]
    have h := schemes_curves_eq_of_mvpoly_poly_lem_112 hG matrix_linear_eq_of_cont_lem_18 v Ŷ
    rw [h_step_hyp_30728, schemes_curves_eq_of_mvpoly_poly_lem_112 hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ core_arithmetic_eq_lem_15176)
  have h_step_hyp_33880 : ∀ l, v ^ (δ - 1) * eval₂ matrix_linear_eq_of_cont_lem_18 Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ matrix_linear_eq_of_cont_lem_18 P (pderiv l G) := by
    intro l
    rw [← schemes_curves_eq_of_mvpoly_poly_lem_112 hG.pderiv, ← schemes_curves_eq_of_mvpoly_poly_lem_112 hG.pderiv, h_step_hyp_30728]
  have h_step_hyp_30918 : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) h_step_hyp_30728
    rw [ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.polynomial_rings_eq_lem_4808, ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.polynomial_rings_eq_lem_4808] at h
    exact h
  set τ := P i ^ (δ - 3) * r with h_step_hyp_34342
  have h_eq_hyp_322 : ∀ l, τ * eval₂ matrix_linear_eq_of_cont_lem_18 Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := h_step_hyp_33880 l
    have e2 := h_step_hyp_13648 l
    have matrix_linear_eq_lem_9940 := congrFun h_step_hyp_30918 l
    have matrix_linear_eq_lem_662 : v * Ŷ i = c₀ * P i := congrFun h_step_hyp_30728 i
    have h_eq_hyp_4150 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [matrix_linear_eq_lem_662]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 matrix_linear_eq_lem_9940
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) core_arithmetic_eq_lem_15176)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * matrix_linear_eq_lem_9940 -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * h_eq_hyp_4150 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with h_step_hyp_29808
  have h_step_hyp_10244 : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ matrix_linear_eq_of_cont_lem_18 Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, h_step_hyp_1078]
  have h_step_hyp_12508 : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.witt_subspace_eq_lem_1910 m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs364.deriv_eq_lem_20 f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [h_step_hyp_10244, ← map_mul, h_eq_hyp_322, map_mul m, map_pow m, h_step_hyp_12508]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set h_step_hyp_54546 : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have h_mvpoly_poly_hyp_50 : Function.Injective h_step_hyp_54546 := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have zmodDef_48 : value_2 Δ (map h_step_hyp_54546 G) ≠ 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_266]
      exact (map_ne_zero_iff h_step_hyp_54546 h_mvpoly_poly_hyp_50).mpr h_step_hyp_44586
    apply zmodDef_48
    refine (hΔ.2.2 (AlgebraicClosure E) (map h_step_hyp_54546 G) (hG.map h_step_hyp_54546)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [deriv_eq_lem_676, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have h_log_height_hyp_54 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (h_step_hyp_33880 l)
    have h2 : PowerSeries.constantCoeff (eval₂ matrix_linear_eq_of_cont_lem_18 P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← h_step_hyp_10244, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ h_le_hyp_10350)
  have h_step_hyp_56404 := fun j => ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs2018.schemes_curves_eq_of_ideal_lem_12 hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) h_step_hyp_59642 (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have h_exists_hyp_366 : value_2 Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (value_2 Δ G) := polynomial_rings_eq_of_mvpoly_poly_lem_266 _ _ _
  have h_step_hyp_18010 : t ^ 2 * ι (value_2 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs1014.artin_galois_eq_lem_84 ι hι h_step_hyp_32948 h_mem_hyp_2608 fun j => (h_step_hyp_56404 j).1
  have matrixLinearDef_1242 : t * ι (value_2 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs1014.artin_galois_eq_lem_84 ι hι h_step_hyp_32948 h_mem_hyp_2608 fun j => (h_step_hyp_56404 j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have h_le_hyp_8702 : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have h_le_hyp_6602 : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun h_step_hyp_55254 => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (value_2 Δ G)))
      (by rw [map_mul, map_pow, ← h_le_hyp_6602, ← h_exists_hyp_366]; exact h_step_hyp_18010)
    simpa [h_le_hyp_8702] using h
  · have h := ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs1336.polynomial_rings_prop_of_deriv_prime_lem ι hι hG h_step_hyp_55254 h_step_hyp_32948 h_step_hyp_59642 h_log_height_hyp_54 i ht h_step_hyp_44586 (by rw [← h_exists_hyp_366]; exact matrixLinearDef_1242)
    have h' := hconst τ h
    rwa [h_le_hyp_8702] at h'

end Arithmetic2.MilnorWood.PolynomialRingsNs482
