import Proofs.General.AuxLemmas912
import Proofs.Prime.RingHomPrimeNeZero
import Proofs.MvPolynomial.MvpolyIdealLocalizationEq5
import Proofs.Derivation.DerivationMvpolyPowerSeriesIff
import Proofs.Derivation.DerivationMvpolyPowerSeriesEq4

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

private lemma eval_eq_of_ring_hom_lem_6 {O S : Type} [CommRing O] [CommRing S] {P : AuxNs781 O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private lemma eq_of_mvpoly_ring_hom_lem_13 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : AuxNs781 A) : aux_sym_42 Δ (map f G) = f (aux_sym_42 Δ G) := by
  simp only [aux_sym_42, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma mvpoly_alg_hom_eq_of_ring_hom_lem {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : AuxNs781 O) (y : Fin 3 → S) (l : Fin 3) :
    aux_sym_5438 (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [aux_sym_5438, pderiv_map, aeval_def, eval₂_map]

theorem aux_lem_27285 : auxDef_6310 := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG h_step_39375 hx hB hc hW
  obtain ⟨h_step_9071, h_step_54353, h_step_24523, -, h_step_9400⟩ := hB
  set f := algebraMap O E with h_step_3303
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with h_step_34691
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with h_step_11530
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with h_step_54336
  have hι : Function.Injective ι := hκ.comp hm
  set aux_sym_9892 : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with h_step_38358
  choose P hP using fun j => AuxNs3344.AuxNs6065.DerivationMvpolyNs8.power_series_laurent_eq_of_coeff_lem (X j) (h_step_54353 j).2
  obtain ⟨r, hr⟩ := AuxNs3344.AuxNs6065.DerivationMvpolyNs8.power_series_laurent_eq_of_coeff_lem ρ h_step_24523
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (h_step_54353 j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have h_step_17943 : ∀ (y : Fin 3 → PowerSeries E) (F : AuxNs781 O),
      κ (eval₂ aux_sym_9892 y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have h_step_52942 : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst h_step_52942
  have hPG : eval₂ aux_sym_9892 P G = 0 := by
    apply hκ
    rw [h_step_17943, map_zero, ← h_step_9071, aeval_def, eval₂_map]
  have h_step_12046 : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ aux_sym_9892 P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun h_step_9400 l
    have h2 := congrFun (AuxNs3344.AuxNs6065.DerivationMvpolyNs8.eq_of_ring_hom_lem_245 κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => AuxNs3344.AuxNs6065.DerivationMvpolyNs8.power_series_laurent_lem_2 (P k)
    rw [map_mul, h_step_17943, hr, ← mvpoly_alg_hom_eq_of_ring_hom_lem]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with h_step_27915
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have h_step_36896 : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have h_step_31711 : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [h_step_31711, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with h_step_35724
  have h_step_38147 : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨aux_sym_3336, hj0⟩ := Function.ne_iff.mp hx
  have h_step_1054 : Z ≠ 0 := by
    intro aux_sym_5944
    have h := congrArg PowerSeries.constantCoeff (h_step_38147 aux_sym_3336)
    rw [aux_sym_5944, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero h_step_36896 hj0 h.symm
  obtain ⟨g, hg0, Y, h_step_29038, h_step_36932⟩ := AuxNs3344.AuxNs6065.RingHomPrimeNs.aux_lem_569 Z h_step_1054
  have h_step_33655 : Y ≠ 0 := by
    rintro rfl
    apply h_step_1054
    funext j
    simp [h_step_36932 j]
  set v := m g with h_step_50439
  have aux_sym_6589 : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with h_step_1556
  have h_step_27127 : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← h_step_36932 k, h_step_38147]
  have h_step_895 : ∀ F : AuxNs781 O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ aux_sym_9892 Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, aux_sym_9892, PowerSeries.coeff_C]
  have h_step_52789 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [h_step_895, map_zero]
    have h := eval_eq_of_ring_hom_lem_6 hG aux_sym_9892 v Ŷ
    rw [h_step_27127, eval_eq_of_ring_hom_lem_6 hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ aux_sym_6589)
  have h_step_29853 : ∀ l, v ^ (δ - 1) * eval₂ aux_sym_9892 Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ aux_sym_9892 P (pderiv l G) := by
    intro l
    rw [← eval_eq_of_ring_hom_lem_6 hG.pderiv, ← eval_eq_of_ring_hom_lem_6 hG.pderiv, h_step_27127]
  have h_step_27287 : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) h_step_27127
    rw [AuxNs3344.AuxNs6065.DerivationMvpolyNs8.eq_of_derivation_lem_487, AuxNs3344.AuxNs6065.DerivationMvpolyNs8.eq_of_derivation_lem_487] at h
    exact h
  set τ := P i ^ (δ - 3) * r with h_step_30261
  have h_step_2030 : ∀ l, τ * eval₂ aux_sym_9892 Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := h_step_29853 l
    have e2 := h_step_12046 l
    have aux_sym_7858 := congrFun h_step_27287 l
    have aux_sym_755 : v * Ŷ i = c₀ * P i := congrFun h_step_27127 i
    have h_step_23506 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [aux_sym_755]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 aux_sym_7858
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) aux_sym_6589)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * aux_sym_7858 -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * h_step_23506 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with h_step_26333
  have h_step_9020 : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ aux_sym_9892 Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, h_step_895]
  have h_step_11044 : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (AuxNs3344.AuxNs6065.DerivationMvpolyNs8.eq_of_ring_hom_lem_245 m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (AuxNs3344.AuxNs6065.DerivationMvpolyNs8.aux_lem_471 f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [h_step_9020, ← map_mul, h_step_2030, map_mul m, map_pow m, h_step_11044]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set h_step_48308 : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have h_step_18507 : Function.Injective h_step_48308 := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have aux_sym_1515 : aux_sym_42 Δ (map h_step_48308 G) ≠ 0 := by
      rw [eq_of_mvpoly_ring_hom_lem_13]
      exact (map_ne_zero_iff h_step_48308 h_step_18507).mpr h_step_39375
    apply aux_sym_1515
    refine (hΔ.2.2 (AlgebraicClosure E) (map h_step_48308 G) (hG.map h_step_48308)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [mvpoly_alg_hom_eq_of_ring_hom_lem, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have h_step_31858 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (h_step_29853 l)
    have h2 : PowerSeries.constantCoeff (eval₂ aux_sym_9892 P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← h_step_9020, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ h_step_36896)
  have h_step_49918 := fun j => AuxNs3344.AuxNs6065.MvpolyIdealNs17.aux_eq_lem_790 hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) h_step_52789 (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have h_step_46383 : aux_sym_42 Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (aux_sym_42 Δ G) := eq_of_mvpoly_ring_hom_lem_13 _ _ _
  have h_step_15916 : t ^ 2 * ι (aux_sym_42 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    AuxNs3344.AuxNs6065.RingHomPrimeNs.aux_lem_425 ι hι h_step_29038 h_step_33655 fun j => (h_step_49918 j).1
  have aux_sym_8385 : t * ι (aux_sym_42 Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    AuxNs3344.AuxNs6065.RingHomPrimeNs.aux_lem_425 ι hι h_step_29038 h_step_33655 fun j => (h_step_49918 j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have h_step_31128 : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have h_step_23635 : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun h_step_48930 => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (aux_sym_42 Δ G)))
      (by rw [map_mul, map_pow, ← h_step_23635, ← h_step_46383]; exact h_step_15916)
    simpa [h_step_31128] using h
  · have h := AuxNs3344.AuxNs6065.DerivationMvpolyNs22.mem_of_mvpoly_power_series_lem ι hι hG h_step_48930 h_step_29038 h_step_52789 h_step_31858 i ht h_step_39375 (by rw [← h_step_46383]; exact aux_sym_8385)
    have h' := hconst τ h
    rwa [h_step_31128] at h'

end aux_sym_5167.aux_sym_7962.AuxNs1513
