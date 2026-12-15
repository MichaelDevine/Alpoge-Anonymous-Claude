module
public import Proofs.WittSubspace.CurvesDefsBase
public import Proofs.PolynomialRings.CoreArithmeticNs3454IrredNatDeg
public import Proofs.ArtinGalois.CoreArithmeticNs3454ModelMatrixLinear18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Arithmetic2.CoreArithmeticNs3454 Arithmetic2.V

namespace ArtinGaloisPointNs

section Point
variable {k F : Type} [Field k] [Field F] (z : CoreArithmeticNs62 k F)

theorem matrix_linear_eq_lem_10 (u : z.A) : z.val u = z.φ u := by
  simp [CoreArithmeticNs62.val]

theorem supp_coeff_eq_zero_lem_4 (B : z.A[X]) : suppCoeffSumDef_12 z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [suppCoeffSumDef_12, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact matrix_linear_eq_lem_10 z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem artin_galois_le_of_mvpoly_poly_lem_30 (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact supp_coeff_eq_zero_lem_4 z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem nat_deg_exists_lem_30 (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem artin_galois_eq_lem_8810 [DecidableEq k] {T : k[X][X]} (hT : ArtinGaloisModelNs.mvpolyPolyDef_422 T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  ArtinGaloisModelNs.artin_galois_eq_lem_8810 _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (ArtinGaloisModelNs.coeff_mem_of_mvpoly_poly_lem_26 h0))⟩, rfl⟩

include hA in
theorem convex_measure_prop_lem_20 [DecidableEq k] {p : k[X]} (hp : ArtinGaloisModelNs.mvpolyPolyDef_422 (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := artin_galois_eq_lem_8810 hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem core_arithmetic_ne_zero_lem_720 {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem artin_galois_ne_zero_lem_554 [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : ArtinGaloisModelNs.mvpolyPolyDef_422 (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply core_arithmetic_ne_zero_lem_720 hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := ArtinGaloisModelNs.coeff_mem_of_mvpoly_poly_lem_26 (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem artin_galois_ne_zero_lem_502 [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : ArtinGaloisModelNs.mvpolyPolyDef_422 T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply core_arithmetic_ne_zero_lem_720 hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (ArtinGaloisModelNs.coeff_mem_of_mvpoly_poly_lem_26 (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem artin_galois_ne_zero_lem_750 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem artin_galois_mem_lem_1080 {k F : Type} [Field k] [Field F] [DecidableEq k] {z : CoreArithmeticNs62 k F} {S : Finset k}
    (h : IsTendstoExistsPred6 z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem factor_zeros_in_closed_ball {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have IsPolyCoeffNatDegLePred6 : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at IsPolyCoeffNatDegLePred6; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at IsPolyCoeffNatDegLePred6; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := PolynomialRingsNs934.polynomial_rings_exists_lem_610 _ _ hS a
  obtain ⟨β, hβ, hB⟩ := PolynomialRingsNs934.polynomial_rings_exists_lem_610 _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have h_nat_deg_hyp_10 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have h_eq_hyp_3906 : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    h_nat_deg_hyp_10 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    h_eq_hyp_3906 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit polynomial_rings_eq_lem_496 hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open ArtinGaloisModelNs in
theorem NatDegStruct2 {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), MatrixLinearNs232 F K →
        ¬ IsModel (spec z G) t y := by
  classical
  set S := mvpolyPolyDef_422 A ∪ mvpolyPolyDef_422 B ∪ mvpolyPolyDef_422 (C d) ∪ mvpolyPolyDef_422 G with h_step_hyp_29150
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_step_hyp_29150, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact artin_galois_ne_zero_lem_810 h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨h_step_hyp_17798, hinv⟩ := artin_galois_mem_lem_1080 hz
  have hsA : mvpolyPolyDef_422 A ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have hsB : mvpolyPolyDef_422 B ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have artin_galois_eq_lem_3870 : mvpolyPolyDef_422 (C d) ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have hsG : mvpolyPolyDef_422 G ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  obtain ⟨A', hA'⟩ := artin_galois_eq_lem_8810 h_step_hyp_17798 hsA
  obtain ⟨B', hB'⟩ := artin_galois_eq_lem_8810 h_step_hyp_17798 hsB
  obtain ⟨d', hd'⟩ := convex_measure_prop_lem_20 h_step_hyp_17798 artin_galois_eq_lem_3870
  obtain ⟨G', hG'⟩ := artin_galois_eq_lem_8810 h_step_hyp_17798 hsG
  have h_inj_hyp_18 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ h_inj_hyp_18
  have coreArithmeticDef_2274 : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', artin_galois_le_of_mvpoly_poly_lem_30] at hM
  have h_sum_le_hyp_20 : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective h_inj_hyp_18]
  have h_step_hyp_38314 : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective h_inj_hyp_18]
  exact PolynomialRingsNs934.polynomial_rings_not_of_nat_deg_lem z.φ coreArithmeticDef_2274 (h_sum_le_hyp_20 ▸ hA) (h_step_hyp_38314 ▸ hB)
    (artin_galois_ne_zero_lem_554 hS hinv hd' hd artin_galois_eq_lem_3870)
    (artin_galois_ne_zero_lem_502 hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (artin_galois_ne_zero_lem_502 hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open ArtinGaloisModelNs in
theorem ArtinGaloisStruct654 {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : IsModel G t y) (hnc : ¬ MatrixLinearNs232 k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), MatrixLinearNs232 F K' →
        ¬ IsModel (spec z G) t' y' := by
  classical
  obtain ⟨x, h_eq_hyp_1800, h_step_hyp_31132⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, matrix_linear_eq_lem_48 hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_step_hyp_19850⟩ := h_eq_hyp_1800
  obtain ⟨P, b, polynomial_rings_eq_lem_496, hPdeg, hPx⟩ := artin_galois_eq_lem_4666 hM x
  obtain ⟨E, Q, h_step_hyp_4904, h_le_hyp_1350⟩ := mvpoly_poly_ne_zero_of_finrank_lem_2 hM (H := IsMvpolyPolySuppLePred16 μ P b μ.natDegree)
    (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1354 μ P b le_rfl hPx, h_step_hyp_19850, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply h_step_hyp_31132 c
    have hb' := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hM.transcendental polynomial_rings_eq_lem_496
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := nat_deg_exists_lem_24 polynomial_rings_eq_lem_496 hPb
  set S := mvpolyPolyDef_422 P ∪ mvpolyPolyDef_422 (C b) ∪ mvpolyPolyDef_422 (C μ) ∪ mvpolyPolyDef_422 (C E) ∪ mvpolyPolyDef_422 Q ∪ mvpolyPolyDef_422 G ∪
    {mvpolyPolyMatrixDef_126 P b j i b.natDegree} with h_step_hyp_29150
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_step_hyp_29150, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact artin_galois_ne_zero_lem_810 h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' h_mem_hyp_2010 hM' => ?_⟩
  obtain ⟨h_step_hyp_17798, hinv⟩ := artin_galois_mem_lem_1080 hz
  have hsP : mvpolyPolyDef_422 P ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have finrank_le_lem_260 : mvpolyPolyDef_422 (C b) ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have hsμ : mvpolyPolyDef_422 (C μ) ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have h_le_hyp_566 : mvpolyPolyDef_422 (C E) ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have h_le_hyp_532 : mvpolyPolyDef_422 Q ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  have hsG : mvpolyPolyDef_422 G ⊆ S := fun s hs => by simp [h_step_hyp_29150, hs]
  obtain ⟨P', hP'⟩ := artin_galois_eq_lem_8810 h_step_hyp_17798 hsP
  obtain ⟨Q', hQ'⟩ := artin_galois_eq_lem_8810 h_step_hyp_17798 h_le_hyp_532
  obtain ⟨G', hG'⟩ := artin_galois_eq_lem_8810 h_step_hyp_17798 hsG
  obtain ⟨b', hb'⟩ := convex_measure_prop_lem_20 h_step_hyp_17798 finrank_le_lem_260
  obtain ⟨μ', hμ'⟩ := convex_measure_prop_lem_20 h_step_hyp_17798 hsμ
  obtain ⟨E', h_exp_le_hyp_114⟩ := convex_measure_prop_lem_20 h_step_hyp_17798 h_le_hyp_566
  have h_inj_hyp_18 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ h_inj_hyp_18
  have coreArithmeticDef_2274 : C E' * IsMvpolyPolySuppLePred16 μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, artin_galois_eq_lem_9650, coe_mapRingHom, h_exp_le_hyp_114, hμ', hP', hb', hG', hQ',
      h_le_hyp_1350]
  rw [← hG', artin_galois_le_of_mvpoly_poly_lem_30] at hM'
  have h_eq_hyp_6106 := artin_galois_ne_zero_lem_750 _ (artin_galois_ne_zero_lem_554 hS hinv h_exp_le_hyp_114 h_step_hyp_4904 h_le_hyp_566)
  have h_eq_hyp_1580 := artin_galois_ne_zero_lem_750 _ (artin_galois_ne_zero_lem_554 hS hinv hb' polynomial_rings_eq_lem_496 finrank_le_lem_260)
  have h_eq_hyp_1856 := artin_galois_ne_zero_lem_750 _ (artin_galois_ne_zero_lem_554 hS hinv hμ' hμ0 hsμ)
  have h_step_hyp_258 := artin_galois_ne_zero_lem_750 _
    (artin_galois_ne_zero_lem_502 hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have h_supp_le_hyp_2 : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ h_step_hyp_258, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact h_inj_hyp_18)]
  have h_step_hyp_40814 : C (E'.map z.φ) * IsMvpolyPolySuppLePred16 (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) coreArithmeticDef_2274
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, artin_galois_eq_lem_9650, coe_mapRingHom] at this
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_step_hyp_40814
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hbt := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hM'.transcendental h_eq_hyp_1580
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_nat_deg_le_hyp_8 : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1354 _ _ _ h_nat_deg_le_hyp_8 hx'] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp matrix_linear_eq_of_mvpoly_poly_lem_12 with h | h
    · exact absurd h (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hM'.transcendental h_eq_hyp_6106)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_mem_hyp_2010.2 x' ⟨μ'.map z.φ, h_eq_hyp_1856, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have witt_subspace_eq_zero_lem_174 : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply polynomial_rings_eq_zero_of_supp_lem hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective h_inj_hyp_18]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := h_supp_le_hyp_2.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((mvpolyPolyMatrixDef_126 P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((mvpolyPolyMatrixDef_126 P' b' j i b.natDegree : z.A) : k) = z.A.subtype (mvpolyPolyMatrixDef_126 P' b' j i b.natDegree) from rfl,
      ← artin_galois_eq_lem_4574, hP', hb']
    simp [h_step_hyp_29150]
  apply core_arithmetic_ne_zero_lem_720 hS hinv hmem
  rw [← artin_galois_eq_lem_4574, sub_eq_zero.mp witt_subspace_eq_zero_lem_174, coeff_eq_zero_lem_20]

end ArtinGaloisPointNs

open ArtinGaloisPointNs in
theorem nat_deg_abs_exists_lem_2 : ArtinGaloisPointNs := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), MatrixLinearNs232 k K ∧ IsModel G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := nat_deg_exists_lem_30 z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := PolynomialRingsNs934.IrredNatDegStruct G hpos hirr
    exact ArtinGaloisStruct654 hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := factor_zeros_in_closed_ball G hpos hirr
    exact NatDegStruct2 hd hA hB hAB

end Corollaries.Curves
