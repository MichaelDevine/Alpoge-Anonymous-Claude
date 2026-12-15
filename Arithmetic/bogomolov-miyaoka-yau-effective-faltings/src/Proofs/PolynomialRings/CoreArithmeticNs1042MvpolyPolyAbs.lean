import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

namespace PolynomialRingsNs1414

theorem mvpoly_poly_abs_eq_lem_22 {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk card_le_of_prime_lem_16 f =>
    simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem mvpoly_poly_iff_lem_8 {R : Type} [CommRing R] {g n : ℕ} (M : SchemesCurvesNs12 R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.toCoreArithmeticNs2430.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : SchemesCurvesNs12 R g n) = M
  rw [mvpoly_poly_abs_eq_lem_22]
  rfl

theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : SchemesCurvesNs12 R g n)
    (ρ : R →+* R') : (M.map ρ).wittSubspaceDef_20 = ρ ∘ M.wittSubspaceDef_20 := by
  funext p
  cases p <;> rfl

theorem polynomial_rings_prop_lem_1690 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : CoreArithmeticNs2430 K g) (hC : C.IsForm S₀) (ρ : K →+* R') : (C.map ρ).IsForm S₀ := by
  have hm := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem val_eq_lem_350 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem matrix_linear_prop_lem_74 (mvpoly_poly_eventually_lem_40 : ConvexMeasureStruct48) (val_fld_1096 : IsCoreArithmeticLtPred6) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : SchemesCurvesNs12 K g n)
    (hM : M.IsForm S₀) (ρ : K →+* R') : (M.map ρ).IsForm S₀ :=
  ⟨polynomial_rings_prop_lem_1690 mvpoly_poly_eventually_lem_40.cells M.toCoreArithmeticNs2430 hM.1 ρ, (val_fld_1096 g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem matrix_linear_prop_lem_1214 (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) {K : Type} [Field K] {g : ℕ} (C D : CoreArithmeticNs2430 K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.MatrixLinearNs62 D 1 Φ) : D.MatrixLinearNs62 C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.core_arithmetic_eq_lem_24118.val_fld_4804 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem polynomial_rings_prop_lem_1794 {R : Type} [CommRing R] {g : ℕ} (C : CoreArithmeticNs2430 R g) : C.MatrixLinearNs62 C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem polynomial_rings_prop_lem_1760 (mvpoly_poly_eventually_lem_40 : ConvexMeasureStruct48) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : SchemesCurvesNs12 K g n) (hM : M.IsForm S₀) : M.CoreArithmeticNs3540 M.card_le_of_prime_lem_16 0 M := by
  have matrix_eq_lem_224 : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.polynomial_rings_eq_lem_74 (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, CoreArithmeticNs2430.polynomial_rings_eq_lem_74, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, polynomial_rings_prop_lem_1794 M.toCoreArithmeticNs2430, matrix_eq_lem_224⟩, hM.1.2.2.1,
    (mvpoly_poly_eventually_lem_40.cells.normalForm K g M.toCoreArithmeticNs2430 hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨polynomial_rings_prop_lem_1794 M.toCoreArithmeticNs2430, fun i j => ?_⟩, matrix_eq_lem_224⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((mvpoly_poly_eventually_lem_40.core_arithmetic_eq_lem_4442 K g M.toCoreArithmeticNs2430 hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end PolynomialRingsNs1414

theorem PolynomialRingsNs1414 : IsCoreArithmeticEqPred2452 := by
  intro mvpoly_poly_eventually_lem_40 val_fld_1096 g n S₀ Q co cell hg h_step_hyp_9402 K _ _ r M M' formHeight hP h_step_hyp_18126
  have hsK : IsUnit (small g : K) := PolynomialRingsNs1414.val_eq_lem_350 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.wittSubspaceDef_20 ∘ co) = (M.map ρ).wittSubspaceDef_20 ∘ co := by
      rw [PolynomialRingsNs1414.artin_galois_eq_lem_9782, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (h_step_hyp_9402.forms L' (M.map ρ)
      (PolynomialRingsNs1414.matrix_linear_prop_lem_74 mvpoly_poly_eventually_lem_40 val_fld_1096 hg hsK M formHeight ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_step_hyp_18126.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := h_step_hyp_18126.1 a
    have val_fld_2332 : (M' a).card_le_of_prime_lem_16 = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).wittSubspaceDef_20 ∘ co), ?_, ?_⟩
    · refine (h_step_hyp_9402.forms K M formHeight _).2 ⟨b', M' a, ?_, rfl⟩
      show M.CoreArithmeticNs3540 (cell z.1) b' (M' a)
      rw [← val_fld_2332]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).wittSubspaceDef_20 ∘ co)
      rw [← hD, PolynomialRingsNs1414.artin_galois_eq_lem_9782, Function.comp_assoc]
  · obtain ⟨a, -⟩ := h_step_hyp_18126.2 K (RingHom.id K) M.card_le_of_prime_lem_16 0 M (by
      rw [PolynomialRingsNs1414.mvpoly_poly_iff_lem_8]
      exact PolynomialRingsNs1414.polynomial_rings_prop_lem_1760 mvpoly_poly_eventually_lem_40 hg hsK M formHeight)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_step_hyp_9402.forms K M formHeight z).1 hz
      obtain ⟨a, ha⟩ := h_step_hyp_18126.2 K (RingHom.id K) (cell z.1) b D
        (by rw [PolynomialRingsNs1414.mvpoly_poly_iff_lem_8]; exact hS)
      exact ⟨a, by rw [← hD, ha, PolynomialRingsNs1414.mvpoly_poly_iff_lem_8]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_step_hyp_18126.1 a
      have hcell : IsCardLePred18 g (M' a).card_le_of_prime_lem_16 := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).card_le_of_prime_lem_16 ∈ Set.range cell := by
        rw [h_step_hyp_9402.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).wittSubspaceDef_20 ∘ co), (h_step_hyp_9402.forms K M formHeight _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.CoreArithmeticNs3540 (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, h_step_hyp_42678, -⟩, hN, -⟩, -, -⟩ := h_step_hyp_18126.1 a
    have hne' : ∀ p ∈ Genus.matrixLinearDef_1268 g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      coeff_ne_zero_of_val_lem (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have h_eq_hyp_6278 : (M' a).toCoreArithmeticNs2430.ArtinGaloisNs2700 :=
      (mvpoly_poly_eventually_lem_40.cells.val_fld_4366 K g (M' a).toCoreArithmeticNs2430 hg hVc).2.1 hsK.ne_zero hN hne'
    have h_step_hyp_61488 : M.toCoreArithmeticNs2430.ArtinGaloisNs2700 := (mvpoly_poly_eventually_lem_40.cells.val_fld_4366 K g (M' a).toCoreArithmeticNs2430 hg hVc).2.2.1 M.toCoreArithmeticNs2430
      _ _ (PolynomialRingsNs1414.matrix_linear_prop_lem_1214 mvpoly_poly_eventually_lem_40.cells M.toCoreArithmeticNs2430 (M' a).toCoreArithmeticNs2430 Φ h_step_hyp_42678) h_eq_hyp_6278
    let ι := algebraMap K (AlgebraicClosure K)
    have h_eq_hyp_6844 : (M.map ι).toCoreArithmeticNs2430.ArtinGaloisNs2700 :=
      (mvpoly_poly_eventually_lem_40.cells.val_fld_4366 K g M.toCoreArithmeticNs2430 hg formHeight.1.1).2.2.2 _ ι h_step_hyp_61488
    have h_eq_hyp_8996 := PolynomialRingsNs1414.matrix_linear_prop_lem_74 mvpoly_poly_eventually_lem_40 val_fld_1096 hg hsK M formHeight ι
    have hnot := (mvpoly_poly_eventually_lem_40.cells.val_fld_4366 _ g (M.map ι).toCoreArithmeticNs2430 hg h_eq_hyp_8996.1.1).1 h_eq_hyp_6844
    have h_step_hyp_30238 : (M.map ι).card_le_of_prime_lem_16 = cell Q.base := by
      rw [h_step_hyp_9402.cells.1]
      exact h_eq_hyp_8996.1.2.2.2
    have hdisc := h_step_hyp_9402.discr (AlgebraicClosure K) (M.map ι) Q.base
      (PolynomialRingsNs1414.val_eq_lem_350 g) h_eq_hyp_8996.2 h_eq_hyp_8996.1.2.2.1 h_step_hyp_30238
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).wittSubspaceDef_20 ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [PolynomialRingsNs1414.artin_galois_eq_lem_9782, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [PolynomialRingsNs1414.mvpoly_poly_iff_lem_8] at hic
    exact hnot hic.1

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
