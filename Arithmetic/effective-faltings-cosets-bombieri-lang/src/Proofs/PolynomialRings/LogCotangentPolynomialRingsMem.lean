module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.PolynomialRings.PolynomialRingsNs854PolynomialRingsMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs854MatrixLinearFinrank
public import Proofs.ArtinGalois.PolynomialRingsNs854MvpolyPoly296

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial

namespace PolynomialRingsNs854
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

theorem polynomial_rings_mem_lem_634 [CharZero k] (h_step_hyp_26852 : MatrixLinearNs2620) (hρ : Homogeneous2 ρ)
    (hσ : Homogeneous2 σ) (G : ω.PolynomialRingsNs1508) (hω : ω.IsMvpolyPolySumExistsPred) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.CoreArithmeticNs62 E} (hP : P.ConvexMeasureNs74 z) (hs : (core_arithmetic_prop_of_inj_lem ω σ).WittSubspaceNs904 z) :
    ∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, h_coeff_ne_hyp, h_step_hyp_59752, hadj, h_step_hyp_21528, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.IsAbelianHeightsEqZeroPred8 o ξ :=
    ⟨hΛ, h_step_hyp_59752, fun i => by simpa [aeval_map_algebraMap] using h_step_hyp_21528 (Sum.inl i)⟩
  obtain ⟨Ξ, h_step_hyp_60028⟩ : ∃ Ξ : G.CoreArithmeticNs62 K, Ξ.ConvexMeasureNs74 ξ :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [h_step_hyp_59752]; exact one_ne_zero⟩
  have hsub := h_step_hyp_26852 k r ι ρ hρ ω G hω E K o ξ Ξ hξ h_step_hyp_60028 hadj (matrix_linear_prop_of_finrank_submodule_lem_4 hω hξ hadj hpos hrank)
  have hP1 : P.ConvexMeasureNs74 fun l => z l / z o := by
    convert hP.smul (inv_ne_zero h_coeff_ne_hyp) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_step_hyp_13968 : Ξ.Specialises E P :=
    (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_60028 hP1 h_step_hyp_59752 (div_self h_coeff_ne_hyp)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.CoreArithmeticNs62 E) :=
    { carrier := {b | Ξ.Specialises E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact h_step_hyp_13968
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha h_step_hyp_13968 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P h_step_hyp_13968 ha h_step_hyp_13968
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := mvpoly_poly_prop_lem_296 (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_step_hyp_43226
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.CoreArithmeticNs62 E, p.ConvexMeasureNs74 x ∧ Ξ.Specialises E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_step_hyp_59752])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.CoreArithmeticNs62 E, p.ConvexMeasureNs74 x :=
        PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ (fun i => by
          have := hmem x hx _ (h_step_hyp_21528 (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_60028 hp h_step_hyp_59752 hxo).2 (hmem x hx), hxo⟩
    choose! pt matrix_linear_exists_lem_288 using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := matrix_linear_exists_lem_288 x hx
      obtain ⟨hpy, -, hyo⟩ := matrix_linear_exists_lem_288 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.artin_galois_ne_zero_lem_280 hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_mem_hyp_2690 : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (matrix_linear_exists_lem_288 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, h_mem_hyp_2690 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have h_step_hyp_34178 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (h_step_hyp_60028.ideal_iff_lem_104 hσ).2 fun i => by simpa [aeval_map_algebraMap] using h_step_hyp_21528 (Sum.inr i)
    have hb' : Ξ.Specialises E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_step_hyp_34178 i)
    rwa [aeval_map_algebraMap] at this

theorem matrix_linear_iff_of_ideal_lem_6 (hρ : Homogeneous2 ρ) (hσ : Homogeneous2 σ) (G : ω.PolynomialRingsNs1508) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.CoreArithmeticNs62 L} (h : Q.ArtinGaloisNs2186 σ) : (G.map hρ f Q).ArtinGaloisNs2186 σ := by
  have hQ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q
  refine ((G.polynomial_rings_eq_lem_3870 hρ f hQ).ideal_iff_lem_104 hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.ideal_iff_lem_104 hσ).1 h i, map_zero]

end PolynomialRingsNs854

open PolynomialRingsNs854 in
theorem polynomial_rings_eq_zero_lem_388 : PolynomialRingsNs854 := by
  intro h_step_hyp_26852 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω polynomial_rings_eq_lem_148 hsize σ hσ hcard h_ne_zero_hyp_1246 F E _ _ _ _ _ _ _ _ z P hP h_step_hyp_23300
  have h_abs_hyp_52 : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.mvpoly_poly_iff_lem_6 hρ i
    · exact (hP.ideal_iff_lem_104 hσ).1 h_step_hyp_23300 i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := h_abs_hyp_52 i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.polynomial_rings_eq_lem_40
  have h_coeff_ne_hyp : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior ω.Λ z := ⟨o, hΛ, h_coeff_ne_hyp⟩
  by_cases hs : (core_arithmetic_prop_of_inj_lem ω σ).WittSubspaceNs904 fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.CoreArithmeticNs62 (AlgebraicClosure F), P'.ConvexMeasureNs74 z' :=
      PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_coeff_ne_hyp⟩
    obtain ⟨H', h_step_hyp_38160, h_step_hyp_20160⟩ := polynomial_rings_mem_lem_634 h_step_hyp_26852 hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (G.polynomial_rings_eq_lem_3870 hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := h_step_hyp_38160
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.matrix_linear_eq_lem_104 hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.matrix_linear_eq_lem_104 hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact matrix_linear_iff_of_ideal_lem_6 hρ hσ G f (h_step_hyp_20160 b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (polynomial_rings_prop_of_mvpoly_poly_lem_326 hρ hσ) (core_arithmetic_prop_of_inj_lem ω σ)
      (polynomial_rings_prop_of_mvpoly_poly_lem_426 σ hω) (convex_measure_prop_lem_1718 σ polynomial_rings_eq_lem_148) (polynomial_rings_prop_of_mvpoly_poly_lem_956 hsize hcard h_ne_zero_hyp_1246) F z hz hint hs

end Corollaries.LogCotangent
