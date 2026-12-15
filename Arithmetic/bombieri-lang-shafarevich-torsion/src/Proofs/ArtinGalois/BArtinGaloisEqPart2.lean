import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.MatrixLinearNs1934PolynomialRingsNs410
import Proofs.MatrixLinear.MatrixLinearNs2760TensorPower
set_option autoImplicit false

open Set
namespace ProjectiveVarieties.B
open MatrixLinearNs1934 MatrixLinearNs2760

theorem artin_galois_eq_lem_470 : PolynomialRingsStruct298 → CoreArithmeticNs162 → IsPolynomialRingsEqPred414 := by
  intro o IsConvexMeasureLePred102 n p E Ω R R' _ _ _ _ _ _ _ _ _ _ j₀ τ _ tb artinGaloisDef_1108 hn l₀ le r ψ artin_galois_prop_of_mvpoly_poly_lem_186
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers E).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨m, w₀, hw⟩ : ∃ (m : ℕ) (w : Fin m → R), IntermediateField.adjoin E (range w) = ⊤ := by
    obtain ⟨m, g, e⟩ := ((finite_range fun u : Fin r × Fin r => ψ u.1 / ψ u.2).subset (t := {a | ∃ i i', a = ψ i / ψ i'})
      fun _ ⟨i, i', h⟩ => ⟨(i, i'), h.symm⟩).fin_embedding
    exact ⟨m, g, by rw [e]; exact artin_galois_prop_of_mvpoly_poly_lem_186.2.2⟩
  have fg : UniformBounds.ArtinGaloisNs E R := by rw [UniformBounds.ArtinGaloisNs, ← hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  have fg' : UniformBounds.ArtinGaloisNs Ω R' := by rw [UniformBounds.ArtinGaloisNs, ← top l₀.1 l₀.2.1 hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  obtain ⟨η, hη⟩ : ∃ η : Fin n → R, IsTranscendenceBasis E η := by
    obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' E R
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans hn)
    exact ⟨_, b.comp_equiv e.symm⟩
  obtain ⟨s₁, absDef_436⟩ := o.core_arithmetic_eq_lem_8462 E R r ψ artinGaloisDef_1108 artin_galois_prop_of_mvpoly_poly_lem_186
  refine ⟨s₁ + 4, fun L _ _ _ _ ι tensorPower w => by_contra fun h => ?_⟩
  let _ : Algebra AlgebraicNumbers R := ((algebraMap E R).comp (algebraMap AlgebraicNumbers E)).toAlgebra
  have : IsScalarTower AlgebraicNumbers E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have abelianHeightsDef_526 := artin_galois_prop_of_mvpoly_poly_lem_186.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (o.artin_galois_eq_lem_2130 AlgebraicNumbers E R fg artinGaloisDef_1108 r ψ artin_galois_prop_of_mvpoly_poly_lem_186 (Fin (s₁ + 4)) L ι tensorPower).2.2 (by simp) e
  obtain ⟨F, _, _, _, j, hj, t⟩ : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra L F) (j : L →+* F),
      (∀ c ∈ UniformBounds.Φ AlgebraicNumbers ψ ι, j c = algebraMap L F c) ∧ Transcendental L (j (algebraMap E L w)) := by
    obtain ⟨F, _, _, j, hj, t⟩ := ncard_supp_eq_zero_of_lin_indep_lem (K := UniformBounds.Φ AlgebraicNumbers ψ ι) h
    exact ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, (algebraMap F _).comp j, fun c a =>
      (congrArg (algebraMap F _) (hj ⟨c, a⟩)).trans (IsScalarTower.algebraMap_apply L F _ c).symm,
      (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 t⟩
  obtain ⟨g, matrixLinearDef_936, hg⟩ := matrixDef (algebraMap L F) j M0
  obtain ⟨T, _, _, i', j', li, matrix_det_prod_eq_lem_42⟩ := absDef_436 L F _ ι (algebraMap L F) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ abelianHeightsDef_526)) tensorPower matrixLinearDef_936 fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj _ (m a)) q
  let _ : Algebra E F := ((algebraMap L F).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L F := .of_algebraMap_eq fun _ => rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let _ : Algebra E T := ((algebraMap F T).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F T := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s⟩ : Nonempty (Ω →ₐ[E] F) := ⟨IsAlgClosed.lift⟩
  obtain ⟨α, a1, a2⟩ := (o.sum_iff_lem_44.1 E Ω R' R ⟨j₀, l₀.1⟩ fg artinGaloisDef_1108 l₀.2).2.2 F T ⟨i', li.1⟩ s li.2
  let _ : Algebra Ω F := s.toRingHom.toAlgebra
  have : IsScalarTower E Ω F := .of_algebraMap_eq fun c => (s.commutes c).symm
  have k := (IsConvexMeasureLePred102 Ω F R' T α.toRingHom fg' ⟨a2, top_unique (li.2.1.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩))), li.2.2.trans l₀.2.2.symm⟩ n p).2 (j.comp (algebraMap E L) ∘ τ) le
    ⟨m, j' ∘ w₀, j' ∘ η, top matrix_det_prod_eq_lem_42.1 matrix_det_prod_eq_lem_42.2.1 hw, fun l => (coeff_ne_zero_lem_18 j' (artin_galois_eq_lem_8348 hη (w₀ l))).trans (by
      rintro _ ⟨_, ⟨c, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      · refine (coeff_ne_zero_lem_18 (j'.comp (algebraMap E R)) (abs_eq_lem_168 tb c)).trans ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact polynomial_rings_eq_lem_4174 (.inl ⟨a, (matrix_det_prod_eq_lem_42.1 _).symm⟩)
      · exact polynomial_rings_eq_lem_4174 (.inr ⟨b, rfl⟩))⟩
  refine t (bij_iff_lem.1 ((coeff_ne_zero_lem_18 (j.comp (algebraMap E L)) (abs_eq_lem_168 tb w)).trans ?_))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact bij_iff_lem.2 (((k a).restrictScalars E).tower_top L)

end ProjectiveVarieties.B
