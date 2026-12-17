module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25
public import Proofs.Scheme.SchemeSheafMvpolyMem
public import Proofs.MvPolynomial.MvpolyIdealFinsupp
public import Proofs.Scheme.SchemeMvpolyLocalizationNeZero
public import Proofs.Derivation.DerivationKaehlerMvpoly11

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry AuxNs4306

attribute [-instance] AuxNs4306.witt_lem_2

private lemma aux_lem_33189 {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma kaehler_lem_13 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (aux_sym_799 : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [aux_lem_33189, aux_lem_33189, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht aux_sym_799)]

private lemma kaehler_lem_8 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (aux_sym_799 : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [aux_lem_33189, aux_lem_33189, smul_smul, mul_assoc, mul_inv_cancel₀ aux_sym_799, mul_one]

private lemma kaehler_lem {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (aux_sym_799 : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [aux_lem_33189, aux_lem_33189, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma kaehler_lem_9 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (aux_sym_799 : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [aux_lem_33189, aux_lem_33189, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma aux_ne_zero_lem_334 : auxDef_2334 - 1 ≠ 0 := by
  intro h
  have h1 : auxDef_2334 = 1 := sub_eq_zero.mp h
  apply aux_lem_25625
  change KaehlerDifferential.D ℚ matrixDef_191.K auxDef_2334 = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma number_field_mvpoly_lem_2 {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (mvpolyDef_128.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [mvpolyDef_128]

private lemma aux_lem_5307 :
    algHomAevalDef_6 0 = auxDef_2334 * (auxDef_2334 - 1) := by
  refine (number_field_mvpoly_lem_2 (A := matrixDef_191.K)
    (fun i => aux_sym_8884 i / aux_sym_8884 0)).trans ?_
  change (1 : matrixDef_191.K) / 1 * (auxDef_2334 / 1) * (auxDef_2334 / 1 - 1 / 1) = _
  ring

private lemma aux_lem_8689 :
    algHomAevalDef_6 1 = auxDef_2334⁻¹ * (1 - auxDef_2334⁻¹) := by
  have ht : auxDef_2334 ≠ 0 := aux_lem_12798
  refine (number_field_mvpoly_lem_2 (A := matrixDef_191.K)
    (fun i => aux_sym_8884 i / aux_sym_8884 1)).trans ?_
  change (1 : matrixDef_191.K) / auxDef_2334 * (auxDef_2334 / auxDef_2334) *
    (auxDef_2334 / auxDef_2334 - 1 / auxDef_2334) = _
  rw [div_self ht, one_div, mul_one]

theorem aux_lem_30110 : auxDef_6732 := by
  intro heq i x
  have ht : auxDef_2334 ≠ 0 := aux_lem_12798
  have aux_sym_799 : auxDef_2334 - 1 ≠ 0 := aux_ne_zero_lem_334
  rcases aux_sym_5552 x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : AuxNs1037 (X := aux_sym_3157) x auxDef_1694 :=
      (aux_lem_16601 x).1.1 hx
    have hs' : algebraMap (matrixDef_191.X.presheaf.stalk x) matrixDef_191.K s =
        auxDef_2334 := hs
    refine ⟨0, hx, auxDef_5081 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (matrixDef_191.X.presheaf.stalk x) matrixDef_191.K
        (matrixDef_191.X.presheaf.germ (auxDef_5081 0).1 x hx h) =
        auxDef_2334 * (auxDef_2334 - 1) := (hg x hx).trans aux_lem_5307
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact kaehler_lem_13 (k := ℚ) auxDef_2334 ht aux_sym_799
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact kaehler_lem_8 (k := ℚ) auxDef_2334 aux_sym_799
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : AuxNs1037 (X := aux_sym_3157) x auxDef_1694⁻¹ :=
      (aux_lem_16601 x).2.1 hx
    have hs' : algebraMap (matrixDef_191.X.presheaf.stalk x) matrixDef_191.K s =
        auxDef_2334⁻¹ := hs
    refine ⟨1, hx, auxDef_5081 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (matrixDef_191.X.presheaf.stalk x) matrixDef_191.K
        (matrixDef_191.X.presheaf.germ (auxDef_5081 1).1 x hx h) =
        auxDef_2334⁻¹ * (1 - auxDef_2334⁻¹) := (hg x hx).trans aux_lem_8689
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (matrixDef_191.X.presheaf.stalk x) matrixDef_191.K (-s) =
        -auxDef_2334⁻¹ :=
      ((algebraMap (matrixDef_191.X.presheaf.stalk x) matrixDef_191.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact kaehler_lem (k := ℚ) auxDef_2334 ht aux_sym_799
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact kaehler_lem_9 (k := ℚ) auxDef_2334 ht aux_sym_799

end aux_sym_5167.V.aux_sym_956
