module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly103
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerNeZero2
public import Proofs.Galois.GaloisIntermediateFieldDerivation5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial

namespace AuxNs1690

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem alg_hom_aeval_lem_8 (ω : AuxNs3590 ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.aux_sym_42 a o z D := by
  simp only [AuxNs3590.aux_sym_42, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem aux_sym_1622 (ω : AuxNs3590 ρ) {C L : Type} [Field C] [Field L] [Algebra k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.aux_sym_42 a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.aux_sym_42 a o y D') := by
  simp only [AuxNs3590.aux_sym_42, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end AuxNs1690

theorem aux_decl_599 : AuxNs1690 := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam aux_sym_6910
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := AuxNs1690.AuxNs6881 ω hω hξ hK hC lam aux_sym_6910
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := AuxNs1690.aux_lem_29186 hK q y t fun D i => by
    rw [AuxNs1690.alg_hom_aeval_lem_8 ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.auxDef_5983 o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', aux_sym_6666, hs, hy, aux_sym_1515⟩ := AuxNs1690.aux_lem_23307 (C := C) hρ G hx
  refine ⟨s.card, o', aux_sym_6666, hs, hy, fun D D' h_step_39735 i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨AuxStruct54, h_step_21322⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.aux_sym_42 a o' aux_sym_6666 D') =
      ∑ a, lam i a • ω.aux_sym_42 a o' (fun l => algebraMap C (AlgebraicClosure C) (aux_sym_6666 l)) AuxStruct54 := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      AuxNs1690.aux_sym_1622 ω _ o' aux_sym_6666 D' AuxStruct54 h_step_21322]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.aux_sym_42 a o (fun l => σ (x l)) AuxStruct54 =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * AuxStruct54 (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← AuxNs1690.alg_hom_aeval_lem_8 (C := C) ω lam o (fun l => σ (x l)) AuxStruct54 i, ← hxD (AlgebraicClosure C) σ AuxStruct54 i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.aux_sym_42 a o' aux_sym_6666 D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have aux_sym_6589 := fun a => aux_sym_1515 (AuxStruct54.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at aux_sym_6589
    simp only [aux_sym_6589, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, h_step_21322]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, h_step_39735]

end AuxNs3019.AuxNs3294
