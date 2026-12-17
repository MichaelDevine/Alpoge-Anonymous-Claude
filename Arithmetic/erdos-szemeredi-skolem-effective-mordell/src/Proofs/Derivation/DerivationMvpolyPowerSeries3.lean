module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

namespace AuxNs6259

variable {E M : Type} [CommRing E]

def aux_sym_1286 (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem coeff_eq_lem_146 (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (aux_sym_1286 D p).coeff β = D (p.coeff β) := by
  classical
  unfold aux_sym_1286
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem mvpoly_eq_of_ring_hom_lem_8 {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (aux_sym_1286 D p) = aux_sym_1286 D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, coeff_eq_lem_146 _ hD, coeff_eq_lem_146 _ hD', MvPolynomial.coeff_map, h]

theorem mvpoly_eq_of_ring_hom_lem_19 [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (mvpolyCoeffSumDef_23 D p) = mvpolyCoeffSumDef_23 D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * aux_sym_1286 (D i) p) =
    ∑ i, MvPolynomial.X i * aux_sym_1286 (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, mvpoly_eq_of_ring_hom_lem_8 _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def auxDef_8480 (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := aux_sym_1286 D
      map_add' := fun p q => by
        ext β
        simp [coeff_eq_lem_146]
      map_smul' := fun r p => by
        ext β
        simp [coeff_eq_lem_146] }
    (fun p q => by
      classical
      ext β
      change (aux_sym_1286 D (p * q)).coeff β = (p * aux_sym_1286 D q + q * aux_sym_1286 D p).coeff β
      rw [coeff_eq_lem_146 _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, coeff_eq_lem_146 _ (map_zero D), coeff_eq_lem_146 _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end AuxNs6259

open AuxNs6259 in
theorem aux_lem_2594 : AuxNs6259 := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • auxDef_8480 (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => mvpolyCoeffSumDef_23 (fun i => D i) g + f * g)^[n] 1) =
        (fun g => mvpolyCoeffSumDef_23 (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          mvpoly_eq_of_ring_hom_lem_19 _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [aux_decl_96, PowerSeries.coeff_mk, map_rat_smul, key]

end AuxNs3019.AuxNs6255
