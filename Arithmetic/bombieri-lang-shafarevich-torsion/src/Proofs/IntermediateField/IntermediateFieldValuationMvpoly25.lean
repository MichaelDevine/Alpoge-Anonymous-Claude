module
public import Proofs.General.AuxLemmas259
public import Proofs.Finset.FinsetCoeffSum

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped NNReal
open aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816

namespace AuxNs4333

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def aux_sym_3533 (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem coeff_le_of_mvpoly_lem_10 (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ aux_sym_3533 u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem of_mvpoly_lem_383 (P : MvPolynomial (Fin g) E) :
    AuxNs5667 u (P : MvPowerSeries (Fin g) E) (aux_sym_3533 u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact coeff_le_of_mvpoly_lem_10 u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [aux_sym_3533]⟩

theorem eq_of_nnreal_lem_113 {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : AuxNs5667 u G a)
    (hb : AuxNs5667 u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem of_mvpoly_lem_331 (P Q : MvPolynomial (Fin g) E) : aux_sym_3533 u (P * Q) = aux_sym_3533 u P * aux_sym_3533 u Q := by
  have h1 := of_mvpoly_lem_383 u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact eq_of_nnreal_lem_113 u h1 (aux_lem_24867 E ℝ≥0 g u _ _ _ _ (of_mvpoly_lem_383 u P) (of_mvpoly_lem_383 u Q))

theorem le_of_mvpoly_lem_147 (P Q : MvPolynomial (Fin g) E) : aux_sym_3533 u (P + Q) ≤ max (aux_sym_3533 u P) (aux_sym_3533 u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (coeff_le_of_mvpoly_lem_10 u P d) (coeff_le_of_mvpoly_lem_10 u Q d))

theorem eq_zero_of_mvpoly_lem_31 {P : MvPolynomial (Fin g) E} (h : aux_sym_3533 u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := coeff_le_of_mvpoly_lem_10 u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def valuationDef_13 : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := aux_sym_3533 u
  map_zero' := by simp [aux_sym_3533]
  map_one' := by
    classical
    rw [aux_sym_3533, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := of_mvpoly_lem_331 u
  map_add_le_max' := le_of_mvpoly_lem_147 u

end AuxNs4333

open AuxNs4333 in
public theorem aux_lem_4933 : AuxNs2117 := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := valuationDef_13 u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (eq_zero_of_mvpoly_lem_31 u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end aux_sym_5167.aux_sym_6953.Dual
