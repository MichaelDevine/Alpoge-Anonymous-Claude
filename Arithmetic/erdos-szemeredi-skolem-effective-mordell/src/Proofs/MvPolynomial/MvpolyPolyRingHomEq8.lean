module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq16
public import Proofs.MvPolynomial.MvpolyRingHomFinsetLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs1574
open Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs6469 MvpolyPolyNs

variable {π S : Type} [Field S] {s : ℕ}

theorem mvpoly_aeval_eq_lem_65 (p : π → S) (H : MvPolynomial (π ⊕ Fin s) ℤ) :
    spec p H = MvPolynomial.map (MvPolynomial.aeval p).toRingHom (split H) := by
  have h : (spec (s := s) p) = (MvPolynomial.map (MvPolynomial.aeval p).toRingHom).comp
      ((MvPolynomial.sumAlgEquiv ℤ (Fin s) π).toRingHom.comp (MvPolynomial.rename Sum.swap).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec]
    · intro v
      cases v <;> simp [spec]
  exact RingHom.congr_fun h H

theorem mvpoly_coeff_iff_lem_2 (p : π → S) (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    F.map (spec p) = 0 ↔ ∀ k μ, MvPolynomial.aeval p ((split (F.coeff k)).coeff μ) = 0 := by
  constructor
  · intro h k μ
    have h1 := congrArg (fun q => (q.coeff k).coeff μ) h
    simpa [mvpoly_aeval_eq_lem_65, MvPolynomial.coeff_map] using h1
  · intro h
    ext k μ
    simpa [mvpoly_aeval_eq_lem_65, MvPolynomial.coeff_map] using h k μ

theorem aux_lem_26256 (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) (r : ℕ) (hF : ∀ k, aux_sym_388 r (F.coeff k)) :
    ∃ (κ : Type) (_ : Fintype κ) (E : κ → MvPolynomial π ℤ), (∀ i, aux_sym_388 r (E i)) ∧
      ∀ (S : Type) [Field S] (p : π → S), F.map (spec p) = 0 ↔ ∀ i, MvPolynomial.aeval p (E i) = 0 := by
  classical
  refine ⟨Σ k : Fin (F.natDegree + 1), (split (F.coeff k)).support, inferInstance,
    fun i => (split (F.coeff i.1)).coeff i.2, fun i => coeff_of_mvpoly_lem_5 (hF _) _, fun S _ p => ?_⟩
  rw [mvpoly_coeff_iff_lem_2]
  constructor
  · intro h i
    exact h _ _
  · intro h k μ
    by_cases hk : k ≤ F.natDegree
    · by_cases hμ : μ ∈ (split (F.coeff k)).support
      · exact h ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨μ, hμ⟩⟩
      · rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp [split]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs1574
