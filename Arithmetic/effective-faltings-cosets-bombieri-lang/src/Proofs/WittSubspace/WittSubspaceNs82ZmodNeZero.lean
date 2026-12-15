module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville MvPolynomial NumberField

namespace WittSubspaceNs540

variable {p : ℕ} [Fact p.Prime]

theorem zmod_ne_zero_of_coeff_lem {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) = (n : MatrixLinearNs370.AlgClosureLoc6 p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p n).1 h0)

theorem witt_subspace_prop_of_witt_prod_lem {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (zmod_ne_zero_of_coeff_lem hN)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_840 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : coeffSumDef_4 (map f G) 0 1 = f (coeffSumDef_4 G 0 1) := by
  rw [coeffSumDef_4, coeffSumDef_4, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_720 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : polyMvpolyPolyDef_2 (map f G) = Polynomial.map f (polyMvpolyPolyDef_2 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polyMvpolyPolyDef_2]
  | add a b ha hb =>
    simp only [polyMvpolyPolyDef_2] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [polyMvpolyPolyDef_2] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end WittSubspaceNs540

theorem prime_eq_lem_32 : WittSubspaceNs540 := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ h_step_hyp_61374 u w hq hG hΔ h_step_hyp_22856 hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have h_step_hyp_52116 : ∀ i, IsUnit (σ i Δ) := WittSubspaceNs540.witt_subspace_prop_of_witt_prod_lem σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (coeffSumDef_4 G 0 1)) := fun i => by
    have h := h_step_hyp_52116 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_step_hyp_52592 : ∀ i, IsUnit (σ i h_step_hyp_61374) := fun i => by
    have h := h_step_hyp_52116 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [WittSubspaceNs540.polynomial_rings_eq_of_mvpoly_poly_lem_840]; exact hlead i) (σ i h_step_hyp_61374) (u.map (σ i)) (w.map (σ i)) (h_step_hyp_52592 i)
    (by rw [WittSubspaceNs540.polynomial_rings_eq_of_mvpoly_poly_lem_720, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, h_step_hyp_22856, Polynomial.map_C])
  choose θ hθ h_step_hyp_18622 using hroots
  refine ⟨⟨fun i => σ i (coeffSumDef_4 G 0 1), θ, fun _ => ![(s₀ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact WittSubspaceNs540.zmod_ne_zero_of_coeff_lem hs
    · exact WittSubspaceNs540.zmod_ne_zero_of_coeff_lem hn
    · exact WittSubspaceNs540.zmod_ne_zero_of_coeff_lem hM
  · rw [SchemesCurvesNs564.sum_eq_lem_32]
    dsimp only
    rw [← WittSubspaceNs540.polynomial_rings_eq_of_mvpoly_poly_lem_840]
    exact (h_step_hyp_18622 i).symm

end Arithmetic2.WittSubspaceNs82
