module
public import Proofs.WittVector.WittNumberFieldMvpoly23
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 MvPolynomial NumberField

namespace AuxNs3312

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_7400 {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (aux_sym_1256.aux_sym_7932 p))) = (n : aux_sym_1256.aux_sym_7932 p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p n).1 h0)

theorem of_witt_ring_hom_lem {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (aux_sym_1256.aux_sym_7932 p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (aux_lem_7400 hN)

theorem eq_of_mvpoly_ring_hom_lem_44 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : auxDef_426 (map f G) 0 1 = f (auxDef_426 G 0 1) := by
  rw [auxDef_426, auxDef_426, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem eq_of_mvpoly_ring_hom_lem_37 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : mvpolyPolyAevalDef_5 (map f G) = Polynomial.map f (mvpolyPolyAevalDef_5 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyAevalDef_5]
  | add a b ha hb =>
    simp only [mvpolyPolyAevalDef_5] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [mvpolyPolyAevalDef_5] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end AuxNs3312

theorem aux_lem_4784 : AuxNs3312 := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ h_step_54303 u w hq hG hΔ h_step_20222 hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have h_step_46145 : ∀ i, IsUnit (σ i Δ) := AuxNs3312.of_witt_ring_hom_lem σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (auxDef_426 G 0 1)) := fun i => by
    have h := h_step_46145 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_step_46560 : ∀ i, IsUnit (σ i h_step_54303) := fun i => by
    have h := h_step_46145 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [AuxNs3312.eq_of_mvpoly_ring_hom_lem_44]; exact hlead i) (σ i h_step_54303) (u.map (σ i)) (w.map (σ i)) (h_step_46560 i)
    (by rw [AuxNs3312.eq_of_mvpoly_ring_hom_lem_37, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, h_step_20222, Polynomial.map_C])
  choose θ hθ h_step_16450 using hroots
  refine ⟨⟨fun i => σ i (auxDef_426 G 0 1), θ, fun _ => ![(s₀ : WittVector p (aux_sym_1256.aux_sym_7932 p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact AuxNs3312.aux_lem_7400 hs
    · exact AuxNs3312.aux_lem_7400 hn
    · exact AuxNs3312.aux_lem_7400 hM
  · rw [AuxNs3964.aux_sym_198]
    dsimp only
    rw [← AuxNs3312.eq_of_mvpoly_ring_hom_lem_44]
    exact (h_step_16450 i).symm

end aux_sym_5167.AuxNs477
