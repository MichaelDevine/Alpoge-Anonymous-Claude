module
public import Proofs.MvPolynomial.MvpolyIdealPrime4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem mvpoly_le_of_ring_hom_lem_2 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

theorem aux_lem_5911 : auxDef_12307 := by
  intro h_step_32556 G hG ι _ _ V s hV K _ f hf
  obtain ⟨hcard, h_step_32307, hΔ, -⟩ := hV
  obtain ⟨a₀, ha₀⟩ := h_step_32556 ι V K f hf
  have h_step_32633 : Fintype.card V.dependent ≤ s :=
    (Fintype.card_coe V.dependent).trans_le ((Finset.card_le_univ _).trans hcard)
  have h_step_39671 : (map (Int.castRingHom K) V.Δ).totalDegree ≤ s :=
    (mvpoly_le_of_ring_hom_lem_2 _ _).trans hΔ
  obtain ⟨a, ha, c, hc, h_step_41959⟩ := hG (2 * s) K ι V.dependent
    (fun i => map (Int.castRingHom K) (V.eqn i)) (map (Int.castRingHom K) V.Δ) f
    (by omega) (fun j => (mvpoly_le_of_ring_hom_lem_2 _ _).trans ((h_step_32307 j).1.trans (by omega)))
    (h_step_39671.trans (by omega)) ⟨a₀, ha₀⟩
  set d := f.totalDegree
  set g := G (2 * s)
  have hab : a ≤ (g + 1) * (d + 1) := by nlinarith
  set b := (g + 1) * (d + 1) - a
  refine ⟨fun i => map (Int.castRingHom K) V.Δ ^ b * c i, fun i => ?_, ?_⟩
  · have hb : b ≤ (g + 1) * (d + 1) := Nat.sub_le _ _
    calc (map (Int.castRingHom K) V.Δ ^ b * c i).totalDegree
        ≤ b * s + g * (d + 1) :=
          (totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_step_39671)) (h_step_41959 i))
      _ ≤ (g + 1) * (d + 1) * s + g * (d + 1) := by gcongr
      _ = (g + (g + 1) * s) * (d + 1) := by ring
  · have aux_sym_4200 : (g + 1) * (d + 1) = b + a := by omega
    rw [aux_sym_4200, pow_add, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end aux_sym_5167.aux_sym_6953
