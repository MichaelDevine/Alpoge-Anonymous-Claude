import Proofs.Galois.GaloisValuationDerivationEq2
import Proofs.Kaehler.KaehlerAlgHomSubgroupMem
import Proofs.Kaehler.KaehlerPolyAlgHomNeZero

open KaehlerDifferential

namespace aux_sym_5167.AuxNs5216.AuxNs5016

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem alg_hom_mem_lem_31 (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    aux_sym_7139 k w ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, h_step_31119, h_step_3914⟩ := aux_lem_24918 (k := k) (K := K) O hk
  have h_step_54337 : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : aux_sym_7139 k θ ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := alg_hom_mem_of_galois_lem_2 O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (h_step_31119 σ hσ)
    · exact Or.inr (h_step_3914 σ hσ)
  have h2 : aux_sym_7139 k (θ * w) ∈ aux_decl_422 k O (Set.range (algebraMap K E)) :=
    alg_hom_mem_of_galois_lem_2 O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, h_step_31119 σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (h_step_3914 σ hσ) (hconj σ)
  have e : aux_sym_7139 k w = aux_sym_7139 k (θ * w) - aux_sym_7139 k θ := by rw [aux_eq_lem_310 h_step_54337 hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem alg_hom_mem_lem_59 (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    aux_sym_7139 k y ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := aux_lem_3381 (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have h_step_2206 := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have h_step_34880 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : aux_sym_7139 k (y - c)⁻¹ ∈ aux_decl_422 k O (Set.range (algebraMap K E)) :=
    alg_hom_mem_lem_31 hk hs (fun σ hσ => by rw [h_step_34880, hfix σ hσ]) fun σ => by
      rw [h_step_34880]
      exact (h_step_2206 σ).2.1
  have h2 : aux_sym_7139 k ((y - c)⁻¹ * y) ∈ aux_decl_422 k O (Set.range (algebraMap K E)) :=
    alg_hom_mem_lem_31 hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, h_step_34880, hfix σ hσ]) fun σ => by
      rw [map_mul, h_step_34880, mul_comm]
      exact (h_step_2206 σ).2.2.1
  have e : aux_sym_7139 k y = aux_sym_7139 k ((y - c)⁻¹ * y) - aux_sym_7139 k (y - c)⁻¹ := by rw [aux_eq_lem_310 hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end aux_sym_5167.AuxNs5216.AuxNs5016

namespace aux_sym_5167.AuxNs5216

open AuxNs5016

theorem aux_lem_3117 : galoisAlgHomDef_3 := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [aux_sym_7139]
  obtain ⟨e, a, b, he, ha, hb, aux_sym_6589⟩ := aux_ne_zero_lem_240 (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with h_step_1823
  have hw : O.valuation w = 1 := by rw [h_step_1823, map_div₀, aux_sym_6589, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h_step_10609 : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [h_step_1823, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have h_step_54001 := alg_hom_mem_lem_59 hk hw h_step_10609
  have aux_sym_8200 : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [h_step_1823]
    field_simp
  have hsum : aux_sym_7139 k (algebraMap K E b) + e • aux_sym_7139 k y = aux_sym_7139 k (algebraMap K E a) + aux_sym_7139 k w := by
    rw [← aux_eq_lem_6416 hy0, ← aux_eq_lem_310 hb' (pow_ne_zero e hy0), aux_sym_8200, aux_eq_lem_310 ha' hw0]
  have hmem : e • aux_sym_7139 k y ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
    have e2 : e • aux_sym_7139 k y = aux_sym_7139 k (algebraMap K E a) + aux_sym_7139 k w - aux_sym_7139 k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (aux_lem_17188 ⟨a, rfl⟩) h_step_54001) (aux_lem_17188 ⟨b, rfl⟩)
  have h_step_45439 := aux_eq_lem_235 (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [h_step_45439]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_45439, inv_one])
  have aux_sym_7858 : aux_sym_7139 k y = (e : E)⁻¹ • (e • aux_sym_7139 k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [aux_sym_7858]
  exact aux_mem_lem_152 hinv hmem

end aux_sym_5167.AuxNs5216
