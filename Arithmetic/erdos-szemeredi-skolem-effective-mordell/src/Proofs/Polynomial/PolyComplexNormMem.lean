import Proofs.Polynomial.PolyComplexFinset2
import Proofs.Polynomial.PolyComplexSum

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem complex_norm_mem_of_poly_lem [DecidableEq (ℂ × ℂ[X])] {s : ℕ} {β : Fin s → ℂ}
    (Q : Fin s → ℂ[X]) (hβ : Function.Injective β) (x : ℝ) (m : ℕ) :
    dominantPartInternal β Q x m =
      (∑ p ∈ (Finset.univ.image fun i => (β i, Q i)).filter (fun p => ‖p.1‖ =
          (((Finset.univ.image fun i => (β i, Q i)).sup fun p => ‖p.1‖₊ : NNReal) : ℝ)),
        p.2.eval (x : ℂ) * p.1 ^ m).re := by
  rw [Finset.filter_image, Finset.sum_image fun i _ j _ hij => hβ (Prod.ext_iff.mp hij).1,
    Finset.sup_image]
  rfl

theorem eq_of_poly_complex_lem_14 {u : ℕ → ℤ} {L r s s' : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]} (h : IsClassFormInternal u L r β Q)
    (h' : IsClassFormInternal u L r β' Q') (x : ℝ) (m : ℕ) :
    dominantPartInternal β Q x m = dominantPartInternal β' Q' x m := by
  classical
  have himage : (Finset.univ.image fun i => (β i, Q i)) =
      Finset.univ.image fun j => (β' j, Q' j) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, hj'⟩ := eq_of_poly_complex_lem_2 aux_lem_21004 h h' i
      exact ⟨j, by rw [hj, hj']⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi, hi'⟩ := eq_of_poly_complex_lem_2 aux_lem_21004 h' h j
      exact ⟨i, by rw [hi, hi']⟩
  rw [complex_norm_mem_of_poly_lem Q h.1, complex_norm_mem_of_poly_lem Q' h'.1, himage]

theorem complex_eval_eq_zero_of_poly_lem {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : Function.Injective β)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)) (x : ℝ)
    (m : ℕ) : (∑ i ∈ dominantIndices_2 β, (Q i).eval (x : ℂ) * β i ^ m).im = 0 := by
  choose c hc using hconj
  have hcc : ∀ i, c (c i) = i := fun i =>
    hβ (by rw [(hc (c i)).1, (hc i).1, Complex.conj_conj])
  have hmem : ∀ i ∈ dominantIndices_2 β, c i ∈ dominantIndices_2 β := by
    intro i hi
    simp only [dominantIndices_2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [(hc i).1, Complex.norm_conj, hi]
  rw [← Complex.conj_eq_iff_im, map_sum]
  refine Finset.sum_nbij' c c hmem hmem (fun i _ => hcc i) (fun i _ => hcc i) fun i _ => ?_
  have hx : (Q i).eval₂ (starRingEnd ℂ) (x : ℂ) = starRingEnd ℂ ((Q i).eval (x : ℂ)) := by
    simpa using Polynomial.eval₂_hom (p := Q i) (starRingEnd ℂ) (x : ℂ)
  rw [(hc i).1, (hc i).2, Polynomial.eval_map, hx, map_mul, map_pow]

end aux_sym_5167.AuxNs191.AuxNs80
