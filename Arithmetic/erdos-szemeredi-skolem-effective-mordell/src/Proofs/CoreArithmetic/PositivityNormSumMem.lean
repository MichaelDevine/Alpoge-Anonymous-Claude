import Proofs.CoreArithmetic.PositivityMatrixLinear1300
import Proofs.CoreArithmetic.PositivityNatDegSum

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem norm_sum_mem_of_inj_lem [DecidableEq (ℂ × ℂ[X])] {s : ℕ} {β : Fin s → ℂ}
    (Q : Fin s → ℂ[X]) (hβ : Function.Injective β) (x : ℝ) (m : ℕ) :
    dominantPart β Q x m =
      (∑ p ∈ (Finset.univ.image fun i => (β i, Q i)).filter (fun p => ‖p.1‖ =
          (((Finset.univ.image fun i => (β i, Q i)).sup fun p => ‖p.1‖₊ : NNReal) : ℝ)),
        p.2.eval (x : ℂ) * p.1 ^ m).re := by
  rw [Finset.filter_image, Finset.sum_image fun i _ j _ hij => hβ (Prod.ext_iff.mp hij).1,
    Finset.sup_image]
  rfl

theorem core_arithmetic_eq_lem_18300 {u : ℕ → ℤ} {L r s s' : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]} (h : IsClassForm u L r β Q)
    (h' : IsClassForm u L r β' Q') (x : ℝ) (m : ℕ) :
    dominantPart β Q x m = dominantPart β' Q' x m := by
  classical
  have himage : (Finset.univ.image fun i => (β i, Q i)) =
      Finset.univ.image fun j => (β' j, Q' j) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, hj'⟩ := core_arithmetic_exists_lem_44 nat_deg_sum_eq_lem_4 h h' i
      exact ⟨j, by rw [hj, hj']⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi, hi'⟩ := core_arithmetic_exists_lem_44 nat_deg_sum_eq_lem_4 h' h j
      exact ⟨i, by rw [hi, hi']⟩
  rw [norm_sum_mem_of_inj_lem Q h.1, norm_sum_mem_of_inj_lem Q' h'.1, himage]

theorem sum_eq_zero_of_inj_lem_4 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : Function.Injective β)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)) (x : ℝ)
    (m : ℕ) : (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).im = 0 := by
  choose c hc using hconj
  have hcc : ∀ i, c (c i) = i := fun i =>
    hβ (by rw [(hc (c i)).1, (hc i).1, Complex.conj_conj])
  have hmem : ∀ i ∈ dominantIndices β, c i ∈ dominantIndices β := by
    intro i hi
    simp only [dominantIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [(hc i).1, Complex.norm_conj, hi]
  rw [← Complex.conj_eq_iff_im, map_sum]
  refine Finset.sum_nbij' c c hmem hmem (fun i _ => hcc i) (fun i _ => hcc i) fun i _ => ?_
  have hx : (Q i).eval₂ (starRingEnd ℂ) (x : ℂ) = starRingEnd ℂ ((Q i).eval (x : ℂ)) := by
    simpa using Polynomial.eval₂_hom (p := Q i) (starRingEnd ℂ) (x : ℂ)
  rw [(hc i).1, (hc i).2, Polynomial.eval_map, hx, map_mul, map_pow]

end Arithmetic2.Roth.Positivity
