import Proofs.PolynomialRings.PolynomialRingsNs1080Lift
import Proofs.CombinatoricsGraph.MatrixLinearNs1510MatrixLinearMatrix
set_option autoImplicit false
noncomputable section

namespace MatrixLinearNs2212.K.PolynomialRingsNs2020
open PureShimuraBounds PureShimuraBounds.PolynomialRingsNs1080 PureShimuraBounds.PolynomialRingsNs274 Set
attribute [local irreducible] tensorPower
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem polynomial_rings_eq_lem_5234 [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (card_ncard_nat_deg_le_lem h).1
  have t : ∀ c ∉ combinatorics_graph_eq_zero_of_mvpoly_poly_lem 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(combinatorics_graph_eq_zero_of_mvpoly_poly_lem 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (combinatorics_graph_eq_zero_of_mvpoly_poly_lem 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((combinatorics_graph_eq_zero_of_mvpoly_poly_lem 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem polynomial_rings_iff_lem_286 {x y : K} (h : PolynomialRingsNs410 g x) (h' : PolynomialRingsNs410 g y) : PolynomialRingsNs410 (ack 4 (g + 18)) (x - y) := by
  have l := polynomial_rings_le_lem_384 4 (g + 2)
  have := polynomial_rings_le_lem_932 (polynomial_rings_le_lem_1476 h (by omega)) (card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 (c := -1) (R := g + 2) (by simp; omega) (by omega)) (polynomial_rings_le_lem_1476 h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact polynomial_rings_le_lem_1476 this (polynomial_rings_le_lem_240 _ _)
open MvPolynomial
theorem mvpoly_poly_le_lem_288 {P Q : MvPolynomial σ K} (h : PolynomialRingsNs8 g P) (h' : PolynomialRingsNs8 g Q) : PolynomialRingsNs8 (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact polynomial_rings_iff_lem_286 (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem coeff_ne_zero_lem_18 {c : k} : PolynomialRingsNs410 g (algebraMap k K c) ↔ PolynomialRingsNs410 g c := by
  simp only [PolynomialRingsNs410, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem supp_coeff_iff_of_mvpoly_poly_lem_6 {P : MvPolynomial σ k} : PolynomialRingsNs8 g (map (algebraMap k K) P) ↔ PolynomialRingsNs8 g P := by
  simp only [PolynomialRingsNs8, coeff_map, coeff_ne_zero_lem_18, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : MatrixLinearNs44.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem witt_subspace_eq_lem_746 [Fintype σ] (z : σ → K) (P : MvPolynomial (MatrixLinearNs44.ι K (σ → K)) k) : PureShimuraBounds.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [PureShimuraBounds.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem matrix_linear_exists_of_poly_lem {c : K} (h : PolynomialRingsNs410 g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem finrank_exists_of_card_abs_lem {P : MvPolynomial σ K} (h : PolynomialRingsNs8 g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ matrix_linear_exists_of_poly_lem (h.2 n)
end MatrixLinearNs2212.K.PolynomialRingsNs2020
