import Proofs.MvPolynomial.MvpolyFinsetCard24
import Proofs.Valuation.ValuationPolyComplexLe
set_option autoImplicit false
noncomputable section

namespace AuxNs5378.K.aux_sym_9636
open aux_sym_4729 aux_sym_4729.aux_sym_4970 aux_sym_4729.AuxNs924 Set
attribute [local irreducible] aux_sym_9569
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem aux_eq_lem_11687 [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (poly_le_lem_56 h).1
  have t : ∀ c ∉ aux_sym_676 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(aux_sym_676 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (aux_sym_676 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((aux_sym_676 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem aux_lem_17313 {x y : K} (h : aux_sym_1701 g x) (h' : aux_sym_1701 g y) : aux_sym_1701 (ack 4 (g + 18)) (x - y) := by
  have l := aux_sym_2349 4 (g + 2)
  have := aux_lem_16060 (aux_sym_8505 h (by omega)) (aux_lem_24486 (aux_lem_17504 (c := -1) (R := g + 2) (by simp; omega) (by omega)) (aux_sym_8505 h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact aux_sym_8505 this (aux_le_lem_1168 _ _)
open MvPolynomial
theorem aux_lem_26662 {P Q : MvPolynomial σ K} (h : AuxNs30 g P) (h' : AuxNs30 g Q) : AuxNs30 (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact aux_lem_17313 (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem aux_sym_2284 {c : k} : aux_sym_1701 g (algebraMap k K c) ↔ aux_sym_1701 g c := by
  simp only [aux_sym_1701, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem aux_lem_29793 {P : MvPolynomial σ k} : AuxNs30 g (map (algebraMap k K) P) ↔ AuxNs30 g P := by
  simp only [AuxNs30, coeff_map, aux_sym_2284, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : AuxNs165.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem aux_lem_7174 [Fintype σ] (z : σ → K) (P : MvPolynomial (AuxNs165.ι K (σ → K)) k) : aux_sym_4729.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [aux_sym_4729.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem aux_sym_196 {c : K} (h : aux_sym_1701 g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem aux_decl_209 {P : MvPolynomial σ K} (h : AuxNs30 g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ aux_sym_196 (h.2 n)
end AuxNs5378.K.aux_sym_9636
