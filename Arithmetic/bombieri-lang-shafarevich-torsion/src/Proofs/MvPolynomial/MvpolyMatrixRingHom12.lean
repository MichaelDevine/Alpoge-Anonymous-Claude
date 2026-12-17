import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq11

set_option autoImplicit false
noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_7037
open Filter hiding map

namespace aux_sym_7646.E
theorem aux_lem_30992 : AuxStruct3 → AuxStruct338 → complexDef_376 → ringHomDef_137 → intermediateFieldEventuallyFilterDef_2 → ringHomDef_22 → intermediateFieldAlgHomCoeffDef → AuxNs416 complexDef_476 := by
  rintro o aux_sym_8995 gi aux_sym_7356 aux_sym_6077 tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, aux_sym_49 n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases aux_sym_1303 : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (aux_sym_1303 u).elim⟩
  by_cases gc : matrixCoeffEvalDef (aux_sym_6188 y) (N - (n + 1)) e (aux_sym_3187 G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have aux_sym_3431 := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := aux_sym_2359.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → aux_sym_6188 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, aux_sym_4243⟩ : ∃ F : aux_sym_6570 s N K, map (algebraMap K ℂ) F = aux_sym_3187 G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (aux_sym_3187 G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, optionSumDef E k (algebraMap K ℂ ∘ z) τ ∧ AuxNs3684 k (aux_sym_3187 G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← aux_sym_4243] at aux_sym_3431 gc ⊢
  have aux_sym_6713 := ((o.fld_484 s N n d a b K F).2 ℂ _).1 aux_sym_3431
  obtain ⟨p, m, τ, π, g, aux_sym_5436, aux_sym_1305, ga, fr⟩ := fib s N n d a b K F {Set.range z} aux_sym_1303.1 aux_sym_1303.2 aux_sym_6713 (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (aux_sym_7356 s N _ d e K ℂ _ F aux_sym_6713.aux_sym_3079).2 O _ (en O (zero_mem O) l) gc, (o.aux_sym_6299 s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : aux_sym_6299 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (aux_sym_6299 g.val (map (algebraMap K _) F)) := by
    rw [((o.aux_sym_6299 s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((aux_sym_8995.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (aux_sym_2359.aux_sym_299 (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ aux_sym_2359.aux_sym_208 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (aux_sym_2359.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, aux_sym_9507 b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((aux_sym_8995.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (aux_sym_2359.aux_sym_299 ψ (fun a => hψ ▸ aux_sym_2359.aux_sym_208 ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, aux_sym_6077 _ K p m z τ π top aux_sym_5436 aux_sym_1305 fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end aux_sym_7646.E
