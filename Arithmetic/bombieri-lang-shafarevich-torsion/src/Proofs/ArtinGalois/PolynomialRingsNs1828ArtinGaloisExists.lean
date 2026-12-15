import Mathlib
set_option autoImplicit false

namespace SmoothHypersurfaces.PolynomialRingsNs1828
variable {k E ι : Type} [Field k] [Field E] [Algebra k E]
theorem artin_galois_exists_of_submodule_lem (δ : Derivation k E E) {V : Set E} {A : Subalgebra k E} (l : Algebra.adjoin k V ≤ A) (h : ∀ u ∈ V, δ u ∈ A) : ∀ a ∈ Algebra.adjoin k V, δ a ∈ A := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x q => exact h x q
  | algebraMap c => rw [δ.map_algebraMap]; exact zero_mem _
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y u v p q => rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; exact add_mem (mul_mem (l u) q) (mul_mem (l v) p)
theorem ideal_exists_of_prime_lem [Finite ι] (T : Set E) (δ : ι → Derivation k E E) (fg : (⊤ : IntermediateField k E).FG) (artinGaloisDef_540 : T.Finite) : ∃ A : Subalgebra k E, A.FG ∧
    IsFractionRing A E ∧ T ⊆ A ∧ ∃ δ' : ι → Derivation k A A, ∀ i (a : A), (δ' i a : E) = δ i a := by
  obtain ⟨G, hG⟩ := fg
  have fU := artinGaloisDef_540.union G.finite_toSet
  choose r artin_galois_iff_lem_86 s ms e using fun x : E => IntermediateField.mem_adjoin_iff_div.1 ((hG.ge.trans (IntermediateField.adjoin.mono k _ (T ∪ G) Set.subset_union_right))
    (IntermediateField.mem_top (x := x)))
  have h_step_hyp_38604 : T ⊆ T ∪ G := Set.subset_union_left
  generalize T ∪ G = U at fU artin_galois_iff_lem_86 ms h_step_hyp_38604
  let V := U ∪ ⋃ i, (fun u => (s (δ i u))⁻¹) '' U
  have l : Algebra.adjoin k U ≤ Algebra.adjoin k V := Algebra.adjoin_mono Set.subset_union_left
  have a : ∀ i, ∀ u ∈ U, δ i u ∈ Algebra.adjoin k V := fun i u m => by
    rw [e (δ i u), div_eq_mul_inv]
    exact mul_mem (l (artin_galois_iff_lem_86 _)) (Algebra.subset_adjoin (.inr (Set.mem_iUnion.2 ⟨i, u, m, rfl⟩)))
  have b := fun i => artin_galois_exists_of_submodule_lem (δ i) (V := V) le_rfl fun u m => m.elim (a i u) fun o => by
    obtain ⟨j, x, -, rfl⟩ := Set.mem_iUnion.1 o
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (Algebra.subset_adjoin m) 2)) (artin_galois_exists_of_submodule_lem (δ i) l (a i) _ (ms _))
  exact ⟨_, Subalgebra.fg_def.2 ⟨V, fU.union (Set.finite_iUnion fun i => fU.image _), rfl⟩, .of_field _ _ fun x => ⟨⟨_, l (artin_galois_iff_lem_86 x)⟩, ⟨_, l (ms x)⟩, e x⟩,
    h_step_hyp_38604.trans (Set.subset_union_left.trans Algebra.subset_adjoin), fun i => Derivation.mk' ⟨⟨fun x => ⟨δ i x, b i x x.2⟩, fun x y => Subtype.ext (map_add (δ i) x.1 y.1)⟩,
      fun c x => Subtype.ext ((δ i).map_smul c x.1)⟩ fun x y => Subtype.ext ((δ i).leibniz x.1 y.1), fun _ _ => rfl⟩
end SmoothHypersurfaces.PolynomialRingsNs1828
