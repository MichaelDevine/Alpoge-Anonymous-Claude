import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyMatrixDetExists

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace aux_sym_7646
namespace aux_sym_10
variable {N : ℕ} {A J : Type} [CommRing A] {G : J → aux_sym_123 N A}
theorem aux_sym_208 (j : J) : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
section
variable {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k}
theorem aux_sym_7477 : aux_sym_7508 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := ⟨fun h => ⟨h.1, fun j => h.2 _ (aux_sym_208 j)⟩, fun h => ⟨h.1, fun _ hf =>
  (Ideal.span_le.2 (Set.range_subset_iff.2 h.2) : gen G ≤ RingHom.ker (eval₂Hom φ x)) hf⟩⟩
theorem mvpoly_eval_iff_lem_4 (o : aux_sym_7508 (gen G) φ x) (w : Fin N → k) : w ∈ aux_decl_207 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun h j => h _ (aux_sym_208 j), fun h f hf => Submodule.span_induction (p := fun f _ => ∑ i, eval₂ φ x (pderiv i f) * w i = 0) ?_ (by simp) ?_ ?_ hf⟩
  · rintro _ ⟨j, rfl⟩
    exact h j
  · intro f g _ _ a b
    simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  · intro c f m a
    simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, o.2 f m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, a, mul_zero]
theorem det_eval_eq_lem {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (aux_sym_14 G ι κ) = ((Matrix.of fun j i => eval₂ φ x (pderiv i (G j))).submatrix ι κ).det := (eval₂Hom φ x).map_det _
end
section
variable [Fintype J] {d : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (d j))
include h
theorem comp {f : aux_sym_123 N A} (hf : f ∈ gen G) (k : ℕ) :
    ∃ q : J → aux_sym_123 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ homogeneousComponent k f = ∑ j, q j * G j := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  refine ⟨fun j => if d j ≤ k then homogeneousComponent (k - d j) (q j) else 0, fun j => ⟨?_, fun l => if_neg (not_le.2 l)⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => aux_decl_427 _ (h j) k
theorem aux_mem_lem_18 {f : aux_sym_123 N A} (hf : f ∈ gen G) (k : ℕ) : homogeneousComponent k f ∈ gen G := by
  obtain ⟨q, -, e⟩ := comp h hf k
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (aux_sym_208 j)
theorem aux_mem_lem_721 {f : aux_sym_123 N A} (hf : f ∈ aux_decl_279 (gen G)) (k : ℕ) : homogeneousComponent k f ∈ aux_decl_279 (gen G) := fun l => by
  obtain ⟨e, he⟩ := hf l
  have := aux_mem_lem_18 h he (k + e)
  rw [mul_comm, aux_decl_427 f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm] at this
  exact ⟨e, this⟩
end
variable {B : Type} [CommRing B] (ψ : A →+* B)
theorem aux_eq_lem_14447 : gen (aux_sym_10091 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem aux_eq_lem_644 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) : aux_sym_14 (aux_sym_10091 ψ G) ι κ = map ψ (aux_sym_14 G ι κ) := by
  rw [aux_sym_14, aux_sym_14, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map)
theorem aux_iff_lem_478 {k : Type} [Field k] {φ : B →+* k} {x : Fin N → k} : aux_sym_7508 (gen (aux_sym_10091 ψ G)) φ x ↔ aux_sym_7508 (gen G) (φ.comp ψ) x := by
  simp only [aux_sym_7477, aux_sym_10091, eval₂_map]
theorem aux_lem_21329 {c : ℕ} (h : ringHomEvalDef_3 c G) : ringHomEvalDef_3 c (aux_sym_10091 ψ G) := fun k _ φ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k _ x ((aux_iff_lem_478 ψ).1 o)
  refine ⟨ι, κ, map ψ u, fun j => (aux_eq_lem_14447 (G := G ∘ ι) ψ).ge ?_, by rwa [aux_eq_lem_644, ← map_mul, eval₂_map]⟩
  have := Ideal.mem_map_of_mem (map (σ := Fin N) ψ) (a j)
  rwa [map_mul] at this
end aux_sym_10
open aux_sym_10 in
theorem aux_lem_5272 : mvpolyRingHomEvalDef_6 := by
  intro N A J _ _ G
  refine ⟨fun k _ φ x => ⟨aux_sym_7477, fun o => ⟨mvpoly_eval_iff_lem_4 o, fun n w fr => ?_⟩⟩, fun d h => ⟨fun f hf => aux_mem_lem_18 h hf, fun f hf => aux_mem_lem_721 h hf, fun f hf k hk => ?_⟩,
    fun d c h ι κ => det_of_mvpoly_matrix_lem_3 _ fun i j => (h _).pderiv, fun B _ ψ => ⟨aux_eq_lem_14447 ψ, fun c => aux_eq_lem_644 ψ, fun c => ⟨fun h k _ φ x o => ?_, aux_lem_21329 ψ⟩, ?_⟩⟩
  · have r := aux_sym_332 (Matrix.of fun j i => eval₂ φ x (pderiv i (G j))) fr.1 fun v =>
      ((Set.ext_iff.1 fr.2 v).trans (mvpoly_eval_iff_lem_4 o v)).trans funext_iff.symm
    rw [Fintype.card_fin] at r
    have r' := Nat.eq_sub_of_add_eq r
    simp only [det_eval_eq_lem]
    exact ⟨by omega, aux_lem_18910 _ r', det_eq_zero_lem _ r'⟩
  · have := comp h hf k
    rwa [homogeneousComponent_eq_self hk] at this
  · obtain ⟨ι, κ, a⟩ := h k _ x ((aux_iff_lem_478 ψ).1 o)
    exact ⟨ι, κ, by rwa [aux_eq_lem_644, eval₂_map]⟩
  · rintro n d a b ⟨h, s, e, γ, c1, c2⟩
    refine ⟨fun j => (h j).map ψ, aux_lem_21329 ψ s, e, fun l S => map ψ (γ l S), fun l S => (c1 l S).map ψ, fun k _ φ x x0 hx => ?_⟩
    have o : aux_sym_7508 (gen (aux_sym_10091 ψ G)) φ x := ⟨x0, hx⟩
    have o' := (aux_iff_lem_478 ψ).1 o
    obtain ⟨w, c, li, sp, c0, v⟩ := c2 k (φ.comp ψ) x x0 o'.2
    refine ⟨w, c, li, sp.trans (Set.ext fun u => ?_), c0, fun l S => (eval₂_map _ _ _ _).trans (v l S)⟩
    rw [mvpoly_eval_iff_lem_4 o, mvpoly_eval_iff_lem_4 o']
    simp only [aux_sym_10091, pderiv_map, eval₂_map]
end aux_sym_7646
