module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625

open Matrix

private theorem alg_hom_eq_of_matrix_ring_hom_lem {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem alg_hom_sum_exists_of_matrix_lem {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_step_16659 : Fin m → N) (h_step_36868 : ∀ t, e t ∈ V)
    (h_step_26873 : ∀ v ∈ V, v = ∑ t, v (h_step_16659 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_step_639 : ∀ t i, s (e t i) ∈ R)
    (h_step_22458 : ∀ t i, φ ⟨s (e t i), h_step_639 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have h_step_11079 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, aux_sym_10045⟩ := hV (e t) (h_step_36868 t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [aux_sym_10045, Matrix.mulVec_mulVec, h_step_11079, Matrix.one_mulVec]
  set aux_sym_783 : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), h_step_639 t q⟩
  have aux_sym_9599 : ∀ p, (aux_sym_783 p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (alg_hom_eq_of_matrix_ring_hom_lem (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), h_step_639 t q⟩) p
  set xR : N → R := ∑ t', aux_sym_783 (h_step_16659 t') • fun i => (⟨e t' i, heR t' i⟩ : R) with h_step_36812
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [h_step_26873 u huV]
    funext p
    simp only [h_step_36812, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← aux_sym_9599]; rfl
  have h_step_15633 : ∀ i, (⟨s (e t i), h_step_639 t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (alg_hom_eq_of_matrix_ring_hom_lem (R.val : R →+* Ω) A xR) i
    rw [hx, ← aux_sym_10045] at h
    exact h.symm
  refine ⟨fun t' => φ (aux_sym_783 (h_step_16659 t')), ?_⟩
  funext i
  rw [← h_step_22458, h_step_15633 i]
  have h := congrFun (alg_hom_eq_of_matrix_ring_hom_lem (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [h_step_36812, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem card_eq_of_matrix_submodule_lem {G : ℕ → ℕ} (h_step_8240 : matrixSubmoduleRingHomDef_2 G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_step_16659 : Fin m → N) (h_step_36868 : ∀ t, e t ∈ V)
    (h_step_42657 : ∀ t t', e t (h_step_16659 t') = if t = t' then 1 else 0) (h_step_26873 : ∀ v ∈ V, v = ∑ t, v (h_step_16659 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_step_639 : ∀ t i, s (e t i) ∈ R)
    (h_step_22458 : ∀ t i, φ ⟨s (e t i), h_step_639 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with h_step_3303
  choose c hc using alg_hom_sum_exists_of_matrix_lem σ s A hA V hV R φ e h_step_16659 h_step_36868 h_step_26873 heR h_step_639 h_step_22458
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v aux_sym_6589
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp aux_sym_6589
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h_step_3303]
  have aux_sym_5952 := h_step_8240 E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp aux_sym_5952
  have h_step_36815 : ∀ k l, f k (h_step_16659 l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (h_step_16659 l), heR k (h_step_16659 l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (h_step_16659 l) = _
      rw [h_step_42657 k l]
      split_ifs <;> rfl
    simp only [h_step_3303, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (h_step_16659 l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_36815, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end AuxNs3019.AuxNs3294.AuxNs4625
