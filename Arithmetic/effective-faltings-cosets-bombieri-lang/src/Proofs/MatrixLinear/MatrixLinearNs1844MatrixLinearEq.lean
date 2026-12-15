module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844

open Matrix

private theorem matrix_linear_eq_of_matrix_lem_144 {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem matrix_linear_prop_of_submodule_matrix_lem_8 {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_step_hyp_18852 : Fin m → N) (h_mem_hyp_2844 : ∀ t, e t ∈ V)
    (h_mem_hyp_2074 : ∀ v ∈ V, v = ∑ t, v (h_step_hyp_18852 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_step_hyp_772 : ∀ t i, s (e t i) ∈ R)
    (h_surj_hyp_32 : ∀ t i, φ ⟨s (e t i), h_step_hyp_772 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have h_step_hyp_12548 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, artin_galois_eq_lem_9628⟩ := hV (e t) (h_mem_hyp_2844 t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [artin_galois_eq_lem_9628, Matrix.mulVec_mulVec, h_step_hyp_12548, Matrix.one_mulVec]
  set galois_mem_lem : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), h_step_hyp_772 t q⟩
  have complex_analytic_ne_zero_lem_68 : ∀ p, (galois_mem_lem p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (matrix_linear_eq_of_matrix_lem_144 (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), h_step_hyp_772 t q⟩) p
  set xR : N → R := ∑ t', galois_mem_lem (h_step_hyp_18852 t') • fun i => (⟨e t' i, heR t' i⟩ : R) with h_step_hyp_41730
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [h_mem_hyp_2074 u huV]
    funext p
    simp only [h_step_hyp_41730, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← complex_analytic_ne_zero_lem_68]; rfl
  have h_step_hyp_17734 : ∀ i, (⟨s (e t i), h_step_hyp_772 t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (matrix_linear_eq_of_matrix_lem_144 (R.val : R →+* Ω) A xR) i
    rw [hx, ← artin_galois_eq_lem_9628] at h
    exact h.symm
  refine ⟨fun t' => φ (galois_mem_lem (h_step_hyp_18852 t')), ?_⟩
  funext i
  rw [← h_surj_hyp_32, h_step_hyp_17734 i]
  have h := congrFun (matrix_linear_eq_of_matrix_lem_144 (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [h_step_hyp_41730, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem matrix_linear_prop_of_submodule_matrix_lem_24 {G : ℕ → ℕ} (h_step_hyp_9386 : SubmoduleMatrixCardStruct2 G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (h_step_hyp_18852 : Fin m → N) (h_mem_hyp_2844 : ∀ t, e t ∈ V)
    (h_step_hyp_48218 : ∀ t t', e t (h_step_hyp_18852 t') = if t = t' then 1 else 0) (h_mem_hyp_2074 : ∀ v ∈ V, v = ∑ t, v (h_step_hyp_18852 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (h_step_hyp_772 : ∀ t i, s (e t i) ∈ R)
    (h_surj_hyp_32 : ∀ t i, φ ⟨s (e t i), h_step_hyp_772 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with h_step_hyp_3754
  choose c hc using matrix_linear_prop_of_submodule_matrix_lem_8 σ s A hA V hV R φ e h_step_hyp_18852 h_mem_hyp_2844 h_mem_hyp_2074 heR h_step_hyp_772 h_surj_hyp_32
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp core_arithmetic_eq_lem_15176
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h_step_hyp_3754]
  have matrix_eq_zero_lem_168 := h_step_hyp_9386 E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp matrix_eq_zero_lem_168
  have h_step_hyp_41732 : ∀ k l, f k (h_step_hyp_18852 l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (h_step_hyp_18852 l), heR k (h_step_hyp_18852 l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (h_step_hyp_18852 l) = _
      rw [h_step_hyp_48218 k l]
      split_ifs <;> rfl
    simp only [h_step_hyp_3754, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (h_step_hyp_18852 l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_hyp_41732, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end Corollaries.LogCotangent.MatrixLinearNs1844
