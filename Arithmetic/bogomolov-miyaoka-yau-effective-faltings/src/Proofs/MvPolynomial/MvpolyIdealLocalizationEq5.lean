import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs6065.MvpolyIdealNs17

open aux_sym_5167.aux_sym_7962.AuxNs1513

private lemma aeval_eq_of_mvpoly_lem_114 {σ R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : B) (x : σ → B) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    aux_sym_8921]
  ring

private lemma aux_eq_lem_5541 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : AuxNs781 B) : aux_sym_42 Δ (map f G) = f (aux_sym_42 Δ G) := by
  simp only [aux_sym_42, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]

private lemma aeval_eval_eq_of_mvpoly_lem_13 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {P : MvPolynomial (Fin 3) B} {n : ℕ} (h : P.IsHomogeneous n) (c : C) (Y : Fin 3 → B) :
    aeval (c • fun k => f (Y k)) (map f P) = c ^ n * f (eval Y P) := by
  rw [aeval_eq_of_mvpoly_lem_114 (h.map f)]
  congr 1
  rw [aeval_def, eval₂_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem aux_eq_lem_790 (hsq : AuxNs3808) {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : mvpolyCoeffSumDef_32 δ Δ) {A K : Type} [CommRing A] [Field K] (ι : A →+* K) {G : AuxNs781 A}
    (hG : G.IsHomogeneous δ) {Y : Fin 3 → A} (hY : eval Y G = 0) {t : K}
    (ht : ∀ k, t * ι (eval Y (pderiv k G)) ∈ ι.range) (j : Fin 3) :
    (∃ (n : ℕ) (a : A), t ^ 2 * ι (aux_sym_42 Δ G) * ι (Y j) ^ n = ι a) ∧
      ∃ (n : ℕ) (a : A), t * ι (aux_sym_42 Δ G) * ι (Y j) ^ n = ι a := by
  by_cases h0 : ι (Y j) = 0
  · exact ⟨⟨1, 0, by simp [h0]⟩, ⟨1, 0, by simp [h0]⟩⟩
  have hu : IsUnit (ι (Y j)) := isUnit_iff_ne_zero.mpr h0
  let R := Localization.Away (Y j)
  let φ : R →+* K := IsLocalization.Away.lift (Y j) hu
  have hφ : ∀ a : A, φ (algebraMap A R a) = ι a := IsLocalization.Away.lift_eq (Y j) hu
  let u : R := IsLocalization.Away.invSelf (Y j)
  let x : Fin 3 → R := u • fun k => algebraMap A R (Y k)
  let aux_sym_5566 : AuxNs781 R := map (algebraMap A R) G
  let S : Subring K := φ.range
  have h_step_30372 : ∀ a : A, ι a ∈ S := fun a => ⟨algebraMap A R a, hφ a⟩
  have h_step_28861 : ∀ r : R, φ r ∈ S := fun r => ⟨r, rfl⟩
  have hx : x j = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, u]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Y j)
  have h_step_31858 : ∀ k, aux_sym_5438 aux_sym_5566 x k = u ^ (δ - 1) * algebraMap A R (eval Y (pderiv k G)) := by
    intro k
    simp only [aux_sym_5438, aux_sym_5566, x]
    rw [pderiv_map, aeval_eval_eq_of_mvpoly_lem_13 (algebraMap A R) hG.pderiv u Y]
  have aux_sym_6647 : eval x aux_sym_5566 = 0 := by
    have h := aeval_eval_eq_of_mvpoly_lem_13 (algebraMap A R) hG u Y
    change (aeval x) aux_sym_5566 = 0
    simp only [aux_sym_5566, x]
    rw [h, hY, map_zero, mul_zero]
  let I : Ideal R := Ideal.span (Set.range (aux_sym_5438 aux_sym_5566 x))
  have h_step_5449 := (hsq δ Δ hδ hΔ R aux_sym_5566 x j I (hG.map _) hx (fun k => Ideal.subset_span ⟨k, rfl⟩)).1 aux_sym_6647
  have aux_sym_1515 : φ (aux_sym_42 Δ aux_sym_5566) = ι (aux_sym_42 Δ G) := by
    simp only [aux_sym_5566]
    rw [aux_eq_lem_5541, hφ]
  let T : Ideal R :=
    { carrier := {z | t * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (h_step_28861 c) hz }
  let aux_sym_1183 : Ideal R :=
    { carrier := {z | t ^ 2 * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (h_step_28861 c) hz }
  have h_step_8570 : I ≤ T := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show t * φ (aux_sym_5438 aux_sym_5566 x k) ∈ S
    rw [h_step_31858, map_mul, map_pow, hφ, mul_left_comm]
    obtain ⟨a, ha⟩ := ht k
    refine S.mul_mem (S.pow_mem (h_step_28861 u) _) ?_
    rw [← ha]
    exact h_step_30372 a
  have h_step_34746 : I ^ 2 ≤ aux_sym_1183 := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    show t ^ 2 * φ (a * b) ∈ S
    have h1 : t * φ a ∈ S := h_step_8570 ha
    have h2 : t * φ b ∈ S := h_step_8570 hb
    rw [map_mul, show t ^ 2 * (φ a * φ b) = (t * φ a) * (t * φ b) by ring]
    exact S.mul_mem h1 h2
  have h_step_35617 : t * φ (aux_sym_42 Δ aux_sym_5566) ∈ S := h_step_8570 (Ideal.pow_le_self two_ne_zero h_step_5449)
  have h_step_8116 : t ^ 2 * φ (aux_sym_42 Δ aux_sym_5566) ∈ S := h_step_34746 h_step_5449
  rw [aux_sym_1515] at h_step_35617 h_step_8116
  have h_step_45022 : ∀ s ∈ S, ∃ (n : ℕ) (a : A), s * ι (Y j) ^ n = ι a := by
    rintro s ⟨r, rfl⟩
    obtain ⟨⟨a, ⟨y, hy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Y j)) r
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    refine ⟨n, a, ?_⟩
    have := congrArg φ (IsLocalization.mk'_spec R a (⟨Y j ^ n, hy⟩ : Submonoid.powers (Y j)))
    rw [map_mul, hφ, hφ, map_pow] at this
    exact this
  exact ⟨h_step_45022 _ h_step_8116, h_step_45022 _ h_step_35617⟩

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs6065.MvpolyIdealNs17
