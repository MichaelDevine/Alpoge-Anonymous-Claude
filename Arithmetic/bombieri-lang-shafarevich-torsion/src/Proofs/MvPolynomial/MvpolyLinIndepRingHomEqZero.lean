module
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.AuxNs256 aux_sym_5167.aux_sym_6953

variable {R K Λ ι : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]

omit [Algebra R K] in
theorem finset_eq_zero_of_ring_hom_sum_lem (σ : K →+* K) (e : ℕ) (x : ℕ → K)
    (hx : ∀ d, σ (x d) = 2 ^ (d + e) * x d) (D : ℕ) (hs : ∑ d ∈ Finset.range D, x d = 0) :
    ∀ d ∈ Finset.range D, x d = 0 := by
  classical
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨d₀, hd₀, hx₀⟩ := aux_sym_8036
  set S := (Finset.range D).filter fun d => x d ≠ 0 with hS
  have hsum : ∑ d ∈ S, x d = 0 := by rw [hS, Finset.sum_filter_ne_zero]; exact hs
  have hinj : Function.Injective fun d : S => (2 : ℚ) ^ ((d : ℕ) + e) := by
    intro a b hab
    have : ((2 ^ ((a : ℕ) + e) : ℕ) : ℚ) = ((2 ^ ((b : ℕ) + e) : ℕ) : ℚ) := by
      push_cast
      exact hab
    exact Subtype.ext (Nat.add_right_cancel (Nat.pow_right_injective le_rfl (Nat.cast_injective this)))
  have hli : LinearIndependent ℚ fun d : S => x d :=
    Module.End.eigenvectors_linearIndependent' σ.toRatAlgHom.toLinearMap _ hinj _ fun d =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by
        rw [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply, hx, Rat.smul_def]
        push_cast
        rfl), (Finset.mem_filter.1 d.2).2⟩
  have h1 := Fintype.linearIndependent_iff.1 hli (fun _ => 1) (by
    simp only [one_smul]
    rw [Finset.sum_coe_sort S x]
    exact hsum) ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hx₀⟩⟩
  exact one_ne_zero h1

omit [CharZero K] [Algebra R K] in
theorem aeval_of_mvpoly_lem_11 (σ : K →+* K) (x : Λ → K) (F : MvPolynomial Λ ℤ) :
    σ (aeval x F) = aeval (fun l => σ (x l)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

omit [CharZero K] [Algebra R K] in
theorem aeval_eq_of_mvpoly_ring_hom_lem_7 (σ : K →+* K) {x : Λ → K} {wt : Λ → ℕ}
    (hσ : ∀ l, σ (x l) = 2 ^ wt l * x l) {F : MvPolynomial Λ ℤ} {d : ℕ}
    (hF : F.IsWeightedHomogeneous wt d) : σ (aeval x F) = 2 ^ d * aeval x F := by
  rw [aeval_of_mvpoly_lem_11]
  simp_rw [hσ]
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hwa : Finsupp.weight wt a = d := hF (mem_support_iff.1 ha)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  have h2 : ∏ l ∈ a.support, ((2 : K) ^ wt l) ^ a l = 2 ^ d := by
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, ← hwa, Finsupp.weight_apply, Finsupp.sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [smul_eq_mul, mul_comm]
  rw [h2]
  ring

theorem mvpoly_finsupp_le_lem {wt : Λ → ℕ} {s : ℕ} (hwt : ∀ l, wt l ≤ s) {P : MvPolynomial Λ ℤ}
    {a : Λ →₀ ℕ} (ha : a ∈ P.support) : Finsupp.weight wt a ≤ s * P.totalDegree := by
  have h1 := le_totalDegree ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • wt l ≤ ∑ l ∈ a.support, s * a l :=
        Finset.sum_le_sum fun l _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hwt l)
    _ = s * a.sum (fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ h1

theorem finset_sum_eq_of_mvpoly_lem_4 {wt : Λ → ℕ} (P : MvPolynomial Λ ℤ) {D : ℕ}
    (hD : ∀ a ∈ P.support, Finsupp.weight wt a < D) :
    ∑ d ∈ Finset.range D, weightedHomogeneousComponent wt d P = P := by
  classical
  ext a
  rw [coeff_sum]
  simp_rw [coeff_weightedHomogeneousComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hc
    exact h (Finset.mem_range.2 (hD a (mem_support_iff.2 (Ne.symm hc))))

theorem finsupp_lt_of_mvpoly_lem {α : Type} [Fintype α] (wt : Λ → ℕ) (P : α → MvPolynomial Λ ℤ) :
    ∃ D, ∀ i, ∀ a ∈ (P i).support, Finsupp.weight wt a < D :=
  ⟨Finset.univ.sup (fun i => (P i).support.sup (Finsupp.weight wt)) + 1, fun i _ ha =>
    Nat.lt_succ_of_le ((Finset.le_sup (f := Finsupp.weight wt) ha).trans
      (Finset.le_sup (f := fun i => (P i).support.sup (Finsupp.weight wt)) (Finset.mem_univ i)))⟩

omit [Algebra R K] in
theorem sum_eq_zero_of_ring_hom_lem_2 {α : Type} [Fintype α] (σ : K →+* K) {x : Λ → K} {wt : Λ → ℕ}
    (hσ : ∀ l, σ (x l) = 2 ^ wt l * x l) (b : α → MvPolynomial Λ ℤ) (v : α → K) {e : ℕ}
    (aux_sym_6589 : ∀ γ, σ (v γ) = 2 ^ e * v γ) (hb : ∑ γ, aeval x (b γ) * v γ = 0) (d : ℕ) :
    ∑ γ, aeval x (weightedHomogeneousComponent wt d (b γ)) * v γ = 0 := by
  obtain ⟨D, hD⟩ := finsupp_lt_of_mvpoly_lem wt b
  by_cases hd : d < D
  · refine finset_eq_zero_of_ring_hom_sum_lem σ e
      (fun d => ∑ γ, aeval x (weightedHomogeneousComponent wt d (b γ)) * v γ) (fun d => ?_) D ?_ d
      (Finset.mem_range.2 hd)
    · simp_rw [map_sum, map_mul, aeval_eq_of_mvpoly_ring_hom_lem_7 σ hσ
        (weightedHomogeneousComponent_isWeightedHomogeneous _ _), aux_sym_6589, Finset.mul_sum, pow_add]
      exact Finset.sum_congr rfl fun γ _ => by ring
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, finset_sum_eq_of_mvpoly_lem_4 _ (hD _)]
      exact hb
  · refine Finset.sum_eq_zero fun γ _ => ?_
    rw [weightedHomogeneousComponent_eq_zero' d (b γ) fun a ha => by have := hD γ a ha; omega]
    simp

theorem alg_hom_aeval_of_mvpoly_lem_10 [Fintype ι] {w : Λ → R} (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (σ : K →+* K) {wt : Λ → ℕ} (h_step_38827 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    {y : ι → K} (h_step_10138 : ∀ a, σ (y a) = y a) {m : ℕ} {c : (Fin m → ι) → MvPolynomial Λ ℤ}
    (hc : AuxNs3129 R y m fun γ => aeval (fun l => algebraMap R K (w l)) (c γ)) (d : ℕ) :
    AuxNs3129 R y m fun γ => aeval (fun l => algebraMap R K (w l)) (weightedHomogeneousComponent wt d (c γ)) := by
  set x : Λ → K := fun l => algebraMap R K (w l)
  have hx : ∀ F : MvPolynomial Λ ℤ, algebraMap R K (aeval w F) = aeval x F := fun F =>
    (aeval_algebraMap_apply K w F).symm
  have hmono : ∀ γ : Fin m → ι, σ (aux_sym_4545 y γ) = 2 ^ 0 * aux_sym_4545 y γ := fun γ => by
    simp [aux_sym_4545, map_prod, h_step_10138]
  intro b hb
  choose B hB using fun γ => hw (b γ)
  have hb' : ∑ γ, aeval x (B γ) * aux_sym_4545 y γ = 0 := by simpa [← hB, hx] using hb
  obtain ⟨A, hA⟩ := finsupp_lt_of_mvpoly_lem wt B
  have hrel : ∀ a, ∑ γ, aeval x (weightedHomogeneousComponent wt a (B γ)) * aux_sym_4545 y γ = 0 :=
    sum_eq_zero_of_ring_hom_lem_2 σ h_step_38827 B _ hmono hb'
  have h_step_12634 : ∀ a, ∑ γ, aeval x (c γ) * aeval x (weightedHomogeneousComponent wt a (B γ)) = 0 := by
    intro a
    have := hc (fun γ => aeval w (weightedHomogeneousComponent wt a (B γ))) (by simpa [hx] using hrel a)
    simpa [hx, mul_comm] using this
  have hcomp : ∀ a, ∑ γ, aeval x (weightedHomogeneousComponent wt d (c γ)) *
      aeval x (weightedHomogeneousComponent wt a (B γ)) = 0 := fun a =>
    sum_eq_zero_of_ring_hom_lem_2 σ h_step_38827 c _ (fun γ => aeval_eq_of_mvpoly_ring_hom_lem_7 σ h_step_38827
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _)) (h_step_12634 a) d
  calc ∑ γ, algebraMap R K (b γ) * aeval x (weightedHomogeneousComponent wt d (c γ))
      = ∑ a ∈ Finset.range A, ∑ γ, aeval x (weightedHomogeneousComponent wt d (c γ)) *
          aeval x (weightedHomogeneousComponent wt a (B γ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.mul_sum, ← map_sum, finset_sum_eq_of_mvpoly_lem_4 _ (hA γ), ← hB γ, hx,
          mul_comm]
    _ = 0 := Finset.sum_eq_zero fun a _ => hcomp a

omit [CharZero K] in
theorem AuxNs3129.aux_lem_188 [Fintype ι] {y : ι → K} {m : ℕ} {v : (Fin m → ι) → K} (aux_sym_6589 : AuxNs3129 R y m v) (c : K) :
    AuxNs3129 R y m fun γ => c * v γ := by
  intro b hb
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum, aux_sym_6589 b hb, mul_zero]

end aux_sym_5167.aux_sym_6953.AuxNs5683
