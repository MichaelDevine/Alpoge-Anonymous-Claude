module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

namespace aux_sym_5167.aux_sym_6953


section h_step_38595

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem coeff_eval_eq_of_poly_lem_5 (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (aux_sym_6653 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
    F.eval ρ = ∑ i : Fin d, (F %ₘ c).coeff i * ρ ^ (i : ℕ) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hlt : (F %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt F hc hc1
  have h1 : F.eval ρ = (F %ₘ c).eval ρ := by
    conv_lhs => rw [← modByMonic_add_div F c]
    simp [hρ]
  rw [h1, eval_eq_sum_range' hlt]
  exact (Fin.sum_univ_eq_sum_range (fun i => (F %ₘ c).coeff i * ρ ^ i) d).symm

open Polynomial in
private theorem eval_of_poly_lem_5 (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (aux_sym_6653 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ aux_sym_9797 c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (polyMatrixDef_5 c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have aux_sym_6589 : Matrix.vecMul v M = 0 := by
    funext j
    have hj := coeff_eval_eq_of_poly_lem_5 c (X ^ (j : ℕ) * h) hc hd aux_sym_6653 ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        polyMatrixDef_5, polyCoeffDef_13, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have aux_sym_6395 : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) aux_sym_6589
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun aux_sym_6395 ⟨0, aux_sym_6653⟩
    simpa [v] using this
  have : π (aux_sym_9797 c d h) = 0 := by
    rw [aux_sym_9797, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem eq_of_poly_ring_hom_lem_37 (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (aux_sym_9797 c d h) = aux_sym_9797 (c.map φ) d (h.map φ) := by
  rw [aux_sym_9797, RingHom.map_det, aux_sym_9797]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polyMatrixDef_5, polyCoeffDef_13,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end h_step_38595

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs1303

section h_step_4113

private theorem aeval_of_mvpoly_lem_18 {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (mvpoly_aux_3 T n E) = f n ^ (E.support.sup (sumDef_235 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (sumDef_235 T)
  conv_rhs => rw [E.as_sum]
  simp only [mvpoly_aux_3, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumDef_235 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have aux_sym_8200 : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ sumDef_235 T m := by
    simp only [Finsupp.prod, sumDef_235, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [aux_sym_8200]
  have hD : f n ^ D = f n ^ (D - sumDef_235 T m) * f n ^ sumDef_235 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ sumDef_235 T m * u ^ sumDef_235 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - sumDef_235 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_lem_19 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142)) (E : mvpolyDef_152 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (auxDef_2382 E) = U * wittRingHomEvalDef x E := by
  classical
  unfold auxDef_2382
  rw [aeval_of_mvpoly_lem_18 _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_of_mvpoly_lem_18 _ _ _ (Ring.inverse (x (den false))) (by
    simpa [aux_sym_8554, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_of_mvpoly_lem_18 _ _ _ (Ring.inverse (x auxDef_3142)) (by
    simpa [aux_sym_8554, auxDef_3142] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [aux_sym_8554, den]
  have e₂ : ¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true auxDef_3142 := by
    simp [aux_sym_8554, auxDef_3142]
  have e₃ : ¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false auxDef_3142 := by
    simp [aux_sym_8554, auxDef_3142]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [wittRingHomEvalDef, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [wittDef_32, aux_sym_8554, aux_sym_4458, den, auxDef_3142]

end h_step_4113

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem poly_lem_93 (c : Bool) : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold polySumDef_4
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem aeval_eval_eq_of_witt_lem_3 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (mvpolyDef_152 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (wittRingHomEvalDef x)).eval ρ = aeval (fun v => ((q v).map (wittRingHomEvalDef x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem aeval_eval_eq_of_witt_lem_2 (c : Bool) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (auxDef_9411 c) G).map (wittRingHomEvalDef x)).eval ρ = aeval (wittEvalDef c x ρ) G :=
  aeval_eval_eq_of_witt_lem_3 x ρ _ G

private theorem coeff_eval_ne_zero_of_witt_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142))
    (ρ : WittVector p S)
    (h_step_16576 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).Monic)
    (aux_sym_8921 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).natDegree = d')
    (aux_sym_6653 : 0 < d')
    (hρ : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).eval ρ = 0)
    (H : Polynomial (mvpolyDef_152 𝒞 d₀ d'))
    (hN : (aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 true) d' H))).coeff 0 ≠ 0) :
    ((H.map (wittRingHomEvalDef x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := aeval_lem_19 x h₁ h₂ h₃ (aux_sym_9797 (polySumDef_4 true) d' H)
  rw [hU, eq_of_poly_ring_hom_lem_37 _ _ _ (poly_lem_93 true)] at hN
  obtain ⟨k, hk⟩ := eval_of_poly_lem_5 _ (H.map (wittRingHomEvalDef x)) h_step_16576 aux_sym_8921 aux_sym_6653 ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem eval_eq_zero_of_witt_poly_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142))
    (ρ : WittVector p S)
    (h_step_16576 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).Monic)
    (aux_sym_8921 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).natDegree = d')
    (aux_sym_6653 : 0 < d')
    (hρ : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).eval ρ = 0)
    (F : Polynomial (mvpolyDef_152 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (auxDef_2382 (polyDef_49 true F k)) = 0) :
    (F.map (wittRingHomEvalDef x)).eval ρ = 0 := by
  rw [coeff_eval_eq_of_poly_lem_5 _ _ h_step_16576 aux_sym_8921 aux_sym_6653 ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := aeval_lem_19 x h₁ h₂ h₃ (polyDef_49 true F k)
  rw [hF k] at hE
  have h0 : wittRingHomEvalDef x ((F %ₘ polySumDef_4 true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (poly_lem_93 true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem sum_ne_zero_of_prime_lem_2 {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (h_step_25479 : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), h_step_25479 f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem aux_lem_26526 : wittPolyPrimeDef_3 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ h_step_17762 hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [polyAevalProdDef, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨h_step_5734, h_df⟩, h_step_16575⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, h_step_55367⟩, h_step_14679⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_5734
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x auxDef_3142) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_16575
  have h_step_22216 : ∀ i, aeval x (auxDef_2382 (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => h_step_17762 (Sum.inl (true, i))
  obtain ⟨-, -, h_step_44588⟩ := hR
  rw [h_step_44588 (aux_sym_1256.aux_sym_7932 p) x ρ h_step_22216 (isUnit_iff_ne_zero.mpr h_step_5734) hsplit]
  have h_step_16576 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have aux_sym_8921 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have aux_sym_5102 : ∀ σ, ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ h_step_5734) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have aux_sym_6653 : 0 < d' := Fin.pos σ
  have nz := fun H hN => coeff_eval_ne_zero_of_witt_lem x hu₁ hu₂ hu₃ (ρ σ) h_step_16576 aux_sym_8921 aux_sym_6653 (aux_sym_5102 σ) H hN
  have aux_sym_6534 := fun F hF => eval_eq_zero_of_witt_poly_lem x hu₁ hu₂ hu₃ (ρ σ) h_step_16576 aux_sym_8921 aux_sym_6653 (aux_sym_5102 σ) F hF
  have h_step_6495 := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at h_step_6495
  have h_step_4060 : (wittEvalDef true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ h_step_55367
  have hrel : ∀ G ∈ 𝒞.mvpolyFinsetDef_9, aeval (wittEvalDef true x (ρ σ)) G = 0 := fun G hG => by
    have := aux_sym_6534 _ fun k => h_step_17762 (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [aeval_eval_eq_of_witt_lem_2] at this
  have aux_sym_2202 : 𝒞.aux_decl_954 (wittEvalDef true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have h_step_26873 : Ideal.span (𝒞.mvpolyFinsetDef_9 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.mvpolyFinsetDef_9 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (wittEvalDef true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [h_step_26873]; exact hG))
    · have := nz _ h_step_14679
      rwa [aeval_eval_eq_of_witt_lem_2] at this
  have hbz := aux_sym_6534 _ fun k => h_step_17762 (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    aeval_eval_eq_of_witt_lem_2] at hbz
  have h_step_26772 := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at h_step_26772
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have h_step_25479 := (hP.2 (aux_sym_1256.aux_sym_7932 p) (wittEvalDef true x (ρ σ)) aux_sym_2202).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_6495) (pow_ne_zero _ ?_)) (pow_ne_zero _ h_step_4060)
  exact sum_ne_zero_of_prime_lem_2 p g _
    (fun f => (aeval (wittEvalDef true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ h_step_26772 h_step_25479 f₀ hf₀

end aux_sym_5167.aux_sym_6953
