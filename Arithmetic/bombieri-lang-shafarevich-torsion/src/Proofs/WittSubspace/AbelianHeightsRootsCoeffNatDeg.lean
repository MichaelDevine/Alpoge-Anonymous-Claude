module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

namespace Arithmetic2.AbelianHeights


section h_step_hyp_43694

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem coeff_prop_of_nat_deg_sum_lem_8 (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (core_arithmetic_exists_lem_828 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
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
private theorem witt_subspace_dvd_of_nat_deg_lem (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (core_arithmetic_exists_lem_828 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ detDef_34 c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (matrixDef_448 c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have core_arithmetic_eq_lem_15176 : Matrix.vecMul v M = 0 := by
    funext j
    have hj := coeff_prop_of_nat_deg_sum_lem_8 c (X ^ (j : ℕ) * h) hc hd core_arithmetic_exists_lem_828 ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        matrixDef_448, matrixCoeffDef_8, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have diff_det_eq_of_matrix_lem_6 : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) core_arithmetic_eq_lem_15176
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun diff_det_eq_of_matrix_lem_6 ⟨0, core_arithmetic_exists_lem_828⟩
    simpa [v] using this
  have : π (detDef_34 c d h) = 0 := by
    rw [detDef_34, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem witt_subspace_eq_lem_2398 (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (detDef_34 c d h) = detDef_34 (c.map φ) d (h.map φ) := by
  rw [detDef_34, RingHom.map_det, detDef_34]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixDef_448, matrixCoeffDef_8,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end h_step_hyp_43694

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial SharpForm

section h_step_hyp_4684

private theorem supp_eq_of_mvpoly_poly_lem_2 {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) = f n ^ (E.support.sup (mvpolyPolyDef_1424 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (mvpolyPolyDef_1424 T)
  conv_rhs => rw [E.as_sum]
  simp only [combinatorics_graph_prop_of_mvpoly_poly_lem_94, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : mvpolyPolyDef_1424 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have mvpoly_poly_tot_deg_le_lem_206 : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ mvpolyPolyDef_1424 T m := by
    simp only [Finsupp.prod, mvpolyPolyDef_1424, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  have hD : f n ^ D = f n ^ (D - mvpolyPolyDef_1424 T m) * f n ^ mvpolyPolyDef_1424 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ mvpolyPolyDef_1424 T m * u ^ mvpolyPolyDef_1424 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - mvpolyPolyDef_1424 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_subspace_exists_lem_60 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268)) (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (wittSubspaceDef_208 E) = U * wittDef_36 x E := by
  classical
  unfold wittSubspaceDef_208
  rw [supp_eq_of_mvpoly_poly_lem_2 _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [supp_eq_of_mvpoly_poly_lem_2 _ _ _ (Ring.inverse (x (den false))) (by
    simpa [absDef_458, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [supp_eq_of_mvpoly_poly_lem_2 _ _ _ (Ring.inverse (x wittSubspaceDef_268)) (by
    simpa [absDef_458, wittSubspaceDef_268] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [absDef_458, den]
  have e₂ : ¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true wittSubspaceDef_268 := by
    simp [absDef_458, wittSubspaceDef_268]
  have e₃ : ¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false wittSubspaceDef_268 := by
    simp [absDef_458, wittSubspaceDef_268]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [wittDef_36, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [wittDef_106, absDef_458, absDef_244, den, wittSubspaceDef_268]

end h_step_hyp_4684

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_subspace_prop_lem_532 (c : Bool) : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold polySumDef
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem witt_subspace_eq_of_witt_mvpoly_lem_22 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (wittDef_36 x)).eval ρ = aeval (fun v => ((q v).map (wittDef_36 x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem witt_subspace_eq_of_witt_mvpoly_lem_6 (c : Bool) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (mvpolyPolyDef_974 c) G).map (wittDef_36 x)).eval ρ = aeval (wittDef_32 c x ρ) G :=
  witt_subspace_eq_of_witt_mvpoly_lem_22 x ρ _ G

private theorem witt_subspace_prop_of_witt_lem_16 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268))
    (ρ : WittVector p S)
    (h_step_hyp_18768 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).Monic)
    (IsPolyCoeffNatDegLePred6 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).natDegree = d')
    (core_arithmetic_exists_lem_828 : 0 < d')
    (hρ : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).eval ρ = 0)
    (H : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d'))
    (hN : (aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef true) d' H))).coeff 0 ≠ 0) :
    ((H.map (wittDef_36 x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := witt_subspace_exists_lem_60 x h₁ h₂ h₃ (detDef_34 (polySumDef true) d' H)
  rw [hU, witt_subspace_eq_lem_2398 _ _ _ (witt_subspace_prop_lem_532 true)] at hN
  obtain ⟨k, hk⟩ := witt_subspace_dvd_of_nat_deg_lem _ (H.map (wittDef_36 x)) h_step_hyp_18768 IsPolyCoeffNatDegLePred6 core_arithmetic_exists_lem_828 ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem witt_subspace_prop_of_witt_lem_56 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268))
    (ρ : WittVector p S)
    (h_step_hyp_18768 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).Monic)
    (IsPolyCoeffNatDegLePred6 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).natDegree = d')
    (core_arithmetic_exists_lem_828 : 0 < d')
    (hρ : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).eval ρ = 0)
    (F : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (wittSubspaceDef_208 (polyDef_26 true F k)) = 0) :
    (F.map (wittDef_36 x)).eval ρ = 0 := by
  rw [coeff_prop_of_nat_deg_sum_lem_8 _ _ h_step_hyp_18768 IsPolyCoeffNatDegLePred6 core_arithmetic_exists_lem_828 ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := witt_subspace_exists_lem_60 x h₁ h₂ h₃ (polyDef_26 true F k)
  rw [hF k] at hE
  have h0 : wittDef_36 x ((F %ₘ polySumDef true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (witt_subspace_prop_lem_532 true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem sum_ne_zero_of_prime_lem_4 {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (h_step_hyp_28838 : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), h_step_hyp_28838 f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem witt_subspace_eq_lem_2822 : IsWittPrimeExistsPred2 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ h_step_hyp_20072 hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [polyDerivProdDef, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨h_step_hyp_6574, h_df⟩, h_step_hyp_18766⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, h_step_hyp_62530⟩, h_eq_hyp_2552⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_hyp_6574
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x wittSubspaceDef_268) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_hyp_18766
  have h_mem_hyp_1784 : ∀ i, aeval x (wittSubspaceDef_208 (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => h_step_hyp_20072 (Sum.inl (true, i))
  obtain ⟨-, -, h_le_hyp_12424⟩ := hR
  rw [h_le_hyp_12424 (MatrixLinearNs370.AlgClosureLoc6 p) x ρ h_mem_hyp_1784 (isUnit_iff_ne_zero.mpr h_step_hyp_6574) hsplit]
  have h_step_hyp_18768 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have IsPolyCoeffNatDegLePred6 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ σ, ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ h_step_hyp_6574) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have core_arithmetic_exists_lem_828 : 0 < d' := Fin.pos σ
  have nz := fun H hN => witt_subspace_prop_of_witt_lem_16 x hu₁ hu₂ hu₃ (ρ σ) h_step_hyp_18768 IsPolyCoeffNatDegLePred6 core_arithmetic_exists_lem_828 (witt_subspace_prop_of_mvpoly_poly_lem_138 σ) H hN
  have coeffDef_70 := fun F hF => witt_subspace_prop_of_witt_lem_56 x hu₁ hu₂ hu₃ (ρ σ) h_step_hyp_18768 IsPolyCoeffNatDegLePred6 core_arithmetic_exists_lem_828 (witt_subspace_prop_of_mvpoly_poly_lem_138 σ) F hF
  have h_eq_hyp_1136 := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at h_eq_hyp_1136
  have h_coeff_ne_zero_hyp_4 : (wittDef_32 true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ h_step_hyp_62530
  have hrel : ∀ G ∈ 𝒞.mvpolyPolyDef_816, aeval (wittDef_32 true x (ρ σ)) G = 0 := fun G hG => by
    have := coeffDef_70 _ fun k => h_step_hyp_20072 (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [witt_subspace_eq_of_witt_mvpoly_lem_6] at this
  have matrix_linear_exists_lem_288 : 𝒞.IsWittSubspacePropPred52 (wittDef_32 true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have h_mem_hyp_2074 : Ideal.span (𝒞.mvpolyPolyDef_816 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.mvpolyPolyDef_816 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (wittDef_32 true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [h_mem_hyp_2074]; exact hG))
    · have := nz _ h_eq_hyp_2552
      rwa [witt_subspace_eq_of_witt_mvpoly_lem_6] at this
  have hbz := coeffDef_70 _ fun k => h_step_hyp_20072 (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    witt_subspace_eq_of_witt_mvpoly_lem_6] at hbz
  have h_witt_eq_hyp_6 := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at h_witt_eq_hyp_6
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have h_step_hyp_28838 := (hP.2 (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_32 true x (ρ σ)) matrix_linear_exists_lem_288).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_eq_hyp_1136) (pow_ne_zero _ ?_)) (pow_ne_zero _ h_coeff_ne_zero_hyp_4)
  exact sum_ne_zero_of_prime_lem_4 p g _
    (fun f => (aeval (wittDef_32 true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ h_witt_eq_hyp_6 h_step_hyp_28838 f₀ hf₀

end Arithmetic2.AbelianHeights
