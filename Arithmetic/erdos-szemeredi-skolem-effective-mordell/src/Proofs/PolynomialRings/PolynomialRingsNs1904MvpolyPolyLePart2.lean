module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat TensorProduct

private theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mvpoly_poly_supp_eq_lem_18 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : Bounded2 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvpoly_poly_eq_lem_2368 {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ Q : MvPolynomial σ ℤ, mvpolyPolyIdealDef_42 ℚ Q = (n : MvPolynomial σ ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, q.den_ne_zero, C q.num, ?_⟩
    rw [map_C, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← map_mul, Rat.den_mul_eq_num]
    rfl
  | add p q hp hq =>
    obtain ⟨m, hm, Q₁, h₁⟩ := hp
    obtain ⟨n, hn, Q₂, h₂⟩ := hq
    refine ⟨m * n, mul_ne_zero hm hn, (n : MvPolynomial σ ℤ) * Q₁ + (m : MvPolynomial σ ℤ) * Q₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, h₁, h₂]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, hn, Q, h⟩ := hp
    refine ⟨n, hn, Q * X i, ?_⟩
    rw [map_mul, h, map_X]
    ring

private theorem mvpoly_poly_eq_lem_708 {K ι : Type} [Field K] [CharZero K] (w : ι → K) :
    (primePrimeDef w).map (mvpolyPolyIdealDef_42 ℚ) = RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) := by
  have h_mem_hyp_2456 : ∀ Q : MvPolynomial ι ℤ, aeval w (mvpolyPolyIdealDef_42 ℚ Q) = aeval w Q := fun Q => by
    rw [show mvpolyPolyIdealDef_42 ℚ Q = map (algebraMap ℤ ℚ) Q by rw [algebraMap_int_eq], aeval_map_algebraMap]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, RingHom.mem_ker, h_mem_hyp_2456]
    exact hQ
  · intro P hP
    obtain ⟨n, hn, Q, hQ⟩ := mvpoly_poly_eq_lem_2368 P
    have h_step_hyp_27498 : Q ∈ primePrimeDef w := by
      rw [RingHom.mem_ker] at hP ⊢
      rw [← h_mem_hyp_2456, hQ, map_mul, hP, mul_zero]
    have hmem : mvpolyPolyIdealDef_42 ℚ Q ∈ (primePrimeDef w).map (mvpolyPolyIdealDef_42 ℚ) := Ideal.mem_map_of_mem _ h_step_hyp_27498
    rw [hQ] at hmem
    have hP' : P = C ((n : ℚ)⁻¹) * ((n : MvPolynomial ι ℚ) * P) := by
      rw [← mul_assoc, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one, one_mul]
    rw [hP']
    exact Ideal.mul_mem_left _ _ hmem

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1314 {K ι : Type} [Field K] [CharZero K] (w : ι → K) {g : ℕ}
    {f : Fin g → MvPolynomial ι ℤ} (hf : ∀ j, f j ∈ primePrimeDef w)
    (hgen : ∀ F ∈ primePrimeDef w, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f))
    (Λ : Type) [CommRing Λ] (hΛ : IsUnit ((g ! : ℕ) : Λ)) :
    (primePrimeDef w).map (mvpolyPolyIdealDef_42 Λ) = mvpolyPolyIdealDef_16 Λ f := by
  have h_mem_hyp_2074 : mvpolyPolyIdealDef_16 Λ f = (Ideal.span (Set.range f)).map (mvpolyPolyIdealDef_42 Λ) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h_mem_hyp_2074]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hgen F hF
    rw [Ideal.mem_comap]
    have h1 := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 Λ) ha
    rw [nsmul_eq_mul, map_mul, map_natCast] at h1
    have hu : IsUnit (((g ! ^ a : ℕ)) : MvPolynomial ι Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial ι Λ), Nat.cast_pow]
      exact (hΛ.pow a).map C
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1
  · exact Ideal.map_mono (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hf j))

theorem polynomial_rings_mem_of_mvpoly_poly_lem_64 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (core_arithmetic_eq_lem_21646 : CoreArithmeticNs58 G)
    (h_step_hyp_4060 : Regular2 G) (E : ArtinGaloisNs758) {ι : Type} [Fintype ι] (w : ι → E.K) {s : ℕ} (hw : E.ConvexMeasureNs1988 s w) {A : Type}
    [CommRing A] (π : MvPolynomial ι ℤ →+* A) (hπ : Function.Surjective π) (det_exists_lem_30 : RingHom.ker π = primePrimeDef w)
    (l : ι) (hl : w l ≠ 0) (k : Type) [Field k] (hk : ((G (2 * G s))! : k) ≠ 0) :
    (1 : k) ⊗ₜ[ℤ] π (X l) ∈ nonZeroDivisors (k ⊗[ℤ] A) := by
  classical
  obtain ⟨f, hf, hgen⟩ := core_arithmetic_eq_lem_21646 E s ι w hw
  have hι : card ι ≤ s := hw.2.1
  have hsG : s ≤ G s :=
    calc s ≤ s + 2 := by omega
      _ ≤ (s + 2) ^ (s + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G s := hG.2 s
  have val_fld_2938 : 1 ≤ G s := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 s)
  have hdvd : (G s)! ∣ (G (2 * G s))! := Nat.factorial_dvd_factorial (hG.1 (by omega))
  have h_step_hyp_28962 : IsUnit (((G (2 * G s))! : ℕ) : k) := isUnit_iff_ne_zero.2 hk
  have hunit : IsUnit (((G s)! : ℕ) : k) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hk ?_
    have := Nat.cast_dvd_cast (α := k) hdvd
    rw [h0] at this
    exact zero_dvd_iff.1 this
  have hQ : ∀ x, mvpolyPolyIdealDef_42 ℚ (X l) * x ∈ mvpolyPolyIdealDef_16 ℚ f → x ∈ mvpolyPolyIdealDef_16 ℚ f := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1314 w (fun j => (hf j).1) hgen ℚ
      (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))), mvpoly_poly_eq_lem_708]
    intro x hx
    have hprime : (RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K)).IsPrime := RingHom.ker_isPrime _
    refine (hprime.mem_or_mem hx).resolve_left ?_
    rw [RingHom.mem_ker, map_X]
    simpa using hl
  have h_card_eq_hyp_60 := h_step_hyp_4060 (2 * G s) ι (Fin (G s)) f (X l) (by simp only [Fintype.card_fin]; omega)
    (fun j => mvpoly_poly_le_lem_296 (by omega) (hf j).2) (mvpoly_poly_supp_eq_lem_18 (by omega) l) hQ k h_step_hyp_28962
  have h_step_hyp_24176 := polynomial_rings_eq_of_mvpoly_poly_lem_1314 w (fun j => (hf j).1) hgen k hunit
  let h_mvpoly_poly_hyp_126 : MvPolynomial ι ℤ →ₐ[ℤ] A := π.toIntAlgHom
  let Ψ : k ⊗[ℤ] MvPolynomial ι ℤ →ₐ[ℤ] k ⊗[ℤ] A := Algebra.TensorProduct.map (AlgHom.id ℤ k) h_mvpoly_poly_hyp_126
  let e := algebraTensorAlgEquiv (σ := ι) ℤ k
  let Φ : MvPolynomial ι k →+* k ⊗[ℤ] A := (Ψ : k ⊗[ℤ] MvPolynomial ι ℤ →+* k ⊗[ℤ] A).comp
    (e.symm : MvPolynomial ι k →+* k ⊗[ℤ] MvPolynomial ι ℤ)
  have h_mem_hyp_2456 : ∀ p : MvPolynomial ι ℤ, mvpolyPolyIdealDef_42 k p = map (algebraMap ℤ k) p := fun p => by
    rw [algebraMap_int_eq]
  have hΦ : ∀ p, Φ (mvpolyPolyIdealDef_42 k p) = 1 ⊗ₜ[ℤ] π p := fun p => by
    simp [Φ, Ψ, e, h_mem_hyp_2456, h_mvpoly_poly_hyp_126]
    rfl
  have hΨ : Function.Surjective Ψ := LinearMap.lTensor_surjective k (g := h_mvpoly_poly_hyp_126.toLinearMap) hπ
  have hsurj : Function.Surjective Φ := hΨ.comp e.symm.surjective
  have h_step_hyp_27240 : RingHom.ker Φ = mvpolyPolyIdealDef_16 k f := by
    rw [← h_step_hyp_24176, ← det_exists_lem_30]
    apply le_antisymm
    · intro y hy
      have h1 : e.symm y ∈ RingHom.ker Ψ := hy
      rw [Algebra.TensorProduct.lTensor_ker (A := k) (g := h_mvpoly_poly_hyp_126) hπ] at h1
      have h2 := Ideal.mem_map_of_mem (e : k ⊗[ℤ] MvPolynomial ι ℤ →+* MvPolynomial ι k) h1
      rw [AlgHom.coe_ideal_map, Ideal.map_map] at h2
      have h3 : (e : k ⊗[ℤ] MvPolynomial ι ℤ →+* MvPolynomial ι k).comp
          (Algebra.TensorProduct.includeRight : MvPolynomial ι ℤ →ₐ[ℤ] k ⊗[ℤ] MvPolynomial ι ℤ) = mvpolyPolyIdealDef_42 k := by
        ext p <;> simp [e, h_mem_hyp_2456]
      have h_step_hyp_48446 : RingHom.ker h_mvpoly_poly_hyp_126 = RingHom.ker π := Ideal.ext fun _ => Iff.rfl
      rw [h3, h_step_hyp_48446] at h2
      simpa using h2
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, hΦ, RingHom.mem_ker.1 hp, TensorProduct.tmul_zero]
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨y, rfl⟩ := hsurj z
  have hy : y * mvpolyPolyIdealDef_42 k (X l) ∈ RingHom.ker Φ := by
    rw [RingHom.mem_ker, map_mul, hΦ]
    exact hz
  rw [h_step_hyp_27240, mul_comm] at hy
  have := h_card_eq_hyp_60 y hy
  rw [← h_step_hyp_27240, RingHom.mem_ker] at this
  exact this

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
