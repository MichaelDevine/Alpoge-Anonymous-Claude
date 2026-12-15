module
public import Proofs.MatrixLinear.SharpFormMatrixLinearPred110
public import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.V.EffectiveForm
open Fintype (card)

private theorem polynomial_rings_prop_lem_684 {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L k)
    (hL : L ≤ L₁) (hc : L₁ + sumDef_256 a k₁ ≤ L + sumDef_256 a k) : 𝒢.SchemesCurvesNs180 a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl (polynomial_rings_le_lem_1326 hc) hs)⟩

private theorem polynomial_rings_le_lem_1210 (r a : ℕ) : a ≤ polynomialRingsDef_442 r a := by
  unfold polynomialRingsDef_442
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem abs_le_lem_356 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section h_step_hyp_51118
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem prime_le_lem_32 (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 

private theorem polynomial_rings_eq_of_prime_lem_60 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact prime_le_lem_32 w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact prime_le_lem_32 w hw y
      _ = w m := one_mul _
  exact le_antisymm (prime_le_lem_32 w hw m) (h4.trans h5)

private theorem polynomial_rings_eq_of_prime_lem_56 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := polynomial_rings_eq_of_prime_lem_60 w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem polynomial_rings_eq_of_prime_lem_44 [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := polynomial_rings_eq_of_prime_lem_56 w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := polynomial_rings_eq_of_prime_lem_56 w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have polynomial_rings_eq_lem_1442 : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ polynomial_rings_eq_lem_1442]
  simp

end h_step_hyp_51118

private theorem polynomial_rings_mem_lem_328 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (artin_galois_eq_zero_lem_6 z)
  refine ⟨hi, ?_⟩
  have := artin_galois_mem_lem_24 z hx hi
  rw [mul_inv_cancel₀ hx0, tensor_liouville_eq_zero_lem_2] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem polynomial_rings_mem_lem_162 {K F : Type} [Field K] [Field F] [CharZero F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have h_step_hyp_42908 : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [artin_galois_eq_lem_28]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := polynomial_rings_mem_lem_328 z hz hd h_step_hyp_42908
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [artin_galois_mem_lem_24 z hn hi, hiv, artin_galois_eq_lem_28, artin_galois_eq_lem_28]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem polynomial_rings_mem_of_matrix_det_lem {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    (hz : Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs82 z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (diff_det_eq_of_matrix_lem_6 : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set IsMatrixLinearSubsetPred4 : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with h_mem_hyp_444
  have hsub : IsMatrixLinearSubsetPred4.map z.A.subtype = M := by ext i j; rfl
  have h_step_hyp_25648 : IsMatrixLinearSubsetPred4.map z.φ = M.map z.val := by
    ext i j; exact (matrix_linear_eq_lem_10 z ⟨M i j, hM i j⟩).symm
  have h_det_hyp_18 : z.φ IsMatrixLinearSubsetPred4.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (IsMatrixLinearSubsetPred4.map z.φ).det ≠ 0 by rw [h_step_hyp_25648]; exact diff_det_eq_of_matrix_lem_6)
  have h_det_mem_hyp : (IsMatrixLinearSubsetPred4.det : K) ∈ z.A := IsMatrixLinearSubsetPred4.det.2
  have h_step_hyp_42908 : z.val (IsMatrixLinearSubsetPred4.det : K) ≠ 0 := by rw [matrix_linear_eq_lem_10]; exact h_det_hyp_18
  obtain ⟨hi, -⟩ := polynomial_rings_mem_lem_328 z hz h_det_mem_hyp h_step_hyp_42908
  have core_arithmetic_exists_lem_828 : (IsMatrixLinearSubsetPred4.det : K) ≠ 0 := by intro h; apply h_step_hyp_42908; rw [h]; exact artin_galois_eq_zero_lem_6 z
  have hunit : IsUnit IsMatrixLinearSubsetPred4.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(IsMatrixLinearSubsetPred4.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ core_arithmetic_exists_lem_828]
  have hmul : IsMatrixLinearSubsetPred4 * IsMatrixLinearSubsetPred4⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (IsMatrixLinearSubsetPred4⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (IsMatrixLinearSubsetPred4⁻¹).map z.φ = 1 := by
    rw [← h_step_hyp_25648, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (IsMatrixLinearSubsetPred4⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (IsMatrixLinearSubsetPred4⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (IsMatrixLinearSubsetPred4⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [matrix_linear_eq_lem_10]

theorem polynomial_rings_eq_lem_6262 : IsMatrixLinearEqPred1574 := by
  intro val_fld_4704 core_arithmetic_eq_lem_21894 h_step_hyp_4060 _ h_step_hyp_15350 h_step_hyp_48220 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_closed_hyp_32 f _ hfU _ h_exists_hyp_278
  obtain ⟨hb2, -, h_le_hyp_4028, h_mem_hyp_1244, hbasis, hγ, hy, h_step_hyp_18602, -, h_step_hyp_5298, -, -⟩ := h_closed_hyp_32
  unfold Germ.IsMatrixLinearPropPred100
  intro w C matrix_linear_iff_lem_906 logFinPlaceDef q hq hqa hw hwq ρ hρ hfe
  have h_le_hyp_13482 : 𝒢.s ≤ a' := h_le_hyp_4028.1
  have h_le_hyp_6866 : a' ≤ L := h_le_hyp_4028.2.1
  have hX : 2 ≤ X := h_le_hyp_4028.2.2.1
  set artin_galois_le_lem_2234 := polynomialRingsDef_442 r a with finrank_le_lem_260
  have h_le_hyp_12188 : artin_galois_le_lem_2234 ≤ artin_galois_le_lem_2234 ^ 2 := Nat.le_self_pow (by norm_num) artin_galois_le_lem_2234
  have h_le_hyp_15296 : a ≤ a' := (polynomial_rings_le_lem_1210 r a).trans (h_le_hyp_12188.trans hb2)
  have hbq : artin_galois_le_lem_2234 < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have h_step_hyp_43026 : ∀ i j, 𝒢.MatrixLinearNs2330 X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have h_step_hyp_4510 : ∀ i j, 𝒢.MatrixLinearNs2330 X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have h_le_hyp_14082 : sumDef_256 a' 1 ≤ sumDef_256 a' 2 := abelian_heights_le_lem_308 a' (by norm_num)
  have h_le_hyp_7558 : 2 * sumDef_256 a' 2 ≤ sumDef_256 a' 3 := mvpoly_poly_le_lem_146 a' 2
  have h_le_hyp_14554 : sumDef_256 a' 3 ≤ sumDef_256 a' 6 := abelian_heights_le_lem_308 a' (by norm_num)
  have c0 : sumDef_256 a' 0 = 1 := by simp [sumDef_256]
  have h_lt_hyp_1436 : 0 < sumDef_256 a' 1 := abelian_heights_le_lem_298 a' 1
  have h_step_hyp_50556 : 𝒢.SchemesCurvesNs180 a' X L 2 := polynomial_rings_prop_lem_684 𝒢 h_le_hyp_4028 le_rfl (by omega)
  have h_step_hyp_45540 : 𝒢.SchemesCurvesNs180 a' X (L + sumDef_256 a' 1) 2 := polynomial_rings_prop_lem_684 𝒢 h_le_hyp_4028 (by omega) (by omega)
  have h_step_hyp_16266 : 𝒢.SchemesCurvesNs180 a' X (L + sumDef_256 a' 1) 0 := polynomial_rings_prop_lem_684 𝒢 h_le_hyp_4028 (by omega) (by rw [c0]; omega)
  have h_step_hyp_1824 : 𝒢.SchemesCurvesNs180 a' X L 3 := polynomial_rings_prop_lem_684 𝒢 h_le_hyp_4028 le_rfl (by omega)
  have h_mem_hyp_3902 : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (h_mem_hyp_1244.2 l).1.1
  have h_step_hyp_2670 : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (h_mem_hyp_1244.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have h_step_hyp_20198 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_hyp_4060 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) h_step_hyp_50556 (h_mem_hyp_1244.2 l).1 (h_step_hyp_43026 i)).1
  have h_step_hyp_11648 : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_hyp_4060 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) h_step_hyp_50556 (h_mem_hyp_1244.2 l).1 (h_step_hyp_4510 i)).1
  have h_step_hyp_56838 : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((h_step_hyp_4060 F 𝒢 a' X (L + sumDef_256 a' 1)).2.2.2.2.2.1 (f l) (u i) h_step_hyp_45540 (hfU.2 l).1
      (fun j => 𝒢.polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) (h_step_hyp_4510 i j))).1
  have h_step_hyp_55240 : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (polynomial_rings_mem_lem_162 𝒢.z hz c).1
  have h_step_hyp_56842 : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (polynomial_rings_mem_lem_162 𝒢.z hz c).2
  have h_step_hyp_53064 : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    polynomial_rings_mem_lem_328 𝒢.z hz (h_mem_hyp_3902 l) (h_step_hyp_2670 l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    polynomial_rings_mem_lem_328 𝒢.z hz (hfA l) (hfv l)
  have h_mem_hyp_18 : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have polynomial_rings_eq_lem_1442 : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h_le_hyp_10960 : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, h_step_hyp_43818, hO⟩ := h_step_hyp_48220 𝒢.K F 𝒢.z artin_galois_le_lem_2234 q (q * ρ) w hz hq hbq hw hwq h_le_hyp_10960
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have h_step_hyp_9120 : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, h_eq_hyp_3386⟩ := val_fld_4704 𝒢.K d
  choose v' hv' using fun i => val_fld_4704 𝒢.K (v i)
  have h_step_hyp_59806 : ∀ k, 𝒢.MatrixLinearNs2330 X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (h_mem_hyp_1244.2 (I k)).1
  have h_exists_hyp_348 : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact h_step_hyp_18602 k
  choose abelianHeightsDef_244 h_exp_le_hyp_126 using h_exists_hyp_348
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := abs_le_lem_356 a'
    omega
  have h_step_hyp_47216 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded2 artin_galois_le_lem_2234 P →
      Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X (size L) P := by
    intro P hP
    have h_le_hyp_5874 : artin_galois_le_lem_2234 ≤ size L := (h_le_hyp_12188.trans hb2).trans (h_le_hyp_6866.trans (abelian_heights_le_lem_18 L))
    refine ⟨hP.1.trans h_le_hyp_5874, ?_⟩
    calc Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 P ≤ 2 ^ artin_galois_le_lem_2234 := hP.2
      _ ≤ X ^ artin_galois_le_lem_2234 := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) h_le_hyp_5874
  have h_step_hyp_35220 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded2 artin_galois_le_lem_2234 P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (h_step_hyp_4060 F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P h_le_hyp_13482 h_le_hyp_6866 hX hcard
      h_step_hyp_59806 (h_step_hyp_47216 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have abs_sum_le_lem_246 := ((h_step_hyp_4060 F 𝒢 a' X (L + sumDef_256 a' 1)).2.2.2.2.1 _ h_step_hyp_16266 hreg).1 h0
    have zmodDef_48 : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval abelianHeightsDef_244 P : ℚ) : F) := by
      rw [(mvpoly_poly_mem_lem_304 𝒢.z _ (fun k => (h_step_hyp_59806 k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ abelianHeightsDef_244 := by
        ext k; simp [h_exp_le_hyp_126 k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply abelianHeightsDef_244 (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval abelianHeightsDef_244 P ≠ 0 := by
      intro h; apply abs_sum_le_lem_246; rw [zmodDef_48, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := polynomial_rings_eq_of_prime_lem_44 w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [zmodDef_48]; exact he)).1
  have h_le_hyp_3166 : 0 ≤ w q := by positivity
  have h_step_hyp_60142 : ∀ l, 𝒲.MatrixLinearExpansionNs ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have h_step_hyp_17856 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [h_step_hyp_9120]
      have := sum_mem_lem_4 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (h_step_hyp_55240 _) (h_step_hyp_56838 b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_55240 _) (h_step_hyp_56838 b l), h_step_hyp_56842]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem h_step_hyp_17856.1 (hfi l).1
    have matrix_linear_eq_zero_lem_508 : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (h_step_hyp_55240 _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem h_mem_hyp_18 matrix_linear_eq_zero_lem_508
    have h_step_hyp_15664 : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (matrix_linear_iff_lem_906 l - ρ * e) := by
      rw [artin_galois_mem_lem_24 𝒢.z h_mem_hyp_18 matrix_linear_eq_zero_lem_508, sum_mem_lem, artin_galois_mem_lem_14 𝒢.z hm1 (h_step_hyp_55240 _), artin_galois_mem_lem_24 𝒢.z h_step_hyp_17856.1 (hfi l).1,
        h_step_hyp_17856.2, (hfi l).2, h_step_hyp_56842]
      simp only [matrix_linear_iff_lem_906, Matrix.vecMul, dotProduct, Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, h_step_hyp_15664, map_mul]
      calc w q * w (matrix_linear_iff_lem_906 l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have core_arithmetic_eq_zero_lem_46 : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, artin_galois_eq_zero_lem_6]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, h_eq_hyp_3386]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := h_exists_hyp_278 v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) h_step_hyp_35220 h_step_hyp_60142
  have h_step_hyp_32636 : 𝒢.WittSubspaceNs64 X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => h_step_hyp_43026 i j⟩
  have h_le_hyp_518 : r ≤ a' := by omega
  have hUt : 𝒢.WittSubspaceNs36 a' X L (ξ ∘ I) := ⟨by simpa using h_le_hyp_518, fun k => h_mem_hyp_1244.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := h_step_hyp_15350 F 𝒢 a' X L (Fin r) (ξ ∘ I) v h_step_hyp_1824 hUt h_step_hyp_32636 h_step_hyp_5298
  have h_eq_hyp_626 := hP₀.2.2.1
  have h_lin_indep_hyp_62 : LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* abelianHeightsDef_496 (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.polynomial_rings_eq_lem_4394 v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, abelianHeightsDef_496, Matrix.of_apply, Germ.polynomial_rings_eq_lem_4394,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h_eq_hyp_626 h0) i
  obtain ⟨J, h_step_hyp_39814, h_step_hyp_58470⟩ := core_arithmetic_eq_lem_21894 F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.polynomial_rings_eq_lem_4394 v ξ) h_step_hyp_2670 h_lin_indep_hyp_62
  set ArtinGaloisNs1126 : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with h_step_hyp_59764
  have h_mem_hyp_880 : ∀ i l, ArtinGaloisNs1126 i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (h_step_hyp_20198 i l) (h_step_hyp_53064 l).1
  have h_step_hyp_11610 : ∀ i l, 𝒢.z.val (ArtinGaloisNs1126 i l) = 𝒢.polynomial_rings_eq_lem_4394 v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [h_step_hyp_59764, Matrix.of_apply]
    rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_20198 i l) (h_step_hyp_53064 l).1, (h_step_hyp_53064 l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := ArtinGaloisNs1126.submatrix id J with hM
  have h_mem_hyp_444 : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => h_mem_hyp_880 i (J k)
  have h_step_hyp_15050 : M.map 𝒢.z.val = abelianHeightsDef_496 (fun l => 𝒢.z.val (ξ l)) (𝒢.polynomial_rings_eq_lem_4394 v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, abelianHeightsDef_496, Matrix.of_apply]
    exact h_step_hyp_11610 i (J k)
  have h_det_ne_zero_hyp_28 : (M.map 𝒢.z.val).det ≠ 0 := h_step_hyp_15050 ▸ h_step_hyp_39814
  obtain ⟨h_step_hyp_58022, h_step_hyp_11354⟩ := polynomial_rings_mem_of_matrix_det_lem 𝒢.z hz M h_mem_hyp_444 h_det_ne_zero_hyp_28
  have h_det_ne_zero_hyp_30 : M.det ≠ 0 := by
    intro h
    have := (det_mem_of_matrix_lem_30 𝒢.z M h_mem_hyp_444).2
    rw [h, artin_galois_eq_zero_lem_6] at this
    exact h_det_ne_zero_hyp_28 this.symm
  have h_det_hyp_42 : IsUnit M.det := isUnit_iff_ne_zero.mpr h_det_ne_zero_hyp_30
  have h_step_hyp_42754 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [h_step_hyp_9120]
    have := sum_mem_lem_4 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (h_step_hyp_55240 _) (h_step_hyp_11648 b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_55240 _) (h_step_hyp_11648 b l), h_step_hyp_56842]
  have h_step_hyp_57706 : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (h_step_hyp_42754 l).1 (h_step_hyp_53064 l).1
  choose artin_galois_iff_lem_284 h_step_hyp_48792 using fun l => h_step_hyp_43818 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((artin_galois_iff_lem_284 (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * ArtinGaloisNs1126 i l with hG
  set MatrixLinearNs1586 : Matrix (Fin r) ι 𝒢.K := M⁻¹ * ArtinGaloisNs1126 with h_eq_hyp_1912
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (h_step_hyp_55240 _) (𝒢.z.A.mul_mem h_mem_hyp_18 (h_step_hyp_57706 _))
  have h_mem_hyp_554 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (h_step_hyp_58022 k i)
  have h_mem_hyp_440 : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem h_mem_hyp_18 (h_step_hyp_57706 l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_mem_hyp_554 i) (h_mem_hyp_880 i l))
  have h_mem_hyp_2742 : ∀ k l, MatrixLinearNs1586 k l ∈ 𝒢.z.A := fun k l => by
    rw [h_eq_hyp_1912, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_step_hyp_58022 k i) (h_mem_hyp_880 i l)
  have h_step_hyp_38658 : ∀ k l, 𝒢.z.val (MatrixLinearNs1586 k l) =
      ((abelianHeightsDef_496 (fun l => 𝒢.z.val (ξ l)) (𝒢.polynomial_rings_eq_lem_4394 v ξ) J)⁻¹ * 𝒢.polynomial_rings_eq_lem_4394 v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := sum_mem_lem_4 𝒢.z Finset.univ (fun i => M⁻¹ k i * ArtinGaloisNs1126 i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_step_hyp_58022 k i) (h_mem_hyp_880 i l))
    rw [h_eq_hyp_1912, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← h_step_hyp_15050, ← h_step_hyp_11354]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [artin_galois_mem_lem_24 𝒢.z (h_step_hyp_58022 k i) (h_mem_hyp_880 i l), h_step_hyp_11610, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (MatrixLinearNs1586 k l) ∈ O := fun k l =>
    ((hO _ (h_mem_hyp_2742 k l)).1).mp (by rw [h_step_hyp_38658]; exact h_step_hyp_58470 k l)
  have val_fld_3796 : ArtinGaloisNs1126 = M * MatrixLinearNs1586 := by
    rw [h_eq_hyp_1912, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_det_hyp_42, Matrix.one_mul]
  have h_step_hyp_354 : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h_det_hyp_42, Matrix.vecMul_one]
  have h_step_hyp_54284 : ∀ k, G (J k) = ((artin_galois_iff_lem_284 (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * ArtinGaloisNs1126 i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, h_step_hyp_354, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have h_step_hyp_25874 : ∀ l, 𝒢.z.val (G l) = q * logFinPlaceDef C' l := by
    intro l
    have hs := sum_mem_lem_4 𝒢.z Finset.univ (fun i => c₀ i * ArtinGaloisNs1126 i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_mem_hyp_554 i) (h_mem_hyp_880 i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.polynomial_rings_eq_lem_4394 v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [artin_galois_mem_lem_22 𝒢.z (𝒢.z.A.mul_mem h_mem_hyp_18 (h_step_hyp_57706 l)) hs.1, artin_galois_mem_lem_24 𝒢.z h_mem_hyp_18 (h_step_hyp_57706 l), sum_mem_lem,
        artin_galois_mem_lem_24 𝒢.z (h_step_hyp_42754 l).1 (h_step_hyp_53064 l).1, (h_step_hyp_53064 l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [artin_galois_mem_lem_24 𝒢.z (h_mem_hyp_554 i) (h_mem_hyp_880 i l), h_step_hyp_11610]
    rw [e1, (h_step_hyp_42754 l).2]
    simp only [logFinPlaceDef, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h_step_hyp_28572 : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply h_step_hyp_2670 l; rw [h, artin_galois_eq_zero_lem_6]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have polynomial_rings_eq_lem_148 : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (h_step_hyp_28572 l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have h_step_hyp_15298 : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (ArtinGaloisNs1126 i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', h_eq_hyp_3386, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [h_step_hyp_59764, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have h_step_hyp_15524 : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (ArtinGaloisNs1126 i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (ArtinGaloisNs1126 i l) := by
    intro l
    rw [h_step_hyp_15298, h_step_hyp_15524]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have h_sum_hyp_274 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = ArtinGaloisNs1126 i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), h_step_hyp_54284 k, map_ratCast, ← h_step_hyp_48792 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (ArtinGaloisNs1126 i l) = ∑ k, η (J k) * ι' (MatrixLinearNs1586 k l) := by
    intro l
    have h1 : ∀ i, ArtinGaloisNs1126 i l = ∑ k, M i k * MatrixLinearNs1586 k l := fun i => by
      rw [val_fld_3796, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← h_sum_hyp_274, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_eq_hyp_1326 : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (MatrixLinearNs1586 k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (MatrixLinearNs1586 k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (MatrixLinearNs1586 k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (MatrixLinearNs1586 k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (polynomial_rings_eq_lem_148 (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (MatrixLinearNs1586 k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (MatrixLinearNs1586 k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (polynomial_rings_eq_lem_148 l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← h_step_hyp_25874 l, (hO _ (h_mem_hyp_440 l)).1, h_eq_hyp_1326 l]
    exact O.add_mem _ _ (𝒲.integral _ (polynomial_rings_eq_lem_148 l).1) (O.mem_of_valuation_le_one _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 l).le)
  · intro e he
    have hch := ((hO (ξ l) (h_mem_hyp_3902 l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (h_mem_hyp_440 l) (h_step_hyp_55240 _)
    have matrix_linear_eq_lem_4296 : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (logFinPlaceDef C' l - ρ * e) := by
      rw [artin_galois_mem_lem_14 𝒢.z (h_mem_hyp_440 l) (h_step_hyp_55240 _), h_step_hyp_25874, h_step_hyp_56842]
      push_cast
      ring
    rw [← matrix_linear_eq_lem_4296, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, h_eq_hyp_1326 l]
    simpa using polynomial_rings_eq_of_mvpoly_poly_lem_560 l

end Arithmetic2.V.SharpForm
