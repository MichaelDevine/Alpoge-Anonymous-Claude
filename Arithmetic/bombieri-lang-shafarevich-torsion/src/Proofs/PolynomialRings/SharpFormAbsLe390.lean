module
public import Proofs.MatrixLinear.SharpFormSize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial

namespace PolynomialRingsNs426

theorem abs_le_lem_390 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : w n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc w ((n : F) + 1) ≤ w n + w 1 := w.add_le _ _
      _ ≤ n + 1 := by rw [w.map_one]; linarith

theorem abs_le_lem_2018 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (k : ℤ) : w k ≤ k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using abs_le_lem_390 w n
  · simpa [w.map_neg] using abs_le_lem_390 w n

theorem polynomial_rings_le_of_mvpoly_poly_lem_180 {F μ : Type} [Field F] (w : AbsoluteValue F ℝ) (v : μ → F) (core_arithmetic_eq_lem_15176 : ∀ m, w (v m) ≤ 1)
    (q : MvPolynomial μ ℤ) : w (aeval v q) ≤ WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 q := by
  rw [aeval_def, eval₂_eq, WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48, Nat.cast_sum]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [w.map_mul, w.map_prod]
  have h1 : ∏ i ∈ s.support, w (v i ^ s i) ≤ 1 := by
    apply Finset.prod_le_one₀
    all_goals intro i _
    all_goals first
      | exact w.nonneg _
      | (rw [w.map_pow]; exact pow_le_one₀ (w.nonneg _) (core_arithmetic_eq_lem_15176 i))
  have h2 : w (algebraMap ℤ F (q.coeff s)) ≤ (q.coeff s).natAbs := by
    rw [algebraMap_int_eq, eq_intCast]; exact abs_le_lem_2018 w _
  calc _ ≤ ((q.coeff s).natAbs : ℝ) * 1 :=
        mul_le_mul h2 h1 (Finset.prod_nonneg fun _ _ => w.nonneg _) (Nat.cast_nonneg _)
    _ = _ := mul_one _

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_122 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (p : Polynomial F) (hp : p ≠ 0) {β : F}
    (hβ : p.eval β = 0) :
    w β ≤ max 1 ((∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff) := by
  rcases le_or_gt (w β) 1 with h | h
  · exact le_max_of_le_left h
  refine le_max_of_le_right ?_
  have hlc : 0 < w p.leadingCoeff := w.pos (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hsum : p.leadingCoeff * β ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * β ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hβ
    rw [Polynomial.leadingCoeff]
    linear_combination hβ
  have key : w p.leadingCoeff * w β ^ p.natDegree ≤
      (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) * w β ^ (p.natDegree - 1) := by
    calc w p.leadingCoeff * w β ^ p.natDegree = w (∑ i ∈ Finset.range p.natDegree, p.coeff i * β ^ i) := by
          rw [← w.map_pow, ← w.map_mul, hsum, w.map_neg]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) * w β ^ (p.natDegree - 1) := by
        refine (w.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [w.map_mul, w.map_pow]
        have := Finset.mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (w.nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  rw [le_div_iff₀ hlc]
  cases hn : p.natDegree with
  | zero =>
    rw [hn] at key
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, zero_mul] at key
    linarith
  | succ k =>
    rw [hn, Nat.add_sub_cancel, pow_succ] at key
    have ht : 0 < w β ^ k := pow_pos (by linarith) _
    refine le_of_mul_le_mul_right ?_ ht
    nlinarith [key]

theorem abelian_heights_mem_of_mvpoly_poly_lem_8 {K F μ : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (y : μ → K) (hy : ∀ m, y m ∈ z.A) {b : K}
    (hb : b ∈ z.A) (P : Polynomial (MvPolynomial μ ℤ)) (h : P.eval₂ (aeval y).toRingHom b = 0) :
    P.eval₂ (aeval (z.val ∘ y)).toRingHom (z.val b) = 0 := by
  let ψ : MvPolynomial μ ℤ →+* z.A := (aeval fun m => (⟨y m, hy m⟩ : z.A)).toRingHom
  have h1 : z.A.subtype.comp ψ = (aeval y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((z.A.subtype.comp ψ).comp C) (((aeval y).toRingHom).comp C)) r
    · simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((z.φ.comp ψ).comp C) (((aeval (z.val ∘ y)).toRingHom).comp C)) r
    · simp [ψ, CoreArithmeticNs62.val, hy i]
  have h3 : P.eval₂ ψ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ P ψ z.A.subtype ⟨b, hb⟩
    rw [h1] at this
    show z.A.subtype _ = z.A.subtype 0
    rw [map_zero]
    exact this.trans h
  have h4 := Polynomial.hom_eval₂ P ψ z.φ ⟨b, hb⟩
  rw [h3, map_zero, h2] at h4
  have h5 : z.φ ⟨b, hb⟩ = z.val b := by simp [CoreArithmeticNs62.val, hb]
  rw [← h5]
  exact h4.symm

theorem polynomial_rings_le_lem_734 (k : ℕ) : 2 ≤ size k :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem polynomial_rings_le_lem_320 (a L : ℕ) : size (L + sumDef_256 a 3) * size (L + sumDef_256 a 3) ≤ size (L + sumDef_256 a 4) := by
  have hc : sumDef_256 a 3 + 1 ≤ sumDef_256 a 4 := by
    unfold sumDef_256
    have h1 : 1 ≤ (1000 * (a + 1)) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : (1000 * (a + 1)) ^ 4 = (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) := pow_succ _ _
    nlinarith
  calc size (L + sumDef_256 a 3) * size (L + sumDef_256 a 3) = size (L + sumDef_256 a 3 + 1) := by
        unfold size; rw [pow_succ, pow_mul, sq]
    _ ≤ size (L + sumDef_256 a 4) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem abelian_heights_le_of_log_lem_6 (X B B' d : ℕ) (hX : 2 ≤ X) (hB : 2 ≤ B) (hB' : B * B ≤ B') :
    max 1 ((B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d) ≤ (X : ℝ) ^ ((d + 1) * B') := by
  have h1 : B ≤ X ^ B := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX B)
  have h2 : B * (d + 2) ≤ (d + 1) * B' :=
    calc B * (d + 2) ≤ (d + 1) * (2 * B) := by nlinarith
      _ ≤ (d + 1) * (B * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B hB)
      _ ≤ (d + 1) * B' := Nat.mul_le_mul_left _ hB'
  have h3 : B * X ^ B * (X ^ B) ^ d ≤ X ^ ((d + 1) * B') :=
    calc B * X ^ B * (X ^ B) ^ d ≤ X ^ B * X ^ B * (X ^ B) ^ d := by gcongr
      _ = X ^ (B * (d + 2)) := by ring
      _ ≤ X ^ ((d + 1) * B') := Nat.pow_le_pow_right (by omega) h2
  have h4 : 1 ≤ X ^ ((d + 1) * B') := Nat.one_le_pow _ _ (by omega)
  refine max_le ?_ ?_
  · exact_mod_cast h4
  · exact_mod_cast h3

theorem mvpoly_poly_supp_le_lem_40 {μ : Type} (N : ℕ) : WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (C (N : ℤ) : MvPolynomial μ ℤ) = N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48]
  · have : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48, support_C]
    simp only [this, ↓reduceIte, Finset.sum_singleton, coeff_C]
    simp

end PolynomialRingsNs426

open PolynomialRingsNs426 in
theorem polynomial_rings_eq_lem_6706 : PolynomialRingsNs426 := by
  intro hIE F _ _ 𝒢 a X L d μ _ y b w hs ha hX hμ hy hb hint hw hyw
  obtain ⟨P, N, hN, hlc, h_step_hyp_47216, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ :=
    hIE a X L 𝒢.s 𝒢.K μ 𝒢.T y b 𝒢.basis hs ha hX hμ (fun m => (hy m).2) hb.2 hint
  generalize h_step_hyp_21066 : size (L + sumDef_256 a 3) = B at h_step_hyp_47216
  set φ : MvPolynomial μ ℤ →+* F := (aeval (𝒢.z.val ∘ y)).toRingHom with hφ
  have h_step_hyp_47476 : φ P.leadingCoeff = (N : F) := by simp [hφ, hlc]
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_ne_zero_hyp_1846 : φ P.leadingCoeff ≠ 0 := h_step_hyp_47476 ▸ hNF
  set p := P.map φ with hp
  have hpne : p ≠ 0 := by
    intro h0
    have := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ h_ne_zero_hyp_1846
    rw [← hp, h0, Polynomial.leadingCoeff_zero] at this
    exact h_ne_zero_hyp_1846 this.symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : p.eval (𝒢.z.val b) = 0 := by
    rw [hp, Polynomial.eval_map]
    exact abelian_heights_mem_of_mvpoly_poly_lem_8 𝒢.z y (fun m => (hy m).1) hb.1 P matrix_linear_eq_of_mvpoly_poly_lem_12
  have IsPolyCoeffNatDegLePred6 : p.natDegree = P.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ h_ne_zero_hyp_1846
  have h_eq_hyp_2866 : p.leadingCoeff = (N : F) := by
    rw [hp, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ h_ne_zero_hyp_1846, h_step_hyp_47476]
  have hcoeff : ∀ i, w (p.coeff i) ≤ (X : ℝ) ^ B := by
    intro i
    rw [hp, Polynomial.coeff_map]
    refine (polynomial_rings_le_of_mvpoly_poly_lem_180 w _ hyw _).trans ?_
    exact_mod_cast (h_step_hyp_47216.2 i).2
  have hS : ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) ≤ (B : ℝ) * (X : ℝ) ^ B := by
    calc ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) ≤ ∑ _i ∈ Finset.range p.natDegree, (X : ℝ) ^ B :=
          Finset.sum_le_sum fun i _ => hcoeff i
      _ = p.natDegree * (X : ℝ) ^ B := by simp
      _ ≤ (B : ℝ) * (X : ℝ) ^ B := by
          gcongr
          rw [IsPolyCoeffNatDegLePred6]
          exact_mod_cast h_step_hyp_47216.1
  have h_abs_le_hyp_192 : (N : ℝ) ≤ (X : ℝ) ^ B := by
    have h := (h_step_hyp_47216.2 P.natDegree).2
    rw [← Polynomial.leadingCoeff, hlc, mvpoly_poly_supp_le_lem_40] at h
    exact_mod_cast h
  have h_le_hyp_9900 : 0 < w (N : F) := w.pos hNF
  have h_tot_deg_le_hyp_6 := hw N hN.ne'
  have log_height_le_lem_26 : (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff ≤
      (B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d := by
    rw [h_eq_hyp_2866, div_le_iff₀ h_le_hyp_9900]
    have hS0 : 0 ≤ ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) := Finset.sum_nonneg fun _ _ => w.nonneg _
    have h_dvd_hyp_80 : (N : ℝ) ^ d ≤ ((X : ℝ) ^ B) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) h_abs_le_hyp_192 d
    have hBX : 0 ≤ (B : ℝ) * (X : ℝ) ^ B := by positivity
    calc ∑ i ∈ Finset.range p.natDegree, w (p.coeff i)
        ≤ (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) * (w (N : F) * (N : ℝ) ^ d) := le_mul_of_one_le_right hS0 h_tot_deg_le_hyp_6
      _ ≤ ((B : ℝ) * (X : ℝ) ^ B) * (w (N : F) * ((X : ℝ) ^ B) ^ d) := by
          gcongr
      _ = _ := by ring
  calc w (𝒢.z.val b) ≤ max 1 ((∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff) :=
        combinatorics_graph_prop_of_mvpoly_poly_lem_122 w p hpne witt_subspace_prop_of_mvpoly_poly_lem_138
    _ ≤ max 1 ((B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d) := max_le_max le_rfl log_height_le_lem_26
    _ ≤ (X : ℝ) ^ ((d + 1) * size (L + sumDef_256 a 4)) :=
        abelian_heights_le_of_log_lem_6 X B _ d hX (h_step_hyp_21066 ▸ polynomial_rings_le_lem_734 _) (h_step_hyp_21066 ▸ polynomial_rings_le_lem_320 a L)

end Arithmetic2.V.SharpForm
