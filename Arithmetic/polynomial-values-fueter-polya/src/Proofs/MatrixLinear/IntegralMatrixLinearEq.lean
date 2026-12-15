module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

private lemma matrix_linear_eq_lem_7082 (a : ℕ) (A B : ℤ[X]) (x y : ℤ) :
    mvpolyPolyDef_66 a (A + B) x y = mvpolyPolyDef_66 a A x y + mvpolyPolyDef_66 a B x y := by
  simp only [mvpolyPolyDef_66, coeff_add, add_mul, Finset.sum_add_distrib]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_510 (a : ℕ) (A : ℤ[X]) (x y : ℤ) :
    ((mvpolyPolyDef_66 a A x y : ℤ) : ℚ) = mvpolyPolyDef_66 a (A.map (Int.castRingHom ℚ)) x y := by
  simp [mvpolyPolyDef_66, coeff_map]

private lemma coeff_eq_lem_616 {K : Type} [CommRing K] (a : ℕ) (A : K[X]) (x : K) :
    mvpolyPolyDef_66 a A x 0 = A.coeff a * x ^ a := by
  rw [mvpolyPolyDef_66, Finset.sum_eq_single a]
  · simp
  · intro i hi coeff_ne_zero_of_val_lem
    have : 0 < a - i := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this.ne']
  · simp

private lemma matrix_linear_eq_of_nat_deg_lem_22 {K : Type} [Field K] (a : ℕ) (A : K[X]) (hA : A.natDegree ≤ a)
    (x y : K) (hy : y ≠ 0) : mvpolyPolyDef_66 a A x y = y ^ a * A.eval (x / y) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hA), mvpolyPolyDef_66, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  rw [div_pow]
  field_simp

private lemma matrix_linear_eq_of_nat_deg_lem_10 {K : Type} [Field K] (a b : ℕ) (A B : K[X])
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) (x y : K) :
    mvpolyPolyDef_66 (a + b) (A * B) x y = mvpolyPolyDef_66 a A x y * mvpolyPolyDef_66 b B x y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [coeff_eq_lem_616, coeff_eq_lem_616, coeff_eq_lem_616,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [matrix_linear_eq_of_nat_deg_lem_22 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ _ hy,
      matrix_linear_eq_of_nat_deg_lem_22 _ _ hA _ _ hy, matrix_linear_eq_of_nat_deg_lem_22 _ _ hB _ _ hy, eval_mul, pow_add]
    ring

private lemma matrix_linear_eq_of_nat_deg_lem_28 (a b : ℕ) (A B : ℤ[X]) (hA : A.natDegree ≤ a)
    (hB : B.natDegree ≤ b) (x y : ℤ) :
    mvpolyPolyDef_66 (a + b) (A * B) x y = mvpolyPolyDef_66 a A x y * mvpolyPolyDef_66 b B x y := by
  have h := matrix_linear_eq_of_nat_deg_lem_10 a b (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))
    (natDegree_map_le.trans hA) (natDegree_map_le.trans hB) x y
  rw [← Polynomial.map_mul, ← matrix_linear_eq_of_mvpoly_poly_lem_510, ← matrix_linear_eq_of_mvpoly_poly_lem_510, ← matrix_linear_eq_of_mvpoly_poly_lem_510] at h
  exact_mod_cast h

private lemma matrix_linear_eq_lem_10390 (k : ℕ) (r x y : ℤ) :
    mvpolyPolyDef_66 k (C r * X ^ k) x y = r * x ^ k := by
  rw [mvpolyPolyDef_66, Finset.sum_eq_single k]
  · simp
  · intro i _ coeff_ne_zero_of_val_lem
    simp [coeff_X_pow, coeff_ne_zero_of_val_lem]
  · simp

private lemma matrix_linear_eq_lem_5278 (k : ℕ) (r x y : ℤ) :
    mvpolyPolyDef_66 k (C r * 1) x y = r * y ^ k := by
  rw [mvpolyPolyDef_66, Finset.sum_eq_single 0]
  · simp
  · intro i _ coeff_ne_zero_of_val_lem
    rw [mul_one, coeff_C]
    simp [coeff_ne_zero_of_val_lem]
  · simp

private lemma abs_le_of_coeff_lem_4 (a : ℕ) (A : ℤ[X]) (B : ℤ) (hB : ∀ i, |A.coeff i| ≤ B)
    (x y : ℤ) :
    |mvpolyPolyDef_66 a A x y| ≤ ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
  unfold mvpolyPolyDef_66
  calc |∑ i ∈ Finset.range (a + 1), A.coeff i * x ^ i * y ^ (a - i)|
      ≤ ∑ i ∈ Finset.range (a + 1), |A.coeff i * x ^ i * y ^ (a - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (a + 1), B * max |x| |y| ^ a := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |x| ^ i ≤ max |x| |y| ^ i :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
        have h2 : |y| ^ (a - i) ≤ max |x| |y| ^ (a - i) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        have he : max |x| |y| ^ a = max |x| |y| ^ i * max |x| |y| ^ (a - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [he, mul_assoc]
        exact mul_le_mul (hB i) (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
          ((abs_nonneg _).trans (hB i))
    _ = ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma abs_le_of_coeff_lem_6 (f g : ℤ[X]) (m : ℕ) (B : ℤ) (hB0 : 0 ≤ B)
    (hf : ∀ i, |f.coeff i| ≤ B) (hg : ∀ i, |g.coeff i| ≤ B) (i j : Fin (m + m)) :
    |sylvester f g m m i j| ≤ B := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg, hB0]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf, hB0]

private lemma det_abs_le_of_matrix_lem_4 {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ)
    (hS : ∀ i j, |S i j| ≤ B) :
    |S.det| ≤ k.factorial * B ^ k := by
  simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hS

private lemma abs_le_of_matrix_lem_18 {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hS : ∀ i j, |S i j| ≤ B) (i j : Fin k) : |S.adjugate i j| ≤ k.factorial * B ^ k := by
  rw [Matrix.adjugate_apply]
  refine det_abs_le_of_matrix_lem_4 _ _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp <;> linarith
  · exact hS a b

private lemma matrix_linear_ne_zero_of_coprime_coeff_lem {K : Type} [Field K] (f g : K[X]) (m : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hfg : IsCoprime f g)
    (h : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0) : resultant f g m m ≠ 0 := by
  rcases h with h | h
  · have hfm : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hf h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
    have e : resultant f g m m = f.coeff m ^ k * resultant f g m g.natDegree := by
      have := resultant_add_right_deg f g m g.natDegree k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (pow_ne_zero _ h) ?_
    have := resultant_ne_zero f g hfg
    rwa [hfm] at this
  · have hgm : g.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hg h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have e : resultant f g m m =
        (-1) ^ (m * k) * g.coeff m ^ k * resultant f g f.natDegree m := by
      have := resultant_add_left_deg f g f.natDegree m k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h)) ?_
    have := resultant_ne_zero f g hfg
    rwa [hgm] at this

private lemma sum_eq_of_matrix_det_lem_6 (f g : ℤ[X]) (m : ℕ) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ m) (T : ℤ[X]) (hT : T ∈ degreeLT ℤ (m + m))
    (val_fld_5822 : ∀ i, |T.coeff i| ≤ 1) (B : ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ i j, |(sylvester f g m m).adjugate i j| ≤ B) :
    ∃ p q : ℤ[X], p.degree < m ∧ q.degree < m ∧
      (∀ i, |p.coeff i| ≤ (m + m : ℕ) * B) ∧
      (∀ i, |q.coeff i| ≤ (m + m : ℕ) * B) ∧ f * q + g * p = C (resultant f g m m) * T := by
  set PQ := adjSylvester (m := m) (n := m) f g ⟨T, hT⟩ with hPQ
  have key := congrArg Subtype.val
    (LinearMap.congr_fun (sylveserMap_comp_adjSylvester f g hf hg) ⟨T, hT⟩)
  have h_step_hyp_27416 := LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (m + m))
    (((degreeLT.basis ℤ m).prod (degreeLT.basis ℤ m)).reindex finSumFinEquiv)
    (adjSylvester (m := m) (n := m) f g) ⟨T, hT⟩
  simp only [adjSylvester, LinearMap.toMatrix_toLin] at h_step_hyp_27416
  rw [← adjSylvester, ← hPQ] at h_step_hyp_27416
  have hbound : ∀ k, |((sylvester f g m m).adjugate.mulVec
      ((degreeLT.basis ℤ (m + m)).repr ⟨T, hT⟩)) k| ≤ (m + m : ℕ) * B := by
    intro k
    simp only [Matrix.mulVec, dotProduct, degreeLT.basis_repr]
    calc _ ≤ ∑ j, |(sylvester f g m m).adjugate k j * T.coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m + m), B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have := hB k j
          have := val_fld_5822 j
          nlinarith [abs_nonneg ((sylvester f g m m).adjugate k j), abs_nonneg (T.coeff j)]
      _ = (m + m : ℕ) * B := by simp
  refine ⟨PQ.1, PQ.2, mem_degreeLT.mp PQ.1.2, mem_degreeLT.mp PQ.2.2, fun i => ?_,
    fun i => ?_, ?_⟩
  · by_cases hi : i < m
    · have := congrFun h_step_hyp_27416 (finSumFinEquiv (Sum.inl ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inl,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.1.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · by_cases hi : i < m
    · have := congrFun h_step_hyp_27416 (finSumFinEquiv (Sum.inr ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inr,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.2.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · simpa [← hPQ, Algebra.smul_def] using key

private lemma deriv_coeff_eq_lem_6 (n : ℕ) (φ : ℤ[X]) (i : ℕ) :
    (n • φ - X * derivative φ).coeff i = ((n : ℤ) - i) * φ.coeff i := by
  rcases i with _ | i
  · simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

theorem deriv_coprime_le_of_coeff_lem (m : ℕ) (hm : 2 ≤ m) (D : ℕ)
    (hC : 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ D) (φ : ℤ[X]) (H : ℕ)
    (hsq : IsNatDegEqPred (m + 1) (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) :
    ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ D * H ^ D ∧ ∀ x y : ℤ,
      (IsCoprime x y → ∀ q : ℤ, q ∣ mvpolyPolyDef_66 m φ.derivative x y →
        q ∣ mvpolyPolyDef_66 m ((m + 1) • φ - X * φ.derivative) x y → q ∣ R) ∧
      max |x| |y| ^ m ≤ D * H ^ D *
        max |mvpolyPolyDef_66 m φ.derivative x y| |mvpolyPolyDef_66 m ((m + 1) • φ - X * φ.derivative) x y| := by
  set f := derivative φ with h_step_hyp_3754
  set g := (m + 1) • φ - X * derivative φ with h_step_hyp_44526
  set ι := Int.castRingHom ℚ
  have hdm : (φ.map ι).natDegree = φ.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) φ
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    rintro rfl
    exact hsq.1.ne_zero (Polynomial.map_zero ι)
  have IsPolyCoeffNatDegLePred6 : φ.natDegree = m + 1 ∨ φ.natDegree = m := by
    rcases hsq.2 with h | h <;> rw [hdm] at h <;> omega
  have h_le_hyp_1782 : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.mpr h_ne_zero_hyp_34)).trans (hH _)
  have hφc : ∀ i, m + 1 < i → φ.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hfc : ∀ i, |f.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [h_step_hyp_3754, coeff_derivative]
    by_cases hi : i + 1 ≤ m + 1
    · rw [abs_mul, mul_comm]
      have h1 : |((i : ℤ) + 1)| ≤ (m : ℤ) + 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hi
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [zero_mul, abs_zero]
      positivity
  have matrix_linear_mem_lem_2216 : ∀ i, |g.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [h_step_hyp_44526, deriv_coeff_eq_lem_6]
    by_cases hi : i ≤ m + 1
    · rw [abs_mul]
      have h1 : |(((m + 1 : ℕ) : ℤ) - i)| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        constructor <;> push_cast <;> omega
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [mul_zero, abs_zero]
      positivity
  have hfd : f.natDegree ≤ m := (natDegree_derivative_le φ).trans (by omega)
  have hgd : g.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [h_step_hyp_44526, deriv_coeff_eq_lem_6]
    by_cases h : N = m + 1
    · subst h
      simp
    · rw [hφc _ (by omega), mul_zero]
  have hS := abs_le_of_coeff_lem_6 f g m _ (by positivity) hfc matrix_linear_mem_lem_2216
  have hB1 : (1 : ℤ) ≤ ((m : ℤ) + 1) * H := by nlinarith
  have hadj := abs_le_of_matrix_lem_18 _ _ hB1 hS
  have diff_det_eq_of_matrix_lem_6 : |resultant f g m m| ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by
    rw [resultant]
    simpa [Fintype.card_fin] using det_abs_le_of_matrix_lem_4 _ _ hS
  have h_step_hyp_14068 : resultant f g m m ≠ 0 := by
    have hsep : IsCoprime (φ.map ι) (derivative (φ.map ι)) :=
      PerfectField.separable_iff_squarefree.mpr hsq.1
    have hu : IsUnit (((m + 1 : ℕ) : ℚ[X])) := by
      rw [← map_natCast C]
      exact isUnit_C.mpr (Ne.isUnit (by positivity))
    have h2 := ((isCoprime_mul_unit_left_left hu _ _).mpr hsep).add_mul_left_left (-X)
    have e1 : f.map ι = derivative (φ.map ι) := (derivative_map φ ι).symm
    have e2 : g.map ι = ((m + 1 : ℕ) : ℚ[X]) * φ.map ι + derivative (φ.map ι) * (-X) := by
      rw [h_step_hyp_44526, nsmul_eq_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_natCast, map_X, ← derivative_map]
      ring
    have hcop : IsCoprime (f.map ι) (g.map ι) := by
      rw [e1, e2]
      exact h2.symm
    have h_step_hyp_40776 : (f.map ι).coeff m ≠ 0 ∨ (g.map ι).coeff m ≠ 0 := by
      simp only [coeff_map, map_ne_zero_iff _ (RingHom.injective_int ι)]
      rcases IsPolyCoeffNatDegLePred6 with h | h
      · left
        rw [h_step_hyp_3754, coeff_derivative]
        have : φ.coeff (m + 1) ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr h_ne_zero_hyp_34
        exact mul_ne_zero this (by positivity)
      · right
        rw [h_step_hyp_44526, deriv_coeff_eq_lem_6]
        have : φ.coeff m ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr h_ne_zero_hyp_34
        simpa using this
    have := matrix_linear_ne_zero_of_coprime_coeff_lem _ _ m (natDegree_map_le.trans hfd)
      (natDegree_map_le.trans hgd) hcop h_step_hyp_40776
    rw [resultant_map_map] at this
    intro h
    exact this (by simp [h])
  have hB0 : (0 : ℤ) ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by positivity
  obtain ⟨p₁, q₁, hp₁, hq₁, h_step_hyp_16308, h_step_hyp_13682, e₁⟩ := sum_eq_of_matrix_det_lem_6 f g m hfd hgd
    (X ^ (m + (m - 1))) (mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_X_pow]; split_ifs <;> simp) _ hB0 hadj
  obtain ⟨p₂, q₂, hp₂, hq₂, h_step_hyp_27144, h_step_hyp_6584, e₂⟩ := sum_eq_of_matrix_det_lem_6 f g m hfd hgd
    1 (mem_degreeLT.mpr (by rw [degree_one]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_one]; split_ifs <;> simp) _ hB0 hadj
  have hnd : ∀ p : ℤ[X], p.degree < m → p.natDegree ≤ m - 1 := fun p hp =>
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast (by omega : m ≤ N)))
  have form : ∀ p q : ℤ[X], p.degree < m → q.degree < m → ∀ x y : ℤ,
      mvpolyPolyDef_66 (m + (m - 1)) (f * q + g * p) x y =
        mvpolyPolyDef_66 m f x y * mvpolyPolyDef_66 (m - 1) q x y +
          mvpolyPolyDef_66 m g x y * mvpolyPolyDef_66 (m - 1) p x y := by
    intro p q hp hq x y
    rw [matrix_linear_eq_lem_7082, matrix_linear_eq_of_nat_deg_lem_28 _ _ _ _ hfd (hnd q hq), matrix_linear_eq_of_nat_deg_lem_28 _ _ _ _ hgd (hnd p hp)]
  set R := resultant f g m m with hR
  set e := m + (m - 1) with he
  have h₁ : ∀ x y : ℤ, mvpolyPolyDef_66 m f x y * mvpolyPolyDef_66 (m - 1) q₁ x y +
      mvpolyPolyDef_66 m g x y * mvpolyPolyDef_66 (m - 1) p₁ x y = R * x ^ e := by
    intro x y
    rw [← form _ _ hp₁ hq₁, e₁, matrix_linear_eq_lem_10390]
  have h₂ : ∀ x y : ℤ, mvpolyPolyDef_66 m f x y * mvpolyPolyDef_66 (m - 1) q₂ x y +
      mvpolyPolyDef_66 m g x y * mvpolyPolyDef_66 (m - 1) p₂ x y = R * y ^ e := by
    intro x y
    rw [← form _ _ hp₂ hq₂, e₂, matrix_linear_eq_lem_5278]
  set IsAbsLtPred38 : ℤ := ((m + m : ℕ) : ℤ) * ((m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m))
    with h_eq_hyp_7758
  have h_eq_hyp_6070 : 2 * (m : ℤ) * IsAbsLtPred38 ≤ (D : ℤ) * (H : ℤ) ^ D := by
    have matrix_linear_eq_lem_9940 : 2 * (m : ℤ) * IsAbsLtPred38 =
        ((4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) : ℕ) : ℤ) *
          (H : ℤ) ^ (m + m) := by
      rw [h_eq_hyp_7758]
      push_cast
      rw [mul_pow]
      ring
    rw [matrix_linear_eq_lem_9940]
    exact mul_le_mul (by exact_mod_cast (by omega)) (pow_le_pow_right₀ h_le_hyp_1782 (by omega))
      (by positivity) (by positivity)
  refine ⟨R, h_step_hyp_14068, ?_, fun x y => ⟨?_, ?_⟩⟩
  · refine diff_det_eq_of_matrix_lem_6.trans (le_trans ?_ h_eq_hyp_6070)
    rw [h_eq_hyp_7758]
    push_cast
    have : (1 : ℤ) ≤ 2 * m * (m + m) := by nlinarith
    nlinarith
  · intro hxy q polynomial_rings_eq_lem_774 norm_le_lem_540
    have d1 : q ∣ R * x ^ e := by
      rw [← h₁]
      exact dvd_add (dvd_mul_of_dvd_left polynomial_rings_eq_lem_774 _) (dvd_mul_of_dvd_left norm_le_lem_540 _)
    have d2 : q ∣ R * y ^ e := by
      rw [← h₂]
      exact dvd_add (dvd_mul_of_dvd_left polynomial_rings_eq_lem_774 _) (dvd_mul_of_dvd_left norm_le_lem_540 _)
    obtain ⟨u, v, huv⟩ := hxy.pow (m := e) (n := e)
    have h_step_hyp_58844 : R = u * (R * x ^ e) + v * (R * y ^ e) := by linear_combination (-R) * huv
    rw [h_step_hyp_58844]
    exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
  · set M := max |x| |y| with hM
    set MatrixLinearNs556 := max |mvpolyPolyDef_66 m f x y| |mvpolyPolyDef_66 m g x y| with h_measurable_hyp_90
    have hP : ∀ p : ℤ[X], (∀ i, |p.coeff i| ≤ IsAbsLtPred38) →
        |mvpolyPolyDef_66 (m - 1) p x y| ≤ m * IsAbsLtPred38 * M ^ (m - 1) := by
      intro p hp
      have := abs_le_of_coeff_lem_4 (m - 1) p IsAbsLtPred38 hp x y
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
    have comb : ∀ P Q t : ℤ, mvpolyPolyDef_66 m f x y * Q + mvpolyPolyDef_66 m g x y * P = R * t →
        |P| ≤ m * IsAbsLtPred38 * M ^ (m - 1) → |Q| ≤ m * IsAbsLtPred38 * M ^ (m - 1) →
        |R| * |t| ≤ 2 * (m * IsAbsLtPred38 * M ^ (m - 1)) * MatrixLinearNs556 := by
      intro P Q t h hPb hQb
      rw [← abs_mul, ← h]
      calc _ ≤ |mvpolyPolyDef_66 m f x y * Q| + |mvpolyPolyDef_66 m g x y * P| := abs_add_le _ _
        _ = |mvpolyPolyDef_66 m f x y| * |Q| + |mvpolyPolyDef_66 m g x y| * |P| := by rw [abs_mul, abs_mul]
        _ ≤ MatrixLinearNs556 * (m * IsAbsLtPred38 * M ^ (m - 1)) + MatrixLinearNs556 * (m * IsAbsLtPred38 * M ^ (m - 1)) := by
            have matrixLinearDef_936 : 0 ≤ MatrixLinearNs556 := (abs_nonneg _).trans (le_max_left _ _)
            exact add_le_add (mul_le_mul (le_max_left _ _) hQb (abs_nonneg _) matrixLinearDef_936)
              (mul_le_mul (le_max_right _ _) hPb (abs_nonneg _) matrixLinearDef_936)
        _ = 2 * (m * IsAbsLtPred38 * M ^ (m - 1)) * MatrixLinearNs556 := by ring
    have hx := comb _ _ _ (h₁ x y) (hP _ h_step_hyp_16308) (hP _ h_step_hyp_13682)
    have hy := comb _ _ _ (h₂ x y) (hP _ h_step_hyp_27144) (hP _ h_step_hyp_6584)
    rw [abs_pow] at hx hy
    have h_step_hyp_16080 : |R| * M ^ e ≤ 2 * (m * IsAbsLtPred38 * M ^ (m - 1)) * MatrixLinearNs556 := by
      rcases max_choice |x| |y| with h | h
      · rwa [show M ^ e = |x| ^ e by rw [hM, h]]
      · rwa [show M ^ e = |y| ^ e by rw [hM, h]]
    have h_ne_zero_hyp_1506 : 0 ≤ MatrixLinearNs556 := (abs_nonneg _).trans (le_max_left _ _)
    have h_le_hyp_3636 : 0 ≤ IsAbsLtPred38 := by positivity
    have h_eq_hyp_322 : M ^ m ≤ 2 * m * IsAbsLtPred38 * MatrixLinearNs556 := by
      have prop_fld_1538 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
      rcases prop_fld_1538.lt_or_eq with hMp | h_ne_zero_hyp_434
      · have hR1 : (1 : ℤ) ≤ |R| := Int.one_le_abs h_step_hyp_14068
        have hpos : 0 < M ^ (m - 1) := pow_pos hMp _
        have : M ^ m * M ^ (m - 1) ≤ (2 * m * IsAbsLtPred38 * MatrixLinearNs556) * M ^ (m - 1) := by
          calc M ^ m * M ^ (m - 1) = M ^ e := by rw [he, pow_add]
            _ ≤ |R| * M ^ e := le_mul_of_one_le_left (by positivity) hR1
            _ ≤ 2 * (m * IsAbsLtPred38 * M ^ (m - 1)) * MatrixLinearNs556 := h_step_hyp_16080
            _ = (2 * m * IsAbsLtPred38 * MatrixLinearNs556) * M ^ (m - 1) := by ring
        exact le_of_mul_le_mul_right this hpos
      · rw [← h_ne_zero_hyp_434, zero_pow (by omega)]
        positivity
    calc M ^ m ≤ 2 * m * IsAbsLtPred38 * MatrixLinearNs556 := h_eq_hyp_322
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_eq_hyp_6070) h_ne_zero_hyp_1506

theorem matrix_linear_exists_lem_1472 : IsDerivCoprimeCoeffExistsPred2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨_, fun φ H hsq hH => deriv_coprime_le_of_coeff_lem m (by omega) _ le_rfl φ H hsq hH⟩

end Corollaries.Integral
