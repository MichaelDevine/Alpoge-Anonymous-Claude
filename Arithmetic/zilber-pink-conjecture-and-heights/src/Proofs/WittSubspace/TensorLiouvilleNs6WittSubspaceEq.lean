module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem witt_subspace_eq_lem_3172 (T : Closed2) {m n : ℕ}
    (h : T.tensorPower (m : ℝ) (T.o.pow Unit) = T.tensorPower (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := ConvexMeasureNs56.card_eq_lem_480 (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, ConvexMeasureNs56.card_eq_lem_480 (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem witt_subspace_ne_zero_lem_246 (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem witt_subspace_ne_zero_lem_156 (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := witt_subspace_ne_zero_lem_246 (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem artin_galois_mem_lem_24 {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have h_step_hyp_12022 : B.T.o.pow Unit ∈ B.T.C Unit := Closed2.convex_measure_le_lem_3976
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ h_step_hyp_12022
  have h2 := B.scalar (κ := Unit) b hb _ h_step_hyp_12022
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.submodule_lt_lem_10 (B.val b : ℝ) _ h_step_hyp_12022)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.tensorPower (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, h2', h3, ConvexMeasureNs56.card_le_lem_38] at h1
  have h4 := witt_subspace_eq_lem_3172 B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem tensor_liouville_eq_zero_lem_2 : B.val 1 = 0 := by
  have h_step_hyp_12022 : B.T.o.pow Unit ∈ B.T.C Unit := Closed2.convex_measure_le_lem_3976
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ h_step_hyp_12022
  rw [one_smul, CoreArithmeticNs170.Sub.matrix_eq_lem, OrderIso.apply_symm_apply] at h
  apply witt_subspace_eq_lem_3172 B.T
  rw [← h, Nat.cast_zero, Closed2.convex_measure_mem_lem_46 h_step_hyp_12022]

theorem artin_galois_mem_lem_6 {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.artin_galois_mem_lem_24 hn1 hn1
    rw [neg_one_mul, neg_neg, B.tensor_liouville_eq_zero_lem_2] at h
    omega
  rw [neg_eq_neg_one_mul, B.artin_galois_mem_lem_24 hn1 ha, h1, zero_add]

theorem witt_subspace_ne_zero_lem_112 (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := witt_subspace_ne_zero_lem_156 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.tensor_liouville_eq_zero_lem_2
  | succ e ih => rw [pow_succ, B.artin_galois_mem_lem_24 (pow_ne_zero _ hP) hP, ih, B.val_fld_5942]

theorem witt_subspace_ne_zero_lem_126 {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := witt_subspace_ne_zero_lem_156 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := witt_subspace_ne_zero_lem_156 𝔽 P.prop.ne_zero
  have h_mem_hyp_1020 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.matrix_linear_prop_lem_254 _ hP 1).2 (by rw [B.val_fld_5942])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.matrix_linear_prop_lem_254 _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ h_mem_hyp_1020)
  have h2 := (B.matrix_linear_prop_lem_254 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.tensor_liouville_eq_zero_lem_2] at h2
  omega

theorem sum_mem_lem {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := witt_subspace_ne_zero_lem_156 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.artin_galois_mem_lem_24 (pow_ne_zero _ hP) (witt_subspace_ne_zero_lem_156 𝔽 hm),
    B.witt_subspace_ne_zero_lem_112, B.witt_subspace_ne_zero_lem_126 hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem artin_galois_eq_lem_28 {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.sum_mem_lem hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.artin_galois_mem_lem_6 (witt_subspace_ne_zero_lem_156 𝔽 hn), B.sum_mem_lem hn]
    simp [padicValInt]

theorem witt_subspace_eq_zero_of_prime_lem_2 : B.T.MatrixLinearNs P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (witt_subspace_ne_zero_lem_246 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toCoreArithmeticNs16 (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [toCoreArithmeticNs16, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.artin_galois_eq_lem_28 hq] at h
  exact h

end AnalyticZeroFree.Field.TensorLiouvilleNs6

namespace AnalyticZeroFree.Field.CoreArithmeticNs2216
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

end AnalyticZeroFree.Field.CoreArithmeticNs2216
