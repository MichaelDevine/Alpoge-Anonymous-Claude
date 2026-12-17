module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Convex.ConvexMatrixTendstoMem2

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem aux_eq_lem_14768 (T : aux_sym_223) {m n : ℕ}
    (h : T.aux_sym_9569 (m : ℝ) (T.o.pow Unit) = T.aux_sym_9569 (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := AuxNs227.ennreal_card_eq_lem_3 (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, AuxNs227.ennreal_card_eq_lem_3 (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem aux_ne_zero_lem_925 (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem aux_ne_zero_lem_627 (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := aux_ne_zero_lem_925 (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem aux_lem_585 {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have h_step_10594 : B.T.o.pow Unit ∈ B.T.C Unit := aux_sym_223.aux_mem_lem_2553
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ h_step_10594
  have h2 := B.scalar (κ := Unit) b hb _ h_step_10594
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.aux_sym_7336 (B.val b : ℝ) _ h_step_10594)
  have aux_sym_4595 : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.aux_sym_9569 (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [aux_sym_4595, ← AuxStruct26.Sub.aux_eq_lem_195, h2', h3, AuxNs227.aux_eq_lem_722] at h1
  have h4 := aux_eq_lem_14768 B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem aux_lem_319 : B.val 1 = 0 := by
  have h_step_10594 : B.T.o.pow Unit ∈ B.T.C Unit := aux_sym_223.aux_mem_lem_2553
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ h_step_10594
  rw [one_smul, AuxStruct26.Sub.aux_lem_78, OrderIso.apply_symm_apply] at h
  apply aux_eq_lem_14768 B.T
  rw [← h, Nat.cast_zero, aux_sym_223.aux_eq_lem_845 h_step_10594]

theorem aux_eq_lem_77 {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.aux_lem_585 hn1 hn1
    rw [neg_one_mul, neg_neg, B.aux_lem_319] at h
    omega
  rw [neg_eq_neg_one_mul, B.aux_lem_585 hn1 ha, h1, zero_add]

theorem aux_eq_lem_6350 (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := aux_ne_zero_lem_627 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.aux_lem_319
  | succ e ih => rw [pow_succ, B.aux_lem_585 (pow_ne_zero _ hP) hP, ih, B.fld_2623]

theorem aux_eq_zero_lem_933 {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := aux_ne_zero_lem_627 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := aux_ne_zero_lem_627 𝔽 P.prop.ne_zero
  have h_step_12561 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.aux_sym_1310 _ hP 1).2 (by rw [B.fld_2623])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.aux_sym_1310 _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ h_step_12561)
  have h2 := (B.aux_sym_1310 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.aux_lem_319] at h2
  omega

theorem aux_eq_lem_4 {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := aux_ne_zero_lem_627 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.aux_lem_585 (pow_ne_zero _ hP) (aux_ne_zero_lem_627 𝔽 hm),
    B.aux_eq_lem_6350, B.aux_eq_zero_lem_933 hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem aux_eq_lem_60 {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.aux_eq_lem_4 hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.aux_eq_lem_77 (aux_ne_zero_lem_627 𝔽 hn), B.aux_eq_lem_4 hn]
    simp [padicValInt]

theorem aux_lem_13515 : B.T.AuxNs4 P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (aux_ne_zero_lem_925 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toAuxStruct4 (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [toAuxStruct4, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.aux_eq_lem_60 hq] at h
  exact h

end aux_sym_9833.Field.AuxNs281

namespace aux_sym_9833.Field.aux_sym_5890
open aux_sym_4249
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

end aux_sym_9833.Field.aux_sym_5890
