import Proofs.NumberField.NumberFieldMatrixFinrank41

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs5642

theorem of_prime_lem_155 {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : auxDef_10032 ℓ a b)
    (n : ℕ) :
    auxDef_10032 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem ideal_mem_lem_44 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem aux_sym_385 {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem ne_of_matrix_lem {A : AuxStruct6} (h_step_48409 : matrixFinrankLogDef A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.AuxStruct4) (S : A.M.Sub ι) (hS : A.B.AuxNs457 S) (ℓ : Nat.Primes) :
        A.B.matrixEnnrealNnrealDef_3 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := aux_sym_385 fun p i => aux_sym_2211 (t p i)
  exact (h_step_48409 t S c ∅ hS hc hle).1 ℓ

theorem matrix_le_lem_40 (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.aux_sym_68 ℓ).T.o ≤ matrixFinsetDef_7 A ℓ a Z r :=
  le_sup_right

theorem norm_ennreal_le_lem (h_step_28962 : normEnnrealFinsetDef) (h_step_48274 : matrixSumDef_8) (aux_sym_5794 : auxDef_1266) {A : AuxStruct6}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (ℓ : Nat.Primes) (s : A.AuxStruct4) (Q e : ℕ)
    (a : Fin k → A.AuxStruct4) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ auxDef_10585 ℓ (a v) (s - N v * Q))
    (aux_sym_8282 : Pairwise fun v w => auxDef_10032 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (A.B.op ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e)
          (A.B.aux_sym_2528 ℓ (C.E.aux_decl_973 e))) := by
  refine (Finset.sum_le_sum fun v _ => h_step_28962 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_step_48274 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => matrixFinsetDef_7 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => of_prime_lem_155 ℓ.2 (aux_sym_8282 hvw) (2 * R))
    fun v => ⟨matrix_le_lem_40 _ _ _ _ _, aux_sym_5794 A C ℓ s (a v) Q e v (ha v).2⟩

end AuxNs5642

open AuxNs5642 in
theorem aux_lem_1937 : AuxNs5642 := by
  intro h_step_28962 h_step_48274 aux_sym_5794 h_step_3201 h_step_44915 aux_sym_7774 A k R H N z C s Q h_step_32439 aux_sym_8036 hQ h_step_1917
  obtain ⟨-, h_step_48409⟩ := h_step_32439
  set u : Fin k → A.AuxStruct4 := fun v => s - (N v : A.AuxStruct4) * (Q : A.AuxStruct4)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (aux_sym_8036 v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.AuxStruct4) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, ideal_mem_lem_44 h_step_1917 _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, aux_sym_2075, ha, aux_sym_8282, hx⟩ := h_step_3201 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    aux_sym_2075, hx, ?_⟩
  obtain ⟨-, hint, -, h_step_835, -⟩ := aux_sym_7774 A C s Q aux_sym_8036 hQ
  set y := aux_decl_476 C s Q with hy
  have hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.aux_sym_5829 v, C.range v] at this
  have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, h_step_835, -⟩ := aux_sym_7774 A C s Q aux_sym_8036 hQ
  have hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.aux_sym_5829 v, C.range v] at this
  have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) - aux_sym_3844.aux_sym_6360
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.matrixEnnrealNnrealDef_3 ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := ne_of_matrix_lem h_step_48409 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))
      (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := norm_ennreal_le_lem h_step_28962 h_step_48274 aux_sym_5794 C ℓ s Q (j + 1) (a ℓ)
        ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (aux_sym_8282 ℓ)
    rw [← (h_step_835 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_step_835 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (aux_decl_476 C s Q).aux_sym_181) * (R - (z v).aux_sym_181) - aux_sym_2804
      (aux_decl_476 C s Q).aux_sym_2728 * aux_sym_2804 (z v).aux_sym_2728 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) - aux_sym_3844.aux_sym_6360
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_step_44915 A (aux_decl_476 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (aux_sym_5417 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) - aux_sym_3844.aux_sym_6360
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.matrixEnnrealNnrealDef_3 ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (aux_sym_5417 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [AuxStruct6.dim]
  ring

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 NumberField

variable {A : AuxStruct6} {ℓ : Nat.Primes}

private def matrixDef_359 (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (i : ℕ) : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.aux_sym_68 ℓ).T.o

private theorem le_of_matrix_lem_63 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4)
    {S S' : (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem aux_le_lem_3776 (S : A.M.Sub Unit) : A.B.aux_sym_2528 ℓ S ≤ (A.aux_sym_68 ℓ).T.o := by
  rw [A.B.fld_2772, ← (A.aux_sym_68 ℓ).aux_eq_lem_9487]
  exact (A.aux_sym_68 ℓ).aux_sym_2528.mono le_top

private theorem aux_lem_31078 (b c : A.AuxStruct4) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem matrix_eq_lem_13 (c : A.AuxStruct4) :
    aux_sym_137 (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [aux_sym_137]

private theorem aux_le_lem_3428 (c : A.AuxStruct4) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.aux_sym_2528 ℓ S) ≤ A.B.aux_sym_2528 ℓ S := by
  refine (A.B.matrix_fld_13 ℓ _ S).trans ((A.B.aux_sym_2528 ℓ).mono ?_)
  rw [matrix_eq_lem_13]
  exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ S).trans_eq (AuxStruct26.Sub.aux_lem_78 S)

private theorem aux_le_lem_8028 (c : A.AuxStruct4) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.aux_sym_68 ℓ).T.o ≤
    (A.aux_sym_68 ℓ).T.o := by
  have h := aux_le_lem_3428 (ℓ := ℓ) c ⊤
  rwa [A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_9487] at h

private theorem aux_le_lem_4603 (a : A.AuxStruct4) {i j : ℕ} (h : i ≤ j) : matrixDef_359 A ℓ a j ≤
    matrixDef_359 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [matrixDef_359, matrixDef_359, pow_add, ← aux_lem_31078, A.B.op_mul]
  exact le_of_matrix_lem_63 _ (aux_le_lem_8028 _)

private theorem aux_le_lem_2658 (a : A.AuxStruct4) {Z : ℕ → A.M.Sub Unit} (aux_sym_5944 : Monotone Z) {i r : ℕ} (hi : i < r) :
    matrixFinsetDef_7 A ℓ a Z r ≤ A.B.aux_sym_2528 ℓ (Z i) ⊔ matrixDef_359 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (aux_le_lem_4603 a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((aux_le_lem_3428 _ _).trans ((A.B.aux_sym_2528 ℓ).mono (aux_sym_5944 hj)))
  · exact le_sup_of_le_right ((le_of_matrix_lem_63 _ (aux_le_lem_3776 _)).trans (aux_le_lem_4603 a hj))

private theorem norm_eq_lem_144 (a : A.AuxStruct4) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem norm_ennreal_lem (a : A.AuxStruct4) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ S ⊓ matrixDef_359 A ℓ a i) (matrixDef_359 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * aux_sym_3844.aux_sym_6360 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * aux_sym_3844.aux_sym_6360 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455))
      (aux_sym_3844.aux_le_lem_9167 S)
  have scalar : ∀ n : ℕ, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ S) (matrixDef_359 A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [matrixDef_359, A.B.fld_1415 ℓ (a ^ n) S (pow_ne_zero n ha), norm_eq_lem_144 a n]
    simp only [c, AuxStruct6.dim]
    ring_nf
  have hle : matrixDef_359 A ℓ a (i + 1) ≤ matrixDef_359 A ℓ a i :=
      aux_le_lem_4603 a (Nat.le_succ i)
  have key := (A.aux_sym_68 ℓ).T.rel_add (A := A.B.aux_sym_2528 ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.aux_sym_2528 ℓ S ⊓ matrixDef_359 A ℓ a i ⊓ matrixDef_359 A ℓ a (i + 1) =
      A.B.aux_sym_2528 ℓ S ⊓ matrixDef_359 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.aux_sym_68 ℓ).T.fld_2898, (A.aux_sym_68 ℓ).T.fld_2898, ← e, (A.aux_sym_68 ℓ).T.fld_2898, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem norm_ennreal_le_lem_5 (a : A.AuxStruct4) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0) ≤
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U ⊓ matrixDef_359 A ℓ a i)
        (A.B.aux_sym_2528 ℓ (Z i) ⊔ matrixDef_359 A ℓ a (i + 1)) := by
  set P := A.B.aux_sym_2528 ℓ U ⊓ matrixDef_359 A ℓ a i
  set Y := A.B.aux_sym_2528 ℓ (Z i)
  set C := matrixDef_359 A ℓ a (i + 1)
  have aux_sym_6589 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455)
  have hC : C ≤ matrixDef_359 A ℓ a i := aux_le_lem_4603 a (Nat.le_succ i)
  have aux_sym_9805 := (A.aux_sym_68 ℓ).T.aux_le_lem_7259 P (Y ⊓ matrixDef_359 A ℓ a i ⊔ C) C
  rw [(A.aux_sym_68 ℓ).T.aux_eq_lem_15046, norm_ennreal_lem a ha U i, norm_ennreal_lem a ha (Z i) i] at aux_sym_9805
  have aux_sym_3024 : Y ⊓ matrixDef_359 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ matrixDef_359 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.aux_sym_68 ℓ).T.rel P (Y ⊓ matrixDef_359 A ℓ a i ⊔ C) = (A.aux_sym_68 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.aux_sym_68 ℓ).T.aux_eq_lem_146 ?_
    rw [aux_sym_3024, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ matrixDef_359 A ℓ a i)]
  rw [hP] at aux_sym_9805
  refine le_trans ?_ (tsub_le_iff_right.2 aux_sym_9805)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg aux_sym_6589 (aux_sym_3844.aux_le_lem_9167 _))]
  rcases le_total (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem aux_lem_19477 : normEnnrealFinsetDef := by
  intro A ℓ a Z r U ha aux_sym_5944
  set X := matrixFinsetDef_7 A ℓ a Z r
  set V := A.B.aux_sym_2528 ℓ U
  set W : ℕ → (A.aux_sym_68 ℓ).T.toAuxStruct26.Sub Unit := fun i => V ⊓ (X ⊔ matrixDef_359 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (aux_le_lem_4603 a h) _)
  have chain : ∀ n, (A.aux_sym_68 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.aux_sym_68 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.aux_sym_68 ℓ).T.aux_sym_7315 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.aux_sym_68 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (Z i)) 0) ≤
      (A.aux_sym_68 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ matrixDef_359 A ℓ a (i + 1) ≤ X ⊔ matrixDef_359 A ℓ a i :=
      sup_le_sup_left (aux_le_lem_4603 a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ matrixDef_359 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.aux_sym_68 ℓ).T.fld_2898]
    refine (norm_ennreal_le_lem_5 a ha Z i U).trans ((A.aux_sym_68 ℓ).T.aux_lem_178 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (aux_le_lem_2658 a aux_sym_5944 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : matrixDef_359 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.aux_sym_68 ℓ).T.rel (W 0) (W r) = (A.aux_sym_68 ℓ).T.rel (W 0) X := by
    refine (A.aux_sym_68 ℓ).T.aux_eq_lem_146 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have aux_sym_6589 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg aux_sym_6589 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.aux_sym_68 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.aux_sym_68 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.aux_sym_68 ℓ).T.aux_le_lem_5168 inf_le_left X

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5535
variable {A : AuxStruct6}

theorem log_le_lem_576 {s : A.AuxStruct4} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    aux_sym_2211 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have aux_sym_7731 : house ((Q : A.AuxStruct4) : A.F) = Q := by
    rw [show ((Q : A.AuxStruct4) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1) () i : A.AuxStruct4) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [aux_sym_10033.aux_sym_8762, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.AuxStruct4) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.AuxStruct4) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [aux_sym_7731, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [aux_sym_2211, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_step_8187) key)

theorem aux_lem_13661 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.AuxStruct4) (b : Matrix κ ι A.AuxStruct4) :
    aux_sym_137 (a * b) = aux_sym_137 a * aux_sym_137 b :=
  Matrix.map_mul

theorem eq_of_matrix_lem_939 {ι κ : Type} (t : Matrix κ ι ℤ) : aux_sym_137 (aux_sym_9362 A.AuxStruct4 t) = aux_sym_9362 A.F t := by
  ext k i
  simp [aux_sym_9362, aux_sym_137]

theorem aux_lem_18182 (e : ℕ) : aux_sym_10033.aux_sym_8762 ((0 : A.AuxStruct4), (1 : A.AuxStruct4)) e =
    aux_sym_9362 A.AuxStruct4 (aux_sym_10033.aux_sym_8762 ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [aux_sym_10033.aux_sym_8762, aux_sym_9362]

theorem aux_le_lem_2191 (aux_sym_4717 : matrixDef_96) (h_step_43446 : AuxNs4581 A) {q : Nat.Primes} {n : A.X q}
    (h_step_20424 : A.B.aux_decl_355 q n) {s : A.AuxStruct4} {Q j : ℕ} (hc : IsCoprime s (Q : A.AuxStruct4))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.matrixEnnrealNnrealDef_3 q (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) S ≠ ∞) :
    A.B.aux_sym_7820 q S n ≤ A.B.aux_sym_7820 q (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.aux_sym_7820 q (S.map (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.matrixEnnrealNnrealDef_3 q (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := aux_sym_4717 A.AuxStruct4 s Q hc
  obtain ⟨hinv, aux_sym_398, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := aux_sym_10033.aux_sym_8762 ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (aux_sym_137 (m (j + 1)))
  have ht' : t = aux_sym_9362 A.AuxStruct4 e₀ * m (j + 1) := by rw [aux_sym_398, aux_lem_18182]
  have h_step_16375 : aux_sym_137 t = aux_sym_9362 A.F e₀ * aux_sym_137 (m (j + 1)) := by
    rw [ht', aux_lem_13661, eq_of_matrix_lem_939]
  have himage : (S.map (aux_sym_137 t) : A.M.Sub Unit) = S₁.map (aux_sym_9362 A.F e₀) := by
    rw [h_step_16375, AuxStruct26.Sub.aux_eq_lem_195]
  have h_step_49839 : (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : A.M.Sub Unit)).map (aux_sym_137 (m (j + 1))) =
      S₁ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [h_step_16375, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_378]
  have hS := h_step_43446.1.fld_1968 q (m (j + 1)) (m' (j + 1)) S n hinv h_step_20424
  have hK := h_step_43446.1.fld_1968 q (m (j + 1)) (m' (j + 1))
      (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : A.M.Sub Unit)) n
    hinv h_step_20424
  rw [h_step_49839] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.aux_sym_2528 q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.fld_2772, (A.aux_sym_68 q).aux_eq_lem_7196]
  have h_step_30392 : A.B.aux_sym_2528 q (S₁ ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.aux_sym_2528 q S₁ ⊓ AuxStruct26.Sub.aux_sym_254 e₀ ⊥ := by
    rw [A.B.aux_sym_4424, hbot]
  have hle : (A.B.aux_sym_2528 q S₁).map e₀ ≤ A.B.aux_sym_2528 q (S₁.map (aux_sym_9362 A.F e₀)) := by
    have h := A.B.matrix_fld_13 q (aux_sym_9362 A.AuxStruct4 e₀) S₁
    rwa [A.B.matrix_fld_17, eq_of_matrix_lem_939] at h
  have aux_sym_9255 : A.B.op q t (A.B.aux_sym_2528 q S) ≤ (A.B.aux_sym_2528 q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrix_fld_17]
    exact AuxStruct26.Sub.aux_lem_91 _ (A.B.matrix_fld_13 q _ S)
  have hrel : (A.aux_sym_68 q).T.rel (A.B.aux_sym_2528 q (S₁.map (aux_sym_9362 A.F e₀))) ((A.B.aux_sym_2528 q S₁).map e₀) ≤
      A.B.matrixEnnrealNnrealDef_3 q t S := by
    rw [AuxNs4244.matrixEnnrealNnrealDef_3, himage]
    exact AuxNs2399.aux_le_lem_9646 _ _ aux_sym_9255
  have h_step_7688 := aux_sym_223.le_of_matrix_lem_123 e₀ (A.B.fld_288 q S₁).1 (h_step_30392 ▸ (A.B.fld_288 q _).1)
    (A.B.fld_288 q (S₁.map (aux_sym_9362 A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [AuxNs4244.aux_sym_7820]
  rw [h_step_30392]
  linarith [ENNReal.toReal_mono hfin hrel]

end AuxNs5535

open AuxNs5535 in
theorem aux_lem_22435 : AuxNs5535 := by
  intro aux_sym_4717 A q n s Q j S 𝔓 h_step_43446 h_step_20424 hQ hc hs h_step_33896 hq t
  obtain ⟨aux_sym_8036, hvol⟩ := h_step_43446.2 t S (j * Real.log Q) (insert q 𝔓) h_step_33896
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => log_le_lem_576 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := aux_le_lem_2191 aux_sym_4717 h_step_43446 h_step_20424 hc S (aux_sym_8036 q)
  have hlg : aux_sym_3844.aux_sym_6360 (S.map (aux_sym_137 t) : A.M.Sub Unit) ≤ 1 := by
    have h := aux_sym_3844.aux_sym_4351.monotone (le_top : (S.map (aux_sym_137 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [aux_sym_3844.aux_eq_lem_930, Fintype.card_unit, Nat.cast_one, one_mul, A.aux_sym_127] at h
  have h_step_19785 : 0 ≤ numberFieldFinrankLogDef_17 A.F := by unfold numberFieldFinrankLogDef_17; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_step_19785 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [auxDef_9464, numberFieldFinrankLogDef_81]
  push_cast at hvol ⊢
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
