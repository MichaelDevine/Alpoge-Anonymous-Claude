import Proofs.NumberField.NumberFieldMatrixFinrank3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs5642

theorem of_prime_lem_155 {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : auxDef_10032 ℓ a b) (n : ℕ) :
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

theorem aux_sym_385 {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem ne_of_matrix_lem {A : AuxStruct6} (h_step_48409 : matrixFinrankLogDef A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.AuxStruct4) (S : A.M.Sub ι) (hS : A.B.AuxNs457 S) (ℓ : Nat.Primes) : A.B.matrixEnnrealNnrealDef_3 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := aux_sym_385 fun p i => aux_sym_2211 (t p i)
  exact (h_step_48409 t S c ∅ hS hc hle).1 ℓ

theorem matrix_le_lem_40 (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.aux_sym_68 ℓ).T.o ≤ matrixFinsetDef_7 A ℓ a Z r :=
  le_sup_right

theorem norm_ennreal_le_lem (h_step_28962 : normEnnrealFinsetDef) (h_step_48274 : matrixSumDef_8) (aux_sym_5794 : auxDef_1266) {A : AuxStruct6} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (ℓ : Nat.Primes) (s : A.AuxStruct4) (Q e : ℕ)
    (a : Fin k → A.AuxStruct4) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ auxDef_10585 ℓ (a v) (s - N v * Q))
    (aux_sym_8282 : Pairwise fun v w => auxDef_10032 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (A.B.op ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e) (A.B.aux_sym_2528 ℓ (C.E.aux_decl_973 e))) := by
  refine (Finset.sum_le_sum fun v _ => h_step_28962 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_step_48274 A ℓ k (fun v => a v ^ (2 * R)) (fun v => matrixFinsetDef_7 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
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
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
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
        max (aux_sym_3844.aux_sym_6360 ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) - aux_sym_3844.aux_sym_6360 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.matrixEnnrealNnrealDef_3 ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := ne_of_matrix_lem h_step_48409 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))
      (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := norm_ennreal_le_lem h_step_28962 h_step_48274 aux_sym_5794 C ℓ s Q (j + 1) (a ℓ) ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (aux_sym_8282 ℓ)
    rw [← (h_step_835 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.aux_sym_10455))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_step_835 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (aux_decl_476 C s Q).aux_sym_181) * (R - (z v).aux_sym_181) - aux_sym_2804 (aux_decl_476 C s Q).aux_sym_2728 * aux_sym_2804 (z v).aux_sym_2728 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) - aux_sym_3844.aux_sym_6360 ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_step_44915 A (aux_decl_476 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (aux_sym_5417 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (aux_sym_3844.aux_sym_6360 ((aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ))) - aux_sym_3844.aux_sym_6360 ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.matrixEnnrealNnrealDef_3 ℓ (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1)) (C.E.aux_decl_973 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (aux_sym_5417 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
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
