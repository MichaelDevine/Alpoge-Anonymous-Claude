import Proofs.NumberField.NumberFieldMvpolyPoly47

noncomputable section
namespace aux_sym_5167.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_8780 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem aux_eq_zero_lem_482 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem aux_le_lem_10384 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem aux_le_lem_10103 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem aux_le_lem_8415 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem aux_eq_lem_1878 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem sum_le_of_finset_lem_55 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [aux_eq_zero_lem_482]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (aux_le_lem_10103 _ _).trans (by linarith)

private theorem aux_le_lem_7290 (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, aux_eq_zero_lem_482]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (aux_le_lem_10103 _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def AuxNs2288 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((auxDef_1910 P e : 𝓞 F) : F) ≤ B

theorem AuxNs2288.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : AuxNs2288 P B) (hB : B ≤ B') : AuxNs2288 P B' :=
  fun e => (h e).trans hB

theorem AuxNs2288.aux_sym_189 {P : (𝓞 F)[X][X]} {B : ℝ} (h : AuxNs2288 P B) : 0 ≤ B :=
  (aux_le_lem_8780 _).trans (h (0, 0))

theorem AuxNs2288.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : AuxNs2288 P B) (hQ : AuxNs2288 Q C) :
    AuxNs2288 (P + Q) (B + C) := fun e => by
  unfold auxDef_1910
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (aux_le_lem_10103 _ _).trans (add_le_add (hP e) (hQ e))

theorem AuxNs2288.aux_sym_191 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : AuxNs2288 P B) : AuxNs2288 (-P) B := fun e => by
  unfold auxDef_1910
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, aux_eq_lem_1878]
  exact hP e

theorem AuxNs2288.aux_sym_60 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : AuxNs2288 P B) (hQ : AuxNs2288 Q C) :
    AuxNs2288 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.aux_sym_191

private theorem finset_sum_le_lem_21 (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem finset_sum_le_lem_80 (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem AuxNs2288.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (aux_sym_903 : AuxNs5388 A T P) (hP : AuxNs2288 P B)
    (hQ : AuxNs2288 Q C) : AuxNs2288 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.aux_sym_189
  have hC := hQ.aux_sym_189
  have h_step_12338 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (aux_le_lem_8415 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (aux_le_lem_8780 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (aux_sym_903.2 x.1) (not_le.1 hy)), zero_mul,
          aux_eq_zero_lem_482, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt aux_sym_903.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, aux_eq_zero_lem_482, if_neg hx]
      simp
  unfold auxDef_1910
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (sum_le_of_finset_lem_55 _ _).trans (Finset.sum_le_sum fun x _ => sum_le_of_finset_lem_55 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h_step_12338 x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (finset_sum_le_lem_21 i A) (finset_sum_le_lem_21 j T)
          (finset_sum_le_lem_80 j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem coeff_eq_of_poly_lem_38 {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (aux_decl_807 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [aux_decl_807, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem AuxNs2288.aux_lem_224 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (aux_sym_903 : AuxNs5388 A T P) (hP : AuxNs2288 P B) :
    AuxNs2288 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.aux_sym_189
  unfold auxDef_1910
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (aux_le_lem_7290 _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (aux_le_lem_8780 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt aux_sym_903.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, aux_eq_zero_lem_482]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem AuxNs2288.aux_decl_807 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (aux_sym_903 : AuxNs5388 A T P) (hP : AuxNs2288 P B) :
    AuxNs2288 (aux_decl_807 P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.aux_sym_189
  unfold auxDef_1910
  simp only
  rw [coeff_eq_of_poly_lem_38, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (aux_le_lem_7290 _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (aux_le_lem_8780 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (aux_sym_903.2 i) (by omega)), zero_mul,
      aux_eq_zero_lem_482]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem AuxNs5388.mono {A T A' T' : ℕ} {u : R[X][X]} (h : AuxNs5388 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    AuxNs5388 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem AuxNs5388.aux_lem_224 {A T : ℕ} {u : R[X][X]} (h : AuxNs5388 A T u) : AuxNs5388 A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem AuxNs5388.aux_decl_807 {A T : ℕ} {u : R[X][X]} (h : AuxNs5388 A T u) : AuxNs5388 A T (aux_decl_807 u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [coeff_eq_of_poly_lem_38, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [coeff_eq_of_poly_lem_38]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem poly_lem_175 (e : ℕ × ℕ) : AuxNs5388 e.1 e.2 (polyDef_174 e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [polyDef_174, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem aux_le_lem_640 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (auxDef_8103 A T k).1 ≤ A ∧ (auxDef_8103 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem coeff_sum_eq_of_mvpoly_lem_48 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    auxDef_1910 (mvpolyPolyAevalDef_18 G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [auxDef_1910, mvpolyPolyAevalDef_18, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem AuxNs6769.aux_lem_9443 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem AuxNs6769.of_mvpoly_lem_286 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : AuxNs6769 a N G) :
    AuxNs5388 N (a * N) (mvpolyPolyAevalDef_18 G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := coeff_sum_eq_of_mvpoly_lem_48 G i j
  simp only [auxDef_1910] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.aux_lem_9443 hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem aux_lem_8174 (e : ℕ × ℕ) : AuxNs2288 (polyDef_174 e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [auxDef_1910, polyDef_174, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact aux_le_lem_10384
    · rw [aux_eq_zero_lem_482]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, aux_eq_zero_lem_482]
    norm_num

theorem AuxNs6769.exp_of_mvpoly_log_lem {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : AuxNs6769 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    AuxNs2288 (mvpolyPolyAevalDef_18 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [coeff_sum_eq_of_mvpoly_lem_48]
  refine (sum_le_of_finset_lem_55 _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.aux_lem_9443 hm.1).2
    have h2 := (hG.aux_lem_9443 hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact aux_eq_zero_lem_482
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem aux_le_lem_1623 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem aux_le_lem_218 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem log_le_of_exp_lem_12 {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem aux_lem_29557 : numberFieldMvpolyLogDef_2 := by
  intro a N F _ _ aux_sym_5294 Λ hΛ hG h_step_36023
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (auxDef_5863 a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold auxDef_5863; positivity)
  have hK : (auxDef_5863 a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold auxDef_5863
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have aux_sym_903 : AuxNs5388 N (a * N) (mvpolyPolyAevalDef_18 aux_sym_5294) := hG.of_mvpoly_lem_286
  have h_step_41509 : AuxNs2288 (mvpolyPolyAevalDef_18 aux_sym_5294) (Real.exp Λ) := hG.exp_of_mvpoly_log_lem h_step_36023
  have h_step_11733 := aux_sym_903.aux_lem_224
  have hg := h_step_41509.aux_lem_224 aux_sym_903
  have h_step_50239 := aux_sym_903.aux_decl_807
  have ht := h_step_41509.aux_decl_807 aux_sym_903
  have h_step_48510 : ∀ A k, A ≤ N → AuxNs5388 N (a * N) (polyDef_174 (auxDef_8103 A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (poly_lem_175 _).mono ((aux_le_lem_640 k).1.trans hA) (aux_le_lem_640 k).2
  have aux_sym_8385 : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (auxDef_5863 a N : ℝ) * Real.exp Λ ^ 2 := aux_le_lem_218 hn hm hB hK
  have aux_sym_5024 : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (auxDef_5863 a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) aux_sym_8385
  have hR : ∀ k, AuxNs2288 (polyDef_202 (mvpolyPolyAevalDef_18 aux_sym_5294) (polyDef_174 (auxDef_8103 (N - 1) (a * N) k)))
      ((auxDef_5863 a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := aux_lem_8174 (F := F) (auxDef_8103 (N - 1) (a * N) k)
    have hk := h_step_48510 (N - 1) k (Nat.sub_le _ _)
    have h1 : AuxNs2288 (polyDef_73 (mvpolyPolyAevalDef_18 aux_sym_5294) (polyDef_174 (auxDef_8103 (N - 1) (a * N) k))) _ :=
      (AuxNs2288.mul h_step_11733 hg (hu.aux_decl_807 hk)).aux_sym_60 (AuxNs2288.mul h_step_50239 ht (hu.aux_lem_224 hk))
    have h2 : AuxNs2288 (polyDef_73 (mvpolyPolyAevalDef_18 aux_sym_5294) (derivative (mvpolyPolyAevalDef_18 aux_sym_5294))) _ :=
      (AuxNs2288.mul h_step_11733 hg (hg.aux_decl_807 h_step_11733)).aux_sym_60 (AuxNs2288.mul h_step_50239 ht (hg.aux_lem_224 h_step_11733))
    exact ((AuxNs2288.mul h_step_11733 hg h1).aux_sym_60 (AuxNs2288.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (aux_le_lem_1623 hn hm hK))
  refine ⟨fun o c => log_le_of_exp_lem_12 hK1 hΛ ?_, fun o c => log_le_of_exp_lem_12 hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left aux_sym_1945 =>
      simp only [polyMatrixDef_4, Fin.addCases_left]
      exact hR aux_sym_1945 _
    | right aux_sym_4323 =>
      simp only [polyMatrixDef_4, Fin.addCases_right]
      exact (AuxNs2288.mul aux_sym_903 h_step_41509 (aux_lem_8174 _)).aux_sym_191.mono
        ((le_of_eq (by ring)).trans (aux_sym_5024 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left aux_sym_822 =>
      simp only [polyMatrixDef_6, Fin.addCases_left]
      exact (AuxNs2288.mul (h_step_48510 (N - 1) aux_sym_822 (Nat.sub_le _ _)) (aux_lem_8174 _) h_step_41509).mono
        ((le_of_eq (by ring)).trans (aux_sym_5024 1 zero_le_one (by linarith))) _
    | right aux_sym_1371 =>
      simp only [polyMatrixDef_6, Fin.addCases_right]
      exact (AuxNs2288.mul (h_step_48510 (N - 1) aux_sym_1371 (Nat.sub_le _ _)) (aux_lem_8174 _) hg).mono
        ((le_of_eq (by ring)).trans (aux_sym_5024 N hn hnn)) _

end aux_sym_5167.D
