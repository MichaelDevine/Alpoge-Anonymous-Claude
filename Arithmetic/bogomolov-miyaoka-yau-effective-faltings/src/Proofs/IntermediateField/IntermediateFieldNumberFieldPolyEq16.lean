import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly33
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly41

noncomputable section
namespace aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

private theorem aux_eq_lem_9584 : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem aux_eq_zero_lem_712 : coeffSumDef_2 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [coeffSumDef_2]

private theorem aux_eq_lem_4217 (P : (𝓞 K)[X][X]) : coeffSumDef_2 (-P) = coeffSumDef_2 P := by
  simp [coeffSumDef_2, house]

private theorem aux_le_lem_8068 : coeffSumDef_2 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using aux_le_lem_3822 (1 : (𝓞 K)[X][X]) 0

private theorem aux_le_lem_9482 (k : ℕ) : coeffSumDef_2 ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : coeffSumDef_2 (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [coeffSumDef_2, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [aux_eq_lem_9584]
  refine (aux_le_lem_3822 X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem coeff_le_lem_13 (P : (𝓞 K)[X][X]) (i : ℕ) : coeffSumDef_2 (C (P.coeff i)) ≤ coeffSumDef_2 P := by
  rw [coeff_sum_eq_lem_5]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using aux_le_lem_2046 P

private theorem aux_le_lem_5797 (P Q : (𝓞 K)[X][X]) : coeffSumDef_2 (P - Q) ≤ coeffSumDef_2 P + coeffSumDef_2 Q := by
  rw [sub_eq_add_neg, ← aux_eq_lem_4217 Q]
  exact aux_le_lem_2549 P (-Q)

private theorem prod_le_of_finset_lem_20 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    coeffSumDef_2 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, coeffSumDef_2 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_le_lem_8068
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (aux_le_lem_5221 _ _).trans (mul_le_mul_of_nonneg_left ih (aux_le_lem_2046 _))

private theorem poly_le_lem_67 {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    coeffSumDef_2 (P %ₘ g) ≤ coeffSumDef_2 P * (1 + coeffSumDef_2 g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + coeffSumDef_2 g := le_add_of_nonneg_right (aux_le_lem_2046 g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (aux_le_lem_2046 P) (one_le_pow₀ h1)
    have h_step_12339 : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have aux_sym_3024 : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have h_step_4604 : coeffSumDef_2 Q ≤ coeffSumDef_2 P * (1 + coeffSumDef_2 g) := by
      have h_step_24761 : coeffSumDef_2 T ≤ coeffSumDef_2 P * coeffSumDef_2 g := by
        refine (aux_le_lem_5221 _ _).trans (mul_le_mul_of_nonneg_right ?_ (aux_le_lem_2046 g))
        refine (aux_le_lem_5221 _ _).trans ?_
        calc coeffSumDef_2 (C P.leadingCoeff) * coeffSumDef_2 (X ^ (P.natDegree - g.natDegree))
            ≤ coeffSumDef_2 P * 1 := mul_le_mul (coeff_le_lem_13 P _) (aux_le_lem_9482 _)
              (aux_le_lem_2046 _) (aux_le_lem_2046 _)
          _ = coeffSumDef_2 P := mul_one _
      calc coeffSumDef_2 Q ≤ coeffSumDef_2 P + coeffSumDef_2 T := aux_le_lem_5797 P T
        _ ≤ coeffSumDef_2 P + coeffSumDef_2 P * coeffSumDef_2 g := by linarith
        _ = coeffSumDef_2 P * (1 + coeffSumDef_2 g) := by ring
    by_cases h_step_17208 : Q = 0
    · rw [aux_sym_3024, h_step_17208, zero_modByMonic, aux_eq_zero_lem_712]
      exact mul_nonneg (aux_le_lem_2046 P) (pow_nonneg (zero_le_one.trans h1) _)
    have h_step_14708 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have aux_sym_4786 : T ≠ 0 := mul_ne_zero (by simpa using h_step_14708) hg.ne_zero
    have h_step_54371 : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using h_step_14708) hg.ne_zero, natDegree_C_mul_X_pow _ _ h_step_14708]
      omega
    have h_step_18796 : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have h_step_56087 : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree h_step_17208 (degree_sub_lt_left ?_ hP0 h_step_18796.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree aux_sym_4786, h_step_54371]
    rw [aux_sym_3024]
    calc coeffSumDef_2 (Q %ₘ g) ≤ coeffSumDef_2 Q * (1 + coeffSumDef_2 g) ^ Q.natDegree := ih _ h_step_56087 Q rfl
      _ ≤ coeffSumDef_2 P * (1 + coeffSumDef_2 g) * (1 + coeffSumDef_2 g) ^ (n - 1) :=
        mul_le_mul h_step_4604 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (aux_le_lem_2046 P) (zero_le_one.trans h1))
      _ = coeffSumDef_2 P * (1 + coeffSumDef_2 g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega


private theorem coeff_of_poly_lem_8 {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) (A : R[X])
    (i j : Fin (AdjoinRoot.powerBasis' hg).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) i j =
      ((A * X ^ (j : ℕ)) %ₘ g).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  simp only [AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])

private theorem exp_le_lem_64 {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤ Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem aux_lem_33159 {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem log_coeff_le_lem {δ m : ℕ} {Λ L : ℝ} (M : AuxNs400 K δ Λ) (A : (𝓞 K)[X][X])
    (hA : AuxNs302 A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((polyDef_107 M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := coeffSumDef_2 M.g with h_step_41540
  set E := coeffSumDef_2 A * (1 + H) ^ (m + N) with hE
  have h_step_8519 : 0 ≤ H := aux_le_lem_2046 M.g
  have h_step_21721 : 1 ≤ 1 + H := le_add_of_nonneg_right h_step_8519
  have h_step_4308 : 0 ≤ E := mul_nonneg (aux_le_lem_2046 A) (pow_nonneg (zero_le_one.trans h_step_21721) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis (AdjoinRoot.mk M.g A) with h_step_19576
  have hentry : ∀ i l, coeffSumDef_2 (C (Mat i l)) ≤ E := by
    intro i l
    rw [h_step_19576, coeff_of_poly_lem_8]
    refine (coeff_le_lem_13 _ _).trans ((poly_le_lem_67 M.monic _).trans ?_)
    have aux_sym_8921 : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ h_step_21721 aux_sym_8921) (pow_nonneg (zero_le_one.trans h_step_21721) _)
      (aux_le_lem_2046 A)
    calc coeffSumDef_2 (A * X ^ (l : ℕ)) ≤ coeffSumDef_2 A * 1 :=
          (aux_le_lem_5221 _ _).trans (mul_le_mul_of_nonneg_left (aux_le_lem_9482 _) (aux_le_lem_2046 A))
      _ = coeffSumDef_2 A := mul_one _
  have hchar : ∀ i l, coeffSumDef_2 (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (aux_le_lem_5797 _ _).trans (add_le_add ?_ (hentry i l))
    by_cases aux_sym_5033 : i = l
    · simpa [aux_sym_5033] using aux_le_lem_9482 (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ aux_sym_5033, aux_eq_zero_lem_712]
  have aux_sym_6395 : coeffSumDef_2 (polyDef_107 M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [polyDef_107, ← h_step_19576, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive coeffSumDef_2 aux_eq_zero_lem_712.le aux_le_lem_2549 _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have aux_sym_8200 : coeffSumDef_2 (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (prod_le_of_finset_lem_20 _ _).trans ?_
              calc ∏ i, coeffSumDef_2 (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => aux_le_lem_2046 _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using aux_sym_8200
            · simpa [hs, Units.smul_def, aux_eq_lem_4217] using aux_sym_8200
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have h_step_20267 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by linarith [Real.add_one_le_exp x]
  have h_step_789 : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := exp_le_lem_158 M.sized.1
    push_cast at hs
    have h_step_32201 : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have aux_sym_1538 : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (h_step_20267 _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 aux_sym_1538 (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_step_590 : coeffSumDef_2 A ≤ Real.exp (2 * m + L) := by
    calc coeffSumDef_2 A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast exp_le_lem_158 hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact h_step_20267 _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have h_step_34600 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact exp_le_lem_64 (by positivity) h_step_789
  have h_step_31067 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine exp_le_lem_64 (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul h_step_590 (pow_le_pow_left₀ (zero_le_one.trans h_step_21721) h_step_34600 _)
            (pow_nonneg (zero_le_one.trans h_step_21721) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_step_34820 : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity) (by linarith [h_step_20267 N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have h_step_44274 : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul h_step_34820 (pow_le_pow_left₀ (by positivity) h_step_31067 N) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (aux_lem_33159 (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((coeff_le_lem_19 _ j k).trans (aux_sym_6395.trans h_step_44274))

end aux_sym_5167.AuxNs5932
