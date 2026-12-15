import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.AbelianHeights.PolynomialRingsNs188AbsAbelianHeightsEq
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.PolynomialRings.GPolynomialRingsNs612

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs188

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

def suppCoeffSumDef_2 (P : Polynomial MvpolyPolyStruct20) : ℕ := ∑ i ∈ P.support, mvpolyPolySuppDef_6 (P.coeff i)

theorem mvpoly_poly_supp_eq_zero_lem : mvpolyPolySuppDef_6 (0 : MvpolyPolyStruct20) = 0 := by simp [mvpolyPolySuppDef_6]

theorem coeff_sum_mem_of_poly_supp_lem (P : Polynomial MvpolyPolyStruct20) (S : Finset ℕ) (h : P.support ⊆ S) :
    suppCoeffSumDef_2 P = ∑ i ∈ S, mvpolyPolySuppDef_6 (P.coeff i) := by
  unfold suppCoeffSumDef_2
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, mvpoly_poly_supp_eq_zero_lem]

theorem polynomial_rings_le_of_mvpoly_poly_lem_184 (a b : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (a + b) ≤ mvpolyPolySuppDef_6 a + mvpolyPolySuppDef_6 b := by
  have := (tot_deg_eq_lem_16 (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem poly_le_lem_24 (a b : MvpolyPolyStruct20) : mvpolyPolySuppDef_6 (a * b) ≤ mvpolyPolySuppDef_6 a * mvpolyPolySuppDef_6 b := (tot_deg_eq_lem_26 _ a b).1

theorem poly_supp_coeff_le_lem_2 (P Q : Polynomial MvpolyPolyStruct20) : suppCoeffSumDef_2 (P + Q) ≤ suppCoeffSumDef_2 P + suppCoeffSumDef_2 Q := by
  classical
  rw [coeff_sum_mem_of_poly_supp_lem (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    coeff_sum_mem_of_poly_supp_lem P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_poly_supp_lem Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact polynomial_rings_le_of_mvpoly_poly_lem_184 _ _

theorem sum_le_of_poly_lem_4 {ι : Type*} (s : Finset ι) (f : ι → Polynomial MvpolyPolyStruct20) :
    suppCoeffSumDef_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, suppCoeffSumDef_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [suppCoeffSumDef_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (poly_supp_coeff_le_lem_2 _ _).trans (Nat.add_le_add_left ih _)

theorem poly_supp_le_lem_4 (n : ℕ) (a : MvpolyPolyStruct20) : suppCoeffSumDef_2 (Polynomial.monomial n a) ≤ mvpolyPolySuppDef_6 a := by
  classical
  rw [coeff_sum_mem_of_poly_supp_lem _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem poly_supp_coeff_le_lem_8 (P Q : Polynomial MvpolyPolyStruct20) : suppCoeffSumDef_2 (P * Q) ≤ suppCoeffSumDef_2 P * suppCoeffSumDef_2 Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, suppCoeffSumDef_2 (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        sum_le_of_poly_lem_4 _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, mvpolyPolySuppDef_6 (P.coeff i) * mvpolyPolySuppDef_6 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (sum_le_of_poly_lem_4 _ _).trans (Finset.sum_le_sum fun j _ =>
            (poly_supp_le_lem_4 _ _).trans (poly_le_lem_24 _ _))
    _ = suppCoeffSumDef_2 P * suppCoeffSumDef_2 Q := by rw [suppCoeffSumDef_2, suppCoeffSumDef_2, Finset.sum_mul_sum]

theorem poly_le_lem_46 : mvpolyPolySuppDef_6 (1 : MvpolyPolyStruct20) = 1 := by simp [mvpolyPolySuppDef_6]

theorem poly_le_lem_10 (a : MvpolyPolyStruct20) : suppCoeffSumDef_2 (Polynomial.C a) ≤ mvpolyPolySuppDef_6 a := by
  rw [← Polynomial.monomial_zero_left]; exact poly_supp_le_lem_4 _ _

theorem poly_le_lem_56 : suppCoeffSumDef_2 (Polynomial.X : Polynomial MvpolyPolyStruct20) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (poly_supp_le_lem_4 _ _).trans poly_le_lem_46.le

theorem poly_coeff_tot_deg_le_lem_2 (P : Polynomial MvpolyPolyStruct20) (i : ℕ) : suppCoeffSumDef_2 (P ^ i) ≤ suppCoeffSumDef_2 P ^ i := by
  induction i with
  | zero => simpa using (poly_le_lem_10 1).trans poly_le_lem_46.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (poly_supp_coeff_le_lem_8 _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem polynomial_rings_le_of_poly_coeff_lem_4 (f : MvpolyPolyStruct20 →+* MvpolyPolyStruct20) (P : Polynomial MvpolyPolyStruct20) (d Mf : ℕ)
    (hf : ∀ a : MvpolyPolyStruct20, a.totalDegree ≤ d → mvpolyPolySuppDef_6 (f a) ≤ mvpolyPolySuppDef_6 a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : suppCoeffSumDef_2 (P.map f) ≤ suppCoeffSumDef_2 P * Mf := by
  rw [coeff_sum_mem_of_poly_supp_lem _ P.support (Polynomial.support_map_subset f P), suppCoeffSumDef_2, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def ArtinGaloisJoinNs (P : Polynomial MvpolyPolyStruct20) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem polynomial_rings_prop_of_poly_lem_4 {P : Polynomial MvpolyPolyStruct20} {a b a' b' : ℕ} (h : ArtinGaloisJoinNs P a b) (ha : a ≤ a') (hb : b ≤ b') :
    ArtinGaloisJoinNs P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem poly_coeff_tot_deg_eq_lem {P Q : Polynomial MvpolyPolyStruct20} {a b : ℕ} (hP : ArtinGaloisJoinNs P a b) (hQ : ArtinGaloisJoinNs Q a b) : ArtinGaloisJoinNs (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem poly_sum_mem_lem_6 (a b : ℕ) : ArtinGaloisJoinNs 0 a b := fun n => by simp

theorem sum_mem_of_poly_lem_2 {ι : Type*} (s : Finset ι) (f : ι → Polynomial MvpolyPolyStruct20) {a b : ℕ}
    (h : ∀ i ∈ s, ArtinGaloisJoinNs (f i) a b) : ArtinGaloisJoinNs (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_sum_mem_lem_6 a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact poly_coeff_tot_deg_eq_lem (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polynomial_rings_prop_of_poly_lem_16 {P Q : Polynomial MvpolyPolyStruct20} {a a' b : ℕ} (hP : ArtinGaloisJoinNs P a b) (hQ : ArtinGaloisJoinNs Q a' b) :
    ArtinGaloisJoinNs (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem poly_coeff_tot_deg_le_lem (p : MvpolyPolyStruct20) (a b : ℕ) (h : p.totalDegree ≤ a) : ArtinGaloisJoinNs (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem poly_prop_of_tot_deg_lem (p : MvpolyPolyStruct20) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    ArtinGaloisJoinNs (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem poly_coeff_lt_lem_4 (b : ℕ) : ArtinGaloisJoinNs (Polynomial.X : Polynomial MvpolyPolyStruct20) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem poly_eq_lem_26 (a b : ℕ) : ArtinGaloisJoinNs (1 : Polynomial MvpolyPolyStruct20) a b := by
  simpa using poly_coeff_tot_deg_le_lem 1 a b (by simp)

theorem poly_coeff_abs_eq_zero_lem {P : Polynomial MvpolyPolyStruct20} {a b : ℕ} (h : ArtinGaloisJoinNs P a b) (i : ℕ) : ArtinGaloisJoinNs (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using poly_eq_lem_26 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_prop_of_poly_lem_16 ih h

theorem polynomial_rings_prop_of_poly_coeff_lem_6 {P : Polynomial MvpolyPolyStruct20} {a b : ℕ} (h : ArtinGaloisJoinNs P a b) (h0 : P.coeff 0 = 0) :
    ArtinGaloisJoinNs P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem polynomial_rings_prop_of_poly_tot_deg_lem (f : MvpolyPolyStruct20 →+* MvpolyPolyStruct20) {P : Polynomial MvpolyPolyStruct20} {a b : ℕ}
    (hf : ∀ p : MvpolyPolyStruct20, (f p).totalDegree ≤ p.totalDegree) (h : ArtinGaloisJoinNs P a b) : ArtinGaloisJoinNs (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem mvpoly_poly_le_lem_128 (a : ℤ) : mvpolyPolySuppDef_6 (C a : MvpolyPolyStruct20) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, mvpolyPolySuppDef_6]
  · rw [MvPolynomial.C_apply, mvpolyPolySuppDef_6, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem mvpoly_poly_eq_lem_330 (i : Fin 10) : mvpolyPolySuppDef_6 (X i : MvpolyPolyStruct20) = 1 := by
  classical
  simp [mvpolyPolySuppDef_6, MvPolynomial.support_X]

theorem tot_deg_le_lem_154 (b : Y) : (abelianHeightsDef_386 b).totalDegree ≤ b.totalDegree ∧ mvpolyPolySuppDef_6 (abelianHeightsDef_386 b) ≤ mvpolyPolySuppDef_6 b := by
  have h := supp_coeff_sum_mem_lem_48 (Fin 5) (Fin 10) b mvpolyPolyDef_290
  refine ⟨h.2 fun i => by simp [mvpolyPolyDef_290], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [mvpolyPolyDef_290, mvpoly_poly_eq_lem_330]
  simpa [abelianHeightsDef_386] using this

theorem tot_deg_le_lem_120 (j : ℕ) (i : Fin 5) : (abelianHeightsDef_386 ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    mvpolyPolySuppDef_6 (abelianHeightsDef_386 ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := abs_eq_lem_908 j i
  have h2 := tot_deg_le_lem_154 ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem tot_deg_le_lem_118 (n : ℕ) (p : MvpolyPolyStruct20) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem tot_deg_eq_lem_28 (μ T c : ℕ) : ArtinGaloisJoinNs (polySumDef_6 μ T c) (2 * μ + 3) 2 := by
  unfold polySumDef_6
  refine poly_coeff_tot_deg_eq_lem (poly_coeff_tot_deg_le_lem _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (sum_mem_of_poly_lem_2 _ _ fun i _ => sum_mem_of_poly_lem_2 _ _ fun j hj => ?_)
  refine poly_prop_of_tot_deg_lem _ _ _ _ ((tot_deg_le_lem_118 _ _).trans ((tot_deg_le_lem_120 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem tot_deg_eq_lem_32 (μ T c : ℕ) : ArtinGaloisJoinNs (polySumDef_6 μ T c) (2 * T) 0 := by
  unfold polySumDef_6
  refine poly_coeff_tot_deg_eq_lem (poly_coeff_tot_deg_le_lem _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (sum_mem_of_poly_lem_2 _ _ fun i _ => sum_mem_of_poly_lem_2 _ _ fun j hj => ?_)
  refine poly_prop_of_tot_deg_lem _ _ _ _ ((tot_deg_le_lem_118 _ _).trans ((tot_deg_le_lem_120 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem poly_le_lem_58 (p : MvpolyPolyStruct20) (m : ℕ) : suppCoeffSumDef_2 (Polynomial.C p * Polynomial.X ^ m) ≤ mvpolyPolySuppDef_6 p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact poly_supp_le_lem_4 _ _

theorem polynomial_rings_le_lem_308 (μ T c : ℕ) :
    suppCoeffSumDef_2 (polySumDef_6 μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold polySumDef_6
  set AbelianHeightsNs314 := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : mvpolyPolySuppDef_6 (C ((μ.factorial * T.factorial : ℕ) : ℤ) : MvpolyPolyStruct20) ≤ AbelianHeightsNs314 := by
    refine (mvpoly_poly_le_lem_128 _).trans ?_
    simp only [Int.natAbs_natCast, AbelianHeightsNs314]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have h_abs_hyp_36 : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      suppCoeffSumDef_2 (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        abelianHeightsDef_386 ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i)))) * Polynomial.X ^ (j - μ - 1)) ≤ AbelianHeightsNs314 := by
    intro i j hj
    have h_step_hyp_26426 : j < T := (Finset.mem_Ioo.1 hj).2
    refine (poly_le_lem_58 _ _).trans ((poly_le_lem_24 _ _).trans ?_)
    refine Nat.mul_le_mul ((mvpoly_poly_le_lem_128 _).trans ?_) ((tot_deg_le_lem_120 j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) h_step_hyp_26426.le
  refine (poly_supp_coeff_le_lem_2 _ _).trans ?_
  refine (Nat.add_le_add ((poly_le_lem_10 _).trans hc0) ((sum_le_of_poly_lem_4 _ _).trans (Finset.sum_le_sum fun i _ =>
    (sum_le_of_poly_lem_4 _ _).trans (Finset.sum_le_sum (h_abs_hyp_36 i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem tot_deg_le_lem_222 (p : MvpolyPolyStruct20) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem polynomial_rings_le_lem_792 (p : MvpolyPolyStruct20) (n : ℕ) : mvpolyPolySuppDef_6 (p * C ((n : ℕ) : ℤ)) ≤ mvpolyPolySuppDef_6 p * n :=
  (poly_le_lem_24 _ _).trans (Nat.mul_le_mul le_rfl ((mvpoly_poly_le_lem_128 _).trans (by simp)))

theorem poly_tot_deg_le_lem (p : MvpolyPolyStruct20) (n : ℕ) : mvpolyPolySuppDef_6 (C ((n : ℕ) : ℤ) * p) ≤ n * mvpolyPolySuppDef_6 p :=
  (poly_le_lem_24 _ _).trans (Nat.mul_le_mul ((mvpoly_poly_le_lem_128 _).trans (by simp)) le_rfl)

theorem nat_deg_prop_of_poly_coeff_lem (lam : Fin 10 → MvpolyPolyStruct20) (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20)
    (a1 b dα h_step_hyp_31182 cont_eq_lem_108 coeffDef_30 : ℕ)
    (hX : ArtinGaloisJoinNs (Polynomial.X * (polySumDef_6 μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ h_step_hyp_31182) (hN : ArtinGaloisJoinNs N cont_eq_lem_108 0)
    (hP : ∀ n, (MatrixLinearNs2128.coeff n).totalDegree ≤ coeffDef_30) :
    ArtinGaloisJoinNs (polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β') (dα + cont_eq_lem_108 + (h_step_hyp_31182 + (coeffDef_30 + MatrixLinearNs2128.natDegree * a1))) b := by
  unfold polyPolyDef_4
  refine poly_coeff_tot_deg_eq_lem (polynomial_rings_prop_of_poly_lem_4 (a' := dα + cont_eq_lem_108 + (h_step_hyp_31182 + (coeffDef_30 + MatrixLinearNs2128.natDegree * a1)))
    (polynomial_rings_prop_of_poly_lem_16 (poly_coeff_tot_deg_le_lem _ dα b ((tot_deg_le_lem_118 _ _).trans hα)) (polynomial_rings_prop_of_poly_lem_4 hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (polynomial_rings_prop_of_poly_lem_4 (a' := dα + cont_eq_lem_108 + (h_step_hyp_31182 + (coeffDef_30 + MatrixLinearNs2128.natDegree * a1)))
    (polynomial_rings_prop_of_poly_lem_16 (poly_coeff_tot_deg_le_lem _ h_step_hyp_31182 b hβ) (sum_mem_of_poly_lem_2 (a := coeffDef_30 + MatrixLinearNs2128.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ MatrixLinearNs2128.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact polynomial_rings_prop_of_poly_lem_4 (polynomial_rings_prop_of_poly_lem_16 (poly_coeff_tot_deg_le_lem _ coeffDef_30 b ((tot_deg_le_lem_222 _ _).trans (hP _))) (poly_coeff_abs_eq_zero_lem hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem coeff_nat_deg_le_of_poly_lem_34 (lam : Fin 10 → MvpolyPolyStruct20) (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20) (P : ℕ)
    (hP1 : 1 ≤ P) (h_le_hyp_14620 : suppCoeffSumDef_2 (Polynomial.X * (polySumDef_6 μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    suppCoeffSumDef_2 (polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β') ≤ (T' + μ).factorial ^ MatrixLinearNs2128.natDegree * mvpolyPolySuppDef_6 α * suppCoeffSumDef_2 N +
      mvpolyPolySuppDef_6 β' * ((∑ n ∈ Finset.range (MatrixLinearNs2128.natDegree + 1), mvpolyPolySuppDef_6 (MatrixLinearNs2128.coeff n)) *
        (T' + μ).factorial ^ MatrixLinearNs2128.natDegree * P ^ MatrixLinearNs2128.natDegree) := by
  unfold polyPolyDef_4
  set k := MatrixLinearNs2128.natDegree
  set MatrixLinearNs948 := (T' + μ).factorial
  refine (poly_supp_coeff_le_lem_2 _ _).trans (Nat.add_le_add ((poly_supp_coeff_le_lem_8 _ _).trans (Nat.mul_le_mul
    ((poly_le_lem_10 _).trans ((poly_le_lem_24 _ _).trans (Nat.mul_le_mul ((mvpoly_poly_le_lem_128 _).trans (by simp)) le_rfl)))
    le_rfl)) ((poly_supp_coeff_le_lem_8 _ _).trans (Nat.mul_le_mul (poly_le_lem_10 _) ?_)))
  refine (sum_le_of_poly_lem_4 _ _).trans ?_
  have h_supp_finite_hyp_2 : ∀ i ∈ Finset.range (k + 1), MatrixLinearNs948 ^ (k - i) ≤ MatrixLinearNs948 ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), mvpolyPolySuppDef_6 (MatrixLinearNs2128.coeff (k - i)) * MatrixLinearNs948 ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (poly_supp_coeff_le_lem_8 _ _).trans (Nat.mul_le_mul ((poly_le_lem_10 _).trans ((polynomial_rings_le_lem_792 _ _).trans
            (Nat.mul_le_mul le_rfl (h_supp_finite_hyp_2 i hi)))) ((poly_coeff_tot_deg_le_lem_2 _ _).trans ?_))
          exact (Nat.pow_le_pow_left h_le_hyp_14620 i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => mvpolyPolySuppDef_6 (MatrixLinearNs2128.coeff n)) (k + 1)

theorem poly_le_lem_44 (lam : Fin 10 → MvpolyPolyStruct20) (M : ℕ) (hM : 1 ≤ M) (val_fld_4140 : ∀ i, mvpolyPolySuppDef_6 (lam i) ≤ M)
    (μ T c : ℕ) :
    suppCoeffSumDef_2 (Polynomial.X * (polySumDef_6 μ T c).map (bind₁ lam)) ≤ suppCoeffSumDef_2 (polySumDef_6 μ T c) * M ^ (2 * T) := by
  refine (poly_supp_coeff_le_lem_8 _ _).trans ?_
  refine (Nat.mul_le_mul poly_le_lem_56 le_rfl).trans ?_
  rw [one_mul]
  refine polynomial_rings_le_of_poly_coeff_lem_4 _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using tot_deg_eq_lem_32 μ T c n)
  refine ((supp_coeff_sum_mem_lem_48 (Fin 10) (Fin 10) a lam).1 M hM val_fld_4140).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end AbelianHeightsNs446.X.PolynomialRingsNs188
