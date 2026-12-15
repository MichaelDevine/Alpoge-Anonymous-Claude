import Proofs.ArtinGalois.KComplexAnalytic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {E : IntermediateField ℚ ArtinGaloisStruct462}
def mvpolyPolyDef_1420 (E : IntermediateField ℚ ArtinGaloisStruct462) (ι : Type) : Subring (MvPolynomial ι ArtinGaloisStruct462) where
  carrier := {A | ArtinGaloisNs2824 E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem coeff_mem_lem_96 {c : ArtinGaloisStruct462} (h : c ∈ E) : C c ∈ mvpolyPolyDef_1420 E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem mvpoly_poly_coeff_mem_lem_22 (i : ι) : X i ∈ mvpolyPolyDef_1420 E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem artin_galois_prop_of_mvpoly_poly_lem_28 {u : ι → MvPolynomial κ ArtinGaloisStruct462} {q : MvPolynomial ι ArtinGaloisStruct462} (h : ArtinGaloisNs2824 E q) (k : ∀ i, ArtinGaloisNs2824 E (u i)) :
    ArtinGaloisNs2824 E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := mvpolyPolyDef_1420 E κ) fun m _ => mul_mem (coeff_mem_lem_96 (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem mvpoly_poly_supp_le_lem_8 {q : MvPolynomial ι ArtinGaloisStruct462} (h : ArtinGaloisNs2824 E q) {a : ι → ArtinGaloisStruct462} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem supp_tot_deg_le_of_mvpoly_poly_lem {u : ι → MvPolynomial κ ArtinGaloisStruct462} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : ArtinGaloisStruct462) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem tot_deg_le_of_mvpoly_poly_lem_68 {u : ι → MvPolynomial κ ArtinGaloisStruct462} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι ArtinGaloisStruct462) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (supp_tot_deg_le_of_mvpoly_poly_lem h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem mvpoly_poly_card_le_lem_2 (u : ι → MvPolynomial κ ArtinGaloisStruct462) (w : MvPolynomial κ ArtinGaloisStruct462) (q : MvPolynomial ι ArtinGaloisStruct462) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ ArtinGaloisStruct462,
    p.totalDegree ≤ t * δ ∧ (∀ E, ArtinGaloisNs2824 E q → (∀ i, ArtinGaloisNs2824 E (u i)) → ArtinGaloisNs2824 E w → ArtinGaloisNs2824 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (supp_tot_deg_le_of_mvpoly_poly_lem hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := mvpolyPolyDef_1420 E κ)
      fun m _ => mul_mem (mul_mem (coeff_mem_lem_96 (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def polynomialRingsDef_188 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (i : Fin (N + 1)) : PolynomialRingsNs244 N := bind₁ (artinGaloisDef_8 X) (Φ.F i)
theorem ideal_eq_zero_lem_10 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (i) (a : Fin N → Ω) : aeval a (polynomialRingsDef_188 Φ i) = Φ.matrix_linear_exists_lem_20 (artinGaloisDef_8 a) i := by
  rw [polynomialRingsDef_188, aeval_bind₁, show (fun i => aeval a (artinGaloisDef_8 (X : Fin N → PolynomialRingsNs244 N) i)) = artinGaloisDef_8 a from
    funext fun i => by cases i using Fin.cases <;> simp [artinGaloisDef_8]]
  rfl
theorem tot_deg_le_lem_70 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (i) : (polynomialRingsDef_188 Φ i).totalDegree ≤ Φ.d :=
  (tot_deg_le_of_mvpoly_poly_lem_68 (δ := 1) (fun i => by cases i using Fin.cases <;> simp [artinGaloisDef_8]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem tot_deg_exists_lem_2 {Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} (h : ∀ i, ArtinGaloisNs2824 E (Φ.F i)) (i) : ArtinGaloisNs2824 E (polynomialRingsDef_188 Φ i) := artin_galois_prop_of_mvpoly_poly_lem_28 (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (mvpolyPolyDef_1420 E _), mvpoly_poly_coeff_mem_lem_22 _]
theorem tot_deg_ne_zero_lem_10 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (q : PolynomialRingsNs244 N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : PolynomialRingsNs244 N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, ArtinGaloisNs2824 E q → (∀ i, ArtinGaloisNs2824 E (Φ.F i)) → ArtinGaloisNs2824 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (arithmeticAction Φ y) q := by
  obtain ⟨p, a, b, c⟩ := mvpoly_poly_card_le_lem_2 (fun l => polynomialRingsDef_188 Φ l.succ) (polynomialRingsDef_188 Φ 0) q hq (fun _ => tot_deg_le_lem_70 _ _) (tot_deg_le_lem_70 _ _)
  simp only [ideal_eq_zero_lem_10] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => tot_deg_exists_lem_2 k _) (tot_deg_exists_lem_2 k _), c⟩
theorem tot_deg_le_lem_20 {d : ℕ} {A B : PolynomialRingsNs244 N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem tot_deg_iff_lem_6 {Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} (h : Φ'.d = Φ.d) (q : BinaryPolynomial N) : ∃ p : BinaryPolynomial N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (arithmeticAction Φ x) (arithmeticAction Φ' y)) q = 0) := by
  have d := fun i j => tot_deg_le_lem_20 (tot_deg_le_lem_70 Φ i) ((tot_deg_le_lem_70 Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := mvpoly_poly_card_le_lem_2 (Sum.elim (fun l => rename Sum.inl (polynomialRingsDef_188 Φ l.succ) * rename Sum.inr (polynomialRingsDef_188 Φ' 0))
    fun l => rename Sum.inl (polynomialRingsDef_188 Φ 0) * rename Sum.inr (polynomialRingsDef_188 Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (polynomialRingsDef_188 Φ i) * rename Sum.inr (polynomialRingsDef_188 Φ' j) : BinaryPolynomial N) =
      Φ.matrix_linear_exists_lem_20 (artinGaloisDef_8 x) i * Φ'.matrix_linear_exists_lem_20 (artinGaloisDef_8 y) j := fun i j => by simp [aeval_rename, ideal_eq_zero_lem_10]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem artin_galois_eq_lem_7258 {Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} (g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.matrixLinearDef_6 g) a = den Φ a ^ g.d * den g (arithmeticAction Φ a) ∧ arithmeticAction (Φ.matrixLinearDef_6 g) a = arithmeticAction g (arithmeticAction Φ a) := by
  have e : Φ.matrix_linear_exists_lem_20 (artinGaloisDef_8 a) = den Φ a • artinGaloisDef_8 (arithmeticAction Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.matrixLinearDef_6 g).matrix_linear_exists_lem_20 (artinGaloisDef_8 a) i = den Φ a ^ g.d * g.matrix_linear_exists_lem_20 (artinGaloisDef_8 (arithmeticAction Φ a)) i := fun i =>
    (Φ.matrix_linear_eq_lem_7390 _ _).trans (by rw [e]; exact congrFun (g.artin_galois_eq_lem_66 _ _) i)
  exact ⟨k 0, funext fun l => by rw [arithmeticAction, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} {j n : ℕ}
def mvpoly_poly_tot_deg_ne_zero_lem (f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (j n : ℕ) : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N := Nat.rec (.mvpoly_poly_eq_lem _ _) (fun n Φ => Φ.matrixLinearDef_6 (f (j + n))) n
theorem abs_le_lem_936 (a : Fin N → Ω) (i n : ℕ) : abelian_heights_le_lem_94 f j a (i + n) = abelian_heights_le_lem_94 f (j + i) (abelian_heights_le_lem_94 f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ arithmeticAction (congrArg f (add_assoc j i n).symm) ih
theorem ConvexMeasureSitesNs2.le {a : Fin N → Ω} (h : ConvexMeasureSitesNs2 f j n a) {i : ℕ} (k : i ≤ n) : ConvexMeasureSitesNs2 f j i a := fun t ht => h t (ht.trans_le k)
theorem ConvexMeasureSitesNs2.shift {a : Fin N → Ω} (h : ConvexMeasureSitesNs2 f j n a) {i t : ℕ} (k : i + t ≤ n) : ConvexMeasureSitesNs2 f (j + i) t (abelian_heights_le_lem_94 f j a i) := fun s hs => by
  rw [← abs_le_lem_936, add_assoc]; exact h _ (by omega)
theorem ConvexMeasureSitesNs2.mvpoly_poly_tot_deg_ne_zero_lem {a : Fin N → Ω} (h : ConvexMeasureSitesNs2 f j n a) : den (mvpoly_poly_tot_deg_ne_zero_lem f j n) a ≠ 0 ∧ arithmeticAction (mvpoly_poly_tot_deg_ne_zero_lem f j n) a = abelian_heights_le_lem_94 f j a n := by
  induction n with
  | zero => simp [K.mvpoly_poly_tot_deg_ne_zero_lem, den, arithmeticAction, abelian_heights_le_lem_94, PolynomialRingsNs.ArtinGaloisNs82.mvpoly_poly_eq_lem, PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_exists_lem_20, artinGaloisDef_8, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_eq_lem_7258 (f (j + n)) h1
    rw [h2] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    exact ⟨linear_recurrence_eq_lem_486.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), linear_recurrence_eq_lem_500⟩
def IsHasSumEqPred (f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (j n : ℕ) : PolynomialRingsNs244 N := ∏ i ∈ Finset.range n, polynomialRingsDef_188 (mvpoly_poly_tot_deg_ne_zero_lem f j (i + 1)) 0
theorem abs_iff_lem_198 {a : Fin N → Ω} : ConvexMeasureSitesNs2 f j n a ↔ aeval a (IsHasSumEqPred f j n) ≠ 0 := by
  simp only [IsHasSumEqPred, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, ideal_eq_zero_lem_10]
  refine ⟨fun h i hi => (h.le hi).mvpoly_poly_tot_deg_ne_zero_lem.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ConvexMeasureSitesNs2.mvpoly_poly_tot_deg_ne_zero_lem (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (artin_galois_eq_lem_7258 (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem abs_lt_lem_502 (h : ∀ i < n, ∀ l, ArtinGaloisNs2824 E ((f (j + i)).F l)) : ∀ l, ArtinGaloisNs2824 E ((mvpoly_poly_tot_deg_ne_zero_lem f j n).F l) := by
  induction n with
  | zero => exact mvpoly_poly_coeff_mem_lem_22
  | succ n ih => exact fun l => artin_galois_prop_of_mvpoly_poly_lem_28 (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem artin_galois_eq_lem_9224 (h : ∀ i < n, ∀ l, ArtinGaloisNs2824 E ((f (j + i)).F l)) : ArtinGaloisNs2824 E (IsHasSumEqPred f j n) := prod_mem (S := mvpolyPolyDef_1420 E _) fun i hi =>
  tot_deg_exists_lem_2 (abs_lt_lem_502 fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem abs_eq_lem_1568 {f' : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (mvpoly_poly_tot_deg_ne_zero_lem f' j n).d = (mvpoly_poly_tot_deg_ne_zero_lem f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure ArtinGaloisNs818 (f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → ArtinGaloisStruct462, 0 ≤ computable_eq_lem_34 a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * computable_eq_lem_34 a ≤ computable_eq_lem_34 (arithmeticAction (f j) a) + U
namespace ArtinGaloisNs818
variable {L W : ℕ} {U : ℝ} (s : ArtinGaloisNs818 f L W U) {a : Fin N → ArtinGaloisStruct462}
include s
theorem abs_le_lem_1524 (h : j + n ≤ L) : W ^ n ≤ (mvpoly_poly_tot_deg_ne_zero_lem f j n).d ∧ (mvpoly_poly_tot_deg_ne_zero_lem f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem tot_deg_le_lem_228 (h : j + n ≤ L) : (IsHasSumEqPred f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (tot_deg_le_lem_70 _ _).trans ((s.abs_le_lem_1524 (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem deriv_norm_integral_le_lem_2 (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : ConvexMeasureSitesNs2 f j (n + t) a) (e : computable_eq_lem_34 (abelian_heights_le_lem_94 f j a (n + t)) ≤ W ^ t * V + U) :
    computable_eq_lem_34 (abelian_heights_le_lem_94 f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem artin_galois_le_lem_1608 {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : ConvexMeasureSitesNs2 f j n a) (e : computable_eq_lem_34 (abelian_heights_le_lem_94 f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    computable_eq_lem_34 (abelian_heights_le_lem_94 f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.deriv_norm_integral_le_lem_2 t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem matrix_linear_le_lem_2338 (h : j + n ≤ L) (k : ConvexMeasureSitesNs2 f j n a) (e : computable_eq_lem_34 (abelian_heights_le_lem_94 f j a n) ≤ U + U) : CoreArithmeticNs3798 (mvpoly_poly_tot_deg_ne_zero_lem f j n) (U + U) a :=
  ⟨k.mvpoly_poly_tot_deg_ne_zero_lem.1, s.artin_galois_le_lem_1608 (zero_le_one.trans s.one) h k e n.zero_le, k.mvpoly_poly_tot_deg_ne_zero_lem.2 ▸ e⟩
theorem polynomial_rings_eq_lem_48 (h : j + n ≤ L) (k : ConvexMeasureSitesNs2 f j n a) : WittSubspaceNs282 (mvpoly_poly_tot_deg_ne_zero_lem f j n) U a :=
  ⟨k.mvpoly_poly_tot_deg_ne_zero_lem.1, k.mvpoly_poly_tot_deg_ne_zero_lem.2 ▸ s.artin_galois_le_lem_1608 (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end ArtinGaloisNs818

end ArtinGaloisNs2890.K
