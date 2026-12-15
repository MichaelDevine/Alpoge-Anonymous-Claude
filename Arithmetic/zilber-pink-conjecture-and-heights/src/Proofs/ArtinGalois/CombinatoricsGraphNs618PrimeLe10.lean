module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem prime_le_lem_10 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

private theorem artin_galois_eq_of_prime_lem_58 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (m : ℕ) (x : 𝓞 L) :
    PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) m (w.matrix_linear_exists_lem_470 P (m + 1) x) = w.matrix_linear_exists_lem_470 P m x := by
  unfold CombinatoricsGraphNs232.matrix_linear_exists_lem_470
  split_ifs with hP
  · exact w.prime_mem_fld P hP m x
  · simp [PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef]

private theorem artin_galois_eq_of_prime_lem_104 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) (x : 𝓞 L) :
    PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (w.matrix_linear_exists_lem_470 P n x) = w.matrix_linear_exists_lem_470 P j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  clear hjn
  induction k with
  | zero =>
    show PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (w.matrix_linear_exists_lem_470 P j x) = _
    rw [zmod_eq_lem_752 (P := P) (Nat.le_refl j)]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j))) (RingHom.id _)) _
  | succ k ih =>
    have e1 : PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (w.matrix_linear_exists_lem_470 P (j + k + 1) x) =
        PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) (j + k) (w.matrix_linear_exists_lem_470 P (j + k + 1) x)) := by
      rw [zmod_eq_lem_752 (P := P) (by omega : j ≤ j + k + 1), zmod_eq_lem_752 (P := P) (by omega : j ≤ j + k),
        zmod_eq_lem_752 (P := P) (by omega : j + k ≤ j + k + 1)]
      exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod ((P : ℕ) ^ j)))
        ((ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j ≤ j + k)) (ZMod ((P : ℕ) ^ j))).comp
          (ZMod.castHom (pow_dvd_pow (P : ℕ) (by omega : j + k ≤ j + k + 1)) (ZMod ((P : ℕ) ^ (j + k)))))) _
    show PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (w.matrix_linear_exists_lem_470 P (j + k + 1) x) = _
    rw [e1, artin_galois_eq_of_prime_lem_58, ih]

private theorem artin_galois_ne_of_prime_zmod_lem_2 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ} {E E' : towerBound → ZMod ((P : ℕ) ^ n)}
    {V : towerBound → 𝓞 L} (h : card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (V o)) ≤ τ) (h' : card_abs_prod_le_lem (fun o => E' o ≠ w.matrix_linear_exists_lem_470 P n (V o)) ≤ τ') :
    card_abs_prod_le_lem (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.matrix_linear_exists_lem_470 P n (V o)} ∪ {o | E' o ≠ w.matrix_linear_exists_lem_470 P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc card_abs_prod_le_lem (fun o => E o ≠ E' o) = CoreArithmeticInjNs2.real {o | E o ≠ E' o} := rfl
    _ ≤ CoreArithmeticInjNs2.real ({o | E o ≠ w.matrix_linear_exists_lem_470 P n (V o)} ∪ {o | E' o ≠ w.matrix_linear_exists_lem_470 P n (V o)}) := measureReal_mono hsub
    _ ≤ CoreArithmeticInjNs2.real {o | E o ≠ w.matrix_linear_exists_lem_470 P n (V o)} + CoreArithmeticInjNs2.real {o | E' o ≠ w.matrix_linear_exists_lem_470 P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h h'

theorem CombinatoricsGraphNs232.CombinatoricsGraphNs150.zmodZmodDef {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ}
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} {V : σ → towerBound → 𝓞 L} (h : w.CombinatoricsGraphNs150 P n t E V) :
    w.CombinatoricsGraphNs150 P j t (fun α o => PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (E α o)) V := by
  refine ⟨convex_measure_le_lem_882 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine prime_le_lem_10 fun o hA hB => hA ?_
  show PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (E α o) = w.matrix_linear_exists_lem_470 P j (V α o)
  rw [hB]; exact artin_galois_eq_of_prime_lem_104 w P hjn _

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_eq_of_prime_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) {V : σ → towerBound → 𝓞 L} {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a V B e) {σ' : Type} [Fintype σ'] [DecidableEq σ'] (V' : σ' → towerBound → 𝓞 L) :
    w.ConvexMeasureNs1088 ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  refine ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have hsa : ∀ x, ConvexMeasureNs1910 n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact convex_measure_mem_lem_426 n
  have h0 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β))
      (fun β => E (Sum.inr β)) = 0 :=
    w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_zmod_lem_26 P h7 (artin_galois_eq_of_inj_lem_6 Sum.inr_injective hE.1)
  rw [w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_238 P h7 hsa hE.1, h0, convex_measure_eq_lem_2852]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨artin_galois_eq_of_inj_lem_6 Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_prop_of_prime_sum_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureShapesNs ω S n a) (hb : ConvexMeasureShapesNs ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → towerBound → 𝓞 L} {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a V B e) : w.ConvexMeasureNs1088 ω S n b V B (e + r) := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (core_arithmetic_eq_zero_lem_46 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    have hd := w.combinatoricsGraphDef_32.sum_eq_lem_2412 P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) (y := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) E)]
    calc dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) E)
        ≤ dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) +
          dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) E) := dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_18 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S j a) {V : σ → towerBound → 𝓞 L} {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S j a V B e) : w.ConvexMeasureNs1088 ω S n a V B e := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  refine ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, fun P hP E hE => ?_⟩
  rw [w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_34 P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.zmodZmodDef hjn)

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.sum_le_lem_4 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n a V) (hst : ConvexMeasureShapesNs ω S j a)
    {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) : w.ConvexMeasureNs1088 ω S j a V B (e + 1 / S) := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_card_hyp_122 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_hyp_60012 : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have h_eq_hyp_9522 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (core_arithmetic_eq_zero_lem_46 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, h_le_hyp_10786, H, hH⟩ := htP P hP
    have h_lt_hyp_1960 := hH.zmodZmodDef (j := j) hjn
    have h_step_hyp_53200 := hst.1 P hP
    have h1 : dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P j (a P) (fun α o => PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (H α o))) ≤ f P := by
      rw [← w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_34 P hjn h_step_hyp_53200.1 hH.1]
      exact hf P hP H hH
    have h_le_hyp_8702 : 0 ≤ tau_2 S := by unfold tau_2; positivity
    have hτ1 : tau_2 S ≤ S⁻¹ := by unfold tau_2; exact pow_le_of_le_one h_step_hyp_60012 h_card_hyp_122 (by norm_num)
    have h_log_le_hyp_12 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h_step_hyp_2880 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) h_log_le_hyp_12) h_le_hyp_10786
    have coeff_ne_zero_of_val_lem : ∀ α, card_abs_prod_le_lem (fun o => PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (H α o) ≠ E α o) ≤ tau_2 S + tau_2 S := fun α =>
      artin_galois_ne_of_prime_zmod_lem_2 (h_lt_hyp_1960.2 α) (hE.2 α)
    have h2 := w.combinatoricsGraphDef_32.log_card_le_of_prime_zmod_lem P h_step_hyp_53200.1 h_step_hyp_53200.2 h_lt_hyp_1960.1 hE.1 (by linarith) (by linarith) coeff_ne_zero_of_val_lem
    have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 (tau_2 S + tau_2 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := convex_measure_le_lem_1186 hS (by linarith) (by linarith : tau_2 S + tau_2 S ≤ 5 * tau_2 S)
      (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_12) h_step_hyp_2880
    have h4 : 4 * S * (Fintype.card σ : ℝ) * artinGaloisDef_72 (tau_2 S + tau_2 S) (j * Real.log P) ≤
        4 * S * S * artinGaloisDef_72 (tau_2 S + tau_2 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) h_le_hyp_5262
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one h_step_hyp_60012 h_card_hyp_122 (by norm_num)
    calc dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P j (a P) E)
        ≤ dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P j (a P) (fun α o => PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (H α o))) +
          dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P j (a P) (fun α o => PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) j (H α o))) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end AnalyticZeroFree.Field.Quantitative
