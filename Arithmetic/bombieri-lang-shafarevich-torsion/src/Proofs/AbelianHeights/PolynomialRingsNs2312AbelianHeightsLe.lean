import Proofs.PolynomialRings.PolynomialRingsNs2312MatrixLinearNs812
import Proofs.ArtinGalois.ArtinGaloisNs2890CoreArithmeticNs170
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312
open MvPolynomial hiding funext
open Matrix ArtinGaloisNs2890 Filter
open Module (finrank)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N e k : ℕ} {f : ArtinGaloisNs82 K N e} {ε ε' : ℝ}

theorem abelian_heights_le_lem_300 {a C : ℝ} (e2 : 2 ≤ e) (h : ∀ n, ∃ m, n ≤ m ∧ (e : ℝ) ^ m * a ≤ C) : a ≤ 0 := not_lt.1 fun a0 => by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a)
  obtain ⟨m, l, h⟩ := h n
  exact (((le_div_iff₀ a0).2 h).trans_lt hn).not_ge (by exact_mod_cast l.trans (Nat.lt_pow_self e2).le)
theorem abs_exists_lem_40 (f : ArtinGaloisNs82 K N e) : ∃ C, ∀ z, |ht (f.arithmeticAction z) - e * ht z| ≤ C := by
  obtain ⟨C, h⟩ := PolynomialRingsNs.log_height_abs_le_of_mvpoly_poly_lem f.F e f.hom f.matrix_linear_eq_zero_lem_812
  refine ⟨C / finrank ℚ K, fun z => ?_⟩
  rw [ht, ht, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h z) (finrank_le_lem_6 K).le
theorem abelian_heights_le_lem_1046 (h : ε ≤ ε') : MatrixLinearNs812 f ε ⊆ MatrixLinearNs812 f ε' := fun _ a => ⟨a.1, a.2.imp fun _ b n => (b n).trans (by gcongr)⟩
theorem abelian_heights_le_lem_630 (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : ∀ x ∈ MatrixLinearNs812 f ε, (f.abs_le_lem_10 n).arithmeticAction x ∈ MatrixLinearNs812 f ε' := fun x a =>
  abelian_heights_le_lem_1046 h ⟨ArtinGaloisNs82.polynomial_rings_ne_zero_lem_482 _ a.1, a.2.imp fun _ b m => by
    rw [ArtinGaloisNs82.abs_eq_lem_86, ← Function.iterate_add_apply]
    exact (b _).trans_eq (by push_cast; ring)⟩
theorem abelian_heights_le_lem_806 (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : (f.abs_le_lem_10 n).PolynomialRingsNs4 (MatrixLinearNs812 f ε) (MatrixLinearNs812 f ε') := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact abelian_heights_le_lem_630 n h x a⟩
theorem abelian_heights_ne_zero_lem_190 (h : e * ε ≤ ε') : f.PolynomialRingsNs4 (MatrixLinearNs812 f ε) (MatrixLinearNs812 f ε') := fun x a => by
  simpa [ArtinGaloisNs82.abs_eq_lem_86] using abelian_heights_le_lem_806 1 (by rwa [pow_one]) x a
theorem abelian_heights_mem_lem_122 {c : K} (h : c ≠ 0) : ∀ x ∈ MatrixLinearNs812 f ε, c • x ∈ MatrixLinearNs812 f ε := fun x a => ⟨smul_ne_zero h a.1, a.2.imp fun _ b n => by
  rw [← ArtinGaloisNs82.abs_eq_lem_86, ArtinGaloisNs82.convex_measure_eq_lem_5700, finrank_lt_lem_86, log_height_eq_lem_22 _ (pow_ne_zero _ h), ArtinGaloisNs82.abs_eq_lem_86]; exact b n⟩
theorem matrix_linear_eq_lem_10682 (u : GL (Fin (N + 1)) K) : MatrixLinearNs812 (f.conj u u) ε = (u.1 *ᵥ ·) '' MatrixLinearNs812 f ε := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.matrix_eq_lem_2412 u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  obtain ⟨C, h⟩ := abs_exists_lem_40 (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 u)
  simp only [ArtinGaloisNs82.matrix_linear_eq_lem_10858, Nat.cast_one, one_mul, abs_le] at h
  simp only [MatrixLinearNs812, Set.mem_ofPred_eq, ← s, i.ne_iff' (mulVec_zero _)]
  exact and_congr_right fun _ => ⟨fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.arithmeticAction^[n] x)).1]⟩,
    fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.arithmeticAction^[n] x)).2]⟩⟩
theorem abelian_heights_le_lem_330 (e2 : 2 ≤ e) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.arithmeticAction z) + C) : AbelianHeightsNs112 (C + ε) (MatrixLinearNs812 f ε) := by
  rintro x ⟨a, c, b⟩
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have s : ∀ n, (e : ℝ) ^ n * (ht x - C) ≤ ht (f.arithmeticAction^[n] x) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      linarith [h _ (ArtinGaloisNs82.abs_eq_lem_86 f n x ▸ ArtinGaloisNs82.polynomial_rings_ne_zero_lem_482 _ a), mul_le_mul_of_nonneg_left ih e.cast_nonneg,
        mul_le_mul_of_nonneg_right e1 C0]
  exact ⟨a, sub_nonpos.1 (abelian_heights_le_lem_300 (C := c) e2 fun n => ⟨n, le_rfl, by linarith [s n, b n]⟩)⟩
theorem abelian_heights_eq_lem_1134 (e2 : 2 ≤ e) : ∃ U : ℕ, AbelianHeightsNs112 U (MatrixLinearNs812 f ε) := by
  obtain ⟨C, h⟩ := abs_exists_lem_40 f
  obtain ⟨U, hU⟩ := exists_nat_ge (C + ε)
  exact ⟨U, fun x a => ⟨a.1, (abelian_heights_le_lem_330 e2 ((abs_nonneg _).trans (h 0))
    (fun z _ => neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) x a).2.trans hU⟩⟩
theorem abelian_heights_prop_lem_138 (e2 : 2 ≤ e) {V : ℝ} (matrix_linear_eq_zero_lem_172 : 0 ≤ V) (h : e * ε ≤ ε') (h' : ε ≤ ε') (o : MatrixLinearNs2764 k (MatrixLinearNs812 f ε') fun x => ht x ≤ V)
    (g : GeneralPosition (2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e) + (k + e * k)) (MatrixLinearNs812 f ε)) : AbelianHeightsNs112 (IsAbelianHeightsLePred24 N (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e) * (V + 1) + 1) (MatrixLinearNs812 f 1) :=
  abelian_heights_le_lem_330 e2 (by positivity) fun _ => abelian_heights_le_of_mvpoly_poly_lem_10 (Y := {x ∈ MatrixLinearNs812 f ε' | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := ArtinGaloisNs2890.X.matrixCoeffSumDef f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (fun _ a => a.2.2)
    (g.convex_measure_eq_lem_2 ((o.mono le_rfl (abelian_heights_le_lem_1046 h') fun _ _ => id).core_arithmetic_eq_lem_264 ((abelian_heights_ne_zero_lem_190 h).pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩)
    fun _ a => ⟨a.1.1, a.2⟩

def PolynomialRingsNs582.artinGaloisDef_16 (f : PolynomialRingsNs582 K N e) : ArtinGaloisNs82 K N e := ⟨f.F, f.hom, f.matrix_linear_eq_zero_lem_812⟩
theorem abelian_heights_mem_lem_84 (e2 : 2 ≤ e) (f : PolynomialRingsNs582 K N e) {x : ArtinGaloisStruct14 K N} (x0 : x ≠ 0) : x ∈ MatrixLinearNs812 f.artinGaloisDef_16 (f.abelianHeightsDef_12 x) := by
  obtain ⟨C, h⟩ := PolynomialRingsNs.log_height_abs_le_of_mvpoly_poly_lem f.F e f.hom f.matrix_linear_eq_zero_lem_812
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.arithmeticAction^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨x0, C, fun n => (div_le_self (Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)).trans
    (sub_le_iff_le_add.1 (this n))⟩
theorem matrix_linear_eq_lem_8706 : IsPolynomialRingsEqPred1014 := fun top => by
  refine ⟨fun N δ n d => ?_, fun N δ n d => (top N δ n d).imp fun c h => h.imp fun κ h K _ _ f => ?_⟩
  · obtain ⟨c, κ, h⟩ := top N δ n d
    refine ⟨c + 1, κ, fun K _ _ f => ?_⟩
    have l := Nat.mul_le_mul_right (finrank ℚ K ^ κ) c.le_succ
    have p : (0 : ℝ) < ((c + 1) * finrank ℚ K ^ κ : ℕ) := Nat.cast_pos.2 (mul_pos c.succ_pos (pow_pos Module.finrank_pos _))
    obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.artinGaloisDef_16 _ ((mul_inv_le_iff₀ p).2 (by rw [one_mul]; exact Nat.cast_le.2 l)))
    exact ⟨G, m, a, b, c.trans l, fun x y w => by_contra (z x (abelian_heights_le_lem_1046
      (((le_div_iff₀' p).2 w).trans_eq (one_div _)) (abelian_heights_mem_lem_84 d f y)))⟩
  · obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.artinGaloisDef_16 0 (by simp))
    obtain ⟨U, hU⟩ := artin_galois_eq_lem_3868 (f := f.artinGaloisDef_16) d
    exact ⟨G, m, a, b, c, fun x y w => by_contra (z x ⟨y, U, fun n => by
      rw [zero_mul, zero_add, ← ArtinGaloisNs82.abs_eq_lem_86]; exact (hU _ (artin_galois_mem_lem_516 n x ⟨y, w⟩)).2⟩)⟩

end
end PolynomialRingsNs2312
