module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

theorem log_ne_zero_of_abs_lem {a b : ℤ} (h : |a| ≤ |b|) : artinGaloisDef a ≤ artinGaloisDef b := by
  unfold artinGaloisDef
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem polynomial_rings_le_lem_1712 {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : artinGaloisDef (c : ℤ) ≤ artinGaloisDef y := by
  apply log_ne_zero_of_abs_lem
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem polynomial_rings_le_lem_1212 {r v : ℕ} (hr : 1 ≤ r) (core_arithmetic_eq_lem_15176 : 1 ≤ v) : 1 ≤ core_arithmetic_eq_lem_4614 r v := by
  unfold core_arithmetic_eq_lem_4614 abelian_heights_eq_lem_2828
  split_ifs with h
  · simpa using core_arithmetic_eq_lem_15176
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem mvpoly_poly_coprime_ne_zero_lem_2 (r e : ℕ) (a₀ y m : ℤ) : 0 < mvpolyPolyProdDef_24 r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_4 (hM : IsMvpolyPolyPrimeDvdPred) (hS : IsPrimeCoprimeNeZeroPred2) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_step_hyp_35516 : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) :
    wittSubspaceDef_428 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) * IsProdLePred4 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) = y.natAbs ∧
      IsProdLePred4 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ∣ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0).natAbs ∧
      prodDef_60 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ∣ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y).natAbs ∧
      (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y).natAbs / prodDef_60 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ∣ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0).natAbs ∧
      Nat.Coprime (prodDef_60 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y)) (wittSubspaceDef_428 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y)) :=
  hS _ _ _ h_step_hyp_35516 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1160 (hM : IsMvpolyPolyPrimeDvdPred) (hS : IsPrimeCoprimeNeZeroPred2) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_step_hyp_35516 : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) (hr : 1 ≤ r) : mvpolyPolyProdDef_24 r 0 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) = 1 := by
  have h_le_hyp_5492 := (polynomial_rings_dvd_of_mvpoly_poly_lem_4 hM hS hF h_step_hyp_35516 hy hxy hm).2.2.1
  unfold mvpolyPolyProdDef_24
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := Finset.mem_filter.1 hl
  have combinatorics_graph_ne_zero_lem_98 := Nat.prime_of_mem_primeFactors val_fld_1682
  have h_diff_hyp_84 : l ∣ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y).natAbs := (Nat.dvd_of_mem_primeFactors val_fld_1682).trans h_le_hyp_5492
  have core_arithmetic_eq_lem_15176 : 1 ≤ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y).natAbs.factorization l :=
    (combinatorics_graph_ne_zero_lem_98.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 h_diff_hyp_84
  have := polynomial_rings_le_lem_1212 hr core_arithmetic_eq_lem_15176
  omega

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_30 (hM : IsMvpolyPolyPrimeDvdPred) (hS : IsPrimeCoprimeNeZeroPred2) (hT : IsMatrixLinearLePred6) (hE : IsCoprimeNeZeroPred) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (h_step_hyp_35516 : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) (hr : 2 ≤ r) (j : PolynomialRingsStruct322 (r ^ 2 + 1)) :
    eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyAbsDef_42 F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨mvpoly_poly_tot_deg_le_lem_206, -⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem_4 hM hS hF h_step_hyp_35516 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) hr hm
  have h2 : mvpolyPolyPrimeDef_20 r F x y (Sum.inl 2) = polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (mvpolyPolyPrimeDef_20 r F x y) (X (Sum.inl 2) - rename (mvpolyPolyDef_292 (r ^ 2 + 1)) F) = 0
      have hc : mvpolyPolyPrimeDef_20 r F x y ∘ mvpolyPolyDef_292 (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (mvpolyPolyPrimeDef_20 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (wittSubspaceDef_428 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) * (IsProdLePred4 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) := by
        rw [← Nat.cast_mul, mvpoly_poly_tot_deg_le_lem_206, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (mvpolyPolyProdDef_24 r e (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (e : ℕ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : mvpolyPolyPrimeDef_20 r F x y (Sum.inr (e, 0)) = (mvpolyPolyProdDef_24 r e (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) := by
      simp [mvpolyPolyPrimeDef_20]
    have h1 : mvpolyPolyPrimeDef_20 r F x y (Sum.inr (e, 1)) =
        polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y / (mvpolyPolyProdDef_24 r e (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (e : ℕ) := by
      simp [mvpolyPolyPrimeDef_20]
    show eval (mvpolyPolyPrimeDef_20 r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem polynomial_rings_le_of_mvpoly_poly_lem_196 (hM : IsMvpolyPolyPrimeDvdPred) (hS : IsPrimeCoprimeNeZeroPred2) (hT : IsMatrixLinearLePred6) (hE : IsCoprimeNeZeroPred) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (h_step_hyp_35516 : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : artinGaloisDef x ≤ B) (h_mem_hyp_1420 : artinGaloisDef y ≤ B)
    (h_abs_le_hyp_60 : artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ≤ B) (l : PolynomialRingsStruct234 (r ^ 2 + 1)) : artinGaloisDef (mvpolyPolyPrimeDef_20 r F x y l) ≤ B := by
  obtain ⟨mvpoly_poly_tot_deg_le_lem_206, -⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem_4 hM hS hF h_step_hyp_35516 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact h_mem_hyp_1420
    · exact h_abs_le_hyp_60
    · exact (polynomial_rings_le_lem_1712 hy.ne' (Dvd.intro _ mvpoly_poly_tot_deg_le_lem_206)).trans h_mem_hyp_1420
    · exact (polynomial_rings_le_lem_1712 hy.ne' (Dvd.intro_left _ mvpoly_poly_tot_deg_le_lem_206)).trans h_mem_hyp_1420
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : mvpolyPolyPrimeDef_20 r F x y (Sum.inr (e, 0)) = (mvpolyPolyProdDef_24 r e (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) := by
        simp [mvpolyPolyPrimeDef_20]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, polynomial_rings_eq_of_mvpoly_poly_lem_1160 hM hS hF h_step_hyp_35516    hy.ne' hxy hm (by omega)]
        simpa [artinGaloisDef] using hB0
      · exact (polynomial_rings_le_lem_1712 hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans h_abs_le_hyp_60
    · have h1 : mvpolyPolyPrimeDef_20 r F x y (Sum.inr (e, 1)) =
          polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y / (mvpolyPolyProdDef_24 r e (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (e : ℕ) := by
        simp [mvpolyPolyPrimeDef_20]
      rw [h1]
      exact (log_ne_zero_of_abs_lem (Int.abs_ediv_le_abs   _ _)).trans h_abs_le_hyp_60

theorem polynomial_rings_lt_of_mvpoly_poly_lem_10 (hM : IsMvpolyPolyPrimeDvdPred) (hS : IsPrimeCoprimeNeZeroPred2) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_step_hyp_35516 : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) (j : ℕ) (f : PolynomialRingsStruct320 (r ^ 2 + 1)) :
    0 < eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) j f) := by
  obtain ⟨mvpoly_poly_tot_deg_le_lem_206, -⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem_4 hM hS hF h_step_hyp_35516 hy.ne' hxy hm
  have hu0 : 0 < wittSubspaceDef_428 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at mvpoly_poly_tot_deg_le_lem_206
    exact (Int.natAbs_pos.2 hy.ne').ne mvpoly_poly_tot_deg_le_lem_206
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, hu0]
  · simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, mvpoly_poly_coprime_ne_zero_lem_2]
  · fin_cases i <;> simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, hx, hy]
  · simp [mvpolyPolyDef_512]

theorem coprime_eq_of_mvpoly_poly_lem (hS : IsPrimeCoprimeNeZeroPred2) (hT : IsMatrixLinearLePred6) (hE : IsCoprimeNeZeroPred) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : PolynomialRingsStruct320 (r ^ 2 + 1) =>
      IsCoprime (eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) j f))
        (eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) j f')) := by
  obtain ⟨-, h_step_hyp_336, h_step_hyp_4904⟩ := hE hT r (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, isCoprime_one_left]
    exact (h_step_hyp_4904 e').symm
  · fin_cases i' <;> simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, isCoprime_one_right]
    exact h_step_hyp_4904 e
  · simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20]
    exact h_step_hyp_336 _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [mvpolyPolyDef_512, isCoprime_one_right]
  · simp [mvpolyPolyDef_512, isCoprime_one_left]
  · simp [mvpolyPolyDef_512, isCoprime_one_left]

end Arithmetic2.Roth
