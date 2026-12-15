module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.WittSubspaceNs452FinPlaceNe
public import Proofs.WittSubspace.ArtinGaloisNs60InfPlaceFin
public import Proofs.MatrixLinear.PolynomialRingsNs496MatrixLinearEq
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section CoreArithmeticNs2126

variable {R : Type} [CommRing R]

private def sum_eq_lem_2612 (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def matrixDetDef_66 (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem witt_subspace_eq_lem_1106 (x : Fin n → R) : sum_eq_lem_2612 x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem witt_subspace_eq_lem_950 (x : Fin n → R) (i : Fin n) :
    sum_eq_lem_2612 x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem sum_eq_lem_1702 (x : Fin n → R) : sum_eq_lem_2612 x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem witt_subspace_eq_zero_lem_46 (s : Fin n) : matrixDetDef_66 (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem witt_subspace_prop_lem_990 (s i : Fin n) :
    matrixDetDef_66 (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem witt_subspace_eq_lem_3236 (s : Fin n) : matrixDetDef_66 (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem witt_subspace_ne_lem_36 (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem witt_subspace_ne_lem_32 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem abelian_heights_prop_lem_280 {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem witt_subspace_eq_lem_1214 {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (sum_eq_lem_2612 y j) = sum_eq_lem_2612 (f ∘ y) j := by
  induction j using abelian_heights_prop_lem_280 <;> simp [map_sum]

end CoreArithmeticNs2126

private def mvpolyPolySumDef_54 (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  sum_eq_lem_2612 fun i => X (.inl i)

private theorem witt_subspace_eq_lem_1994 {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (mvpolyPolySumDef_54 n j) = sum_eq_lem_2612 x j := by
  rw [mvpolyPolySumDef_54, ← AlgHom.coe_toRingHom, witt_subspace_eq_lem_1214]
  congr 1
  funext i
  simp

private theorem deriv_eq_lem_452 {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (mvpolyPolySumDef_54 n j)) =
      matrixDetDef_66 s j := by
  unfold mvpolyPolySumDef_54
  induction j using abelian_heights_prop_lem_280 <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def matrixDef_10 (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def IsMatrixDetProdNeZeroPred (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  matrixDetDef_66 s k.1 / sum_eq_lem_2612 x k.1 - matrixDetDef_66 s k.2 / sum_eq_lem_2612 x k.2

private theorem matrix_det_prod_eq_lem_30 (x : Fin n → F) (hx : ∀ j, sum_eq_lem_2612 x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => IsMatrixDetProdNeZeroPred x s (matrixDef_10 o c)).det * ∏ j, sum_eq_lem_2612 x j =
      (if o = Fin.last _ then 1 else -1) * sum_eq_lem_2612 x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, sum_eq_lem_2612 x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have h_mem_hyp_2592 : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have h_step_hyp_39882 : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using abelian_heights_prop_lem_280 with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false witt_subspace_ne_lem_32)]
    have hM : (Matrix.of fun s c => IsMatrixDetProdNeZeroPred x s (matrixDef_10 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [IsMatrixDetProdNeZeroPred, matrixDef_10, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := PolynomialRingsNs496.matrix_det_sum_eq_lem_10 n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, witt_subspace_eq_lem_1106]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => IsMatrixDetProdNeZeroPred x s (matrixDef_10 i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [IsMatrixDetProdNeZeroPred, matrixDef_10, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := PolynomialRingsNs496.matrix_det_sum_eq_lem_10 n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, witt_subspace_eq_lem_950]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (witt_subspace_ne_lem_36 i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => IsMatrixDetProdNeZeroPred x s (matrixDef_10 (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [IsMatrixDetProdNeZeroPred, matrixDef_10, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := PolynomialRingsNs496.matrix_det_sum_eq_lem_10 n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, sum_eq_lem_1702, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded2 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvpoly_poly_sum_prop_lem {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : Bounded2 g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6 _ _
    change WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 _ ≤ _
    calc WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) +
            ∑ i, WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (X (f i) : MvPolynomial σ ℤ) :=
          (WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left (WittSubspaceWeightNs10.ArtinGaloisNs2960.sum_le_of_mvpoly_poly_lem_54 _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_prod_le_lem_10]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem witt_subspace_prop_lem_618 {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    Bounded2 g (mvpolyPolySumDef_54 n j) := by
  unfold mvpolyPolySumDef_54
  induction j using abelian_heights_prop_lem_280 with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using mvpoly_poly_inj_le_lem_8 (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := mvpoly_poly_sum_prop_lem (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [sum_eq_lem_1702]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 _ ≤ _
    rw [WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_le_lem_90]
    exact hb.2

private theorem witt_subspace_prop_lem_934 {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : sum_eq_lem_2612 x j = 0) : Exceptional e x := by
  revert hj
  induction j using abelian_heights_prop_lem_280 with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, mvpoly_poly_inj_le_lem_8 (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, mvpoly_poly_sum_prop_lem id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [sum_eq_lem_1702, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem abelian_heights_le_lem_890 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b ≤ G b := by
  have := witt_subspace_le_lem_1242 hG b
  nlinarith

private theorem witt_subspace_le_lem_48 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := artin_galois_le_lem_1256 hG (g + d)
  have h2 := witt_subspace_le_lem_1242 hG (G (g + d))
  nlinarith

private theorem mvpoly_poly_le_lem_240 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (artin_galois_le_lem_1256 hL.1 b).le) hk) b).trans (hL.2 b)

private theorem witt_subspace_le_lem_1158 {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def artin_galois_eq_lem_56 (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  sum_eq_lem_2612 x k.1 / sum_eq_lem_2612 x k.2

private def IsMatrixDetNeZeroPred (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (matrixDetDef_66 s k.1 - matrixDetDef_66 s k.2 * artin_galois_eq_lem_56 x k) / sum_eq_lem_2612 x k.2

private theorem matrix_det_eq_lem_98 (x : Fin n → F) (hx : ∀ j, sum_eq_lem_2612 x j ≠ 0) (o : Fin (n + 2)) :
    matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 o) =
      (Matrix.of fun s c => IsMatrixDetProdNeZeroPred x s (matrixDef_10 o c)).det := by
  unfold matrixDetDef_4
  congr 1
  ext s c
  have h1 := hx (matrixDef_10 o c).1
  have h2 := hx (matrixDef_10 o c).2
  simp only [Matrix.of_apply, IsMatrixDetNeZeroPred, artin_galois_eq_lem_56, IsMatrixDetProdNeZeroPred]
  field_simp

private theorem log_sum_eq_lem (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, sum_eq_lem_2612 x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 o))) =
      Real.log (abv (sum_eq_lem_2612 x o)) - ∑ j, Real.log (abv (sum_eq_lem_2612 x j)) := by
  have h := congrArg abv (matrix_det_prod_eq_lem_30 x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (sum_eq_lem_2612 x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have matrix_eq_zero_lem_168 : abv (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 o)) =
      abv (sum_eq_lem_2612 x o) / ∏ j, abv (sum_eq_lem_2612 x j) := by
    rw [matrix_det_eq_lem_98 x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [matrix_eq_zero_lem_168, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def wittSubspaceDef_676 (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (sum_eq_lem_2612 x j)).choose

private theorem witt_subspace_eq_lem_780 (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (sum_eq_lem_2612 x j)) = f (sum_eq_lem_2612 x (wittSubspaceDef_676 x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (sum_eq_lem_2612 x j)).choose_spec)
    (le_ciSup (f := fun j => f (sum_eq_lem_2612 x j)) (Finite.bddAbove_range _) (wittSubspaceDef_676 x f))

end Frames

section WittSubspaceNs360

variable {F : Type} [Field F] [NumberField F]

private theorem sum_exists_of_fin_place_lem (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (sum_eq_lem_2612 x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using abelian_heights_prop_lem_280 with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [sum_eq_lem_1702, map_neg_eq_map, h])

private theorem fin_place_log_height_sum_exists_lem (x : Fin n → F) (hx : ∀ j, sum_eq_lem_2612 x j ≠ 0) :
    logHeight (sum_eq_lem_2612 x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          WittSubspaceNs1084.logNorm w ≤
      infPlaceFinPlaceDef_4 (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x)) (fun I s => artin_galois_eq_lem_56 x (I s))
        (fun v => matrixDef_10 (wittSubspaceDef_676 x v)) (fun w => matrixDef_10 (wittSubspaceDef_676 x w)) := by
  classical
  obtain ⟨T, hT⟩ := PolynomialRingsNs106.WittSubspaceNs452.fin_place_ne_zero_lem_2 (sum_eq_lem_2612 x)
  have hunit : ∀ w ∉ T, ∀ j, w (sum_eq_lem_2612 x j) = 1 := fun w hw j => hT w hw j (hx j)
  have h_lt_hyp_794 : ∀ (v : InfinitePlace F) o,
      Real.log (v (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 o))) =
        Real.log (v (sum_eq_lem_2612 x o)) - ∑ j, Real.log (v (sum_eq_lem_2612 x j)) :=
    fun v o => log_sum_eq_lem v.1 x hx o
  have h_lt_hyp_1398 : ∀ (w : FinitePlace F) o,
      Real.log (w (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 o))) =
        Real.log (w (sum_eq_lem_2612 x o)) - ∑ j, Real.log (w (sum_eq_lem_2612 x j)) :=
    fun w o => log_sum_eq_lem w.1 x hx o
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (sum_eq_lem_2612 x j)) +
      ∑ w ∈ T, Real.log (w (sum_eq_lem_2612 x j)) = 0 :=
    fun j => ArtinGaloisNs60.inf_place_log_eq_zero_of_fin_place_lem _ (hx j) T fun w hw => hunit w hw j
  have h_step_hyp_4126 : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra h_mem_hyp_3222
    rcases hw with h | ⟨i, h⟩
    · have := hunit w h_mem_hyp_3222 (Fin.last _)
      rw [sum_eq_lem_1702, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w h_mem_hyp_3222 i.castSucc.succ)
  have h_step_hyp_61488 : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      WittSubspaceNs1084.logNorm w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then WittSubspaceNs1084.logNorm w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨h_step_hyp_4126 w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (sum_eq_lem_2612 x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 (wittSubspaceDef_676 x v)))) +
      ∑ w ∈ T, Real.log (w (matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 (wittSubspaceDef_676 x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (sum_eq_lem_2612 x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (sum_eq_lem_2612 x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (sum_eq_lem_2612 x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (sum_eq_lem_2612 x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (sum_eq_lem_2612 x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (sum_eq_lem_2612 x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => mvpoly_poly_tot_deg_le_lem_206 j
    rw [PolynomialRingsNs106.WittSubspaceNs452.inf_place_sum_mem_of_fin_place_log_height_lem (sum_eq_lem_2612 x) 0 (witt_subspace_eq_lem_1106 x) T hT]
    simp only [h_lt_hyp_794, h_lt_hyp_1398, mul_sub, Finset.sum_sub_distrib, witt_subspace_eq_lem_780]
    linarith
  unfold infPlaceFinPlaceDef_4
  rw [h_step_hyp_61488, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [artin_galois_eq_lem_56, map_div₀] at hs
        by_cases ha : w (sum_eq_lem_2612 x (matrixDef_10 (wittSubspaceDef_676 x w) s).1) = 1
        · refine absurd (sum_exists_of_fin_place_lem x w (j := (matrixDef_10 (wittSubspaceDef_676 x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (sum_exists_of_fin_place_lem x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra h_mem_hyp_3222
    apply hw
    have hnot : ¬∃ s, w (artin_galois_eq_lem_56 x (matrixDef_10 (wittSubspaceDef_676 x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [artin_galois_eq_lem_56, map_div₀, hunit w h_mem_hyp_3222, div_one]
    simp only [h_lt_hyp_1398, hunit w h_mem_hyp_3222, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end WittSubspaceNs360

theorem witt_subspace_le_lem_852 : IsWittSubspaceEqPred70 := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := mvpoly_poly_le_lem_240 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, sum_eq_lem_2612 x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := artin_galois_le_lem_1256 hL.1 g
    have h2 := artin_galois_le_lem_1256 hL.1 (G g)
    have h3 := artin_galois_le_lem_1256 hL.1 (G (G g))
    exact Or.inl (witt_subspace_prop_lem_934 (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ j, Bounded2 ((g + 3) ^ 2)
      (mvpolyPolySumDef_54 n j) :=
    witt_subspace_prop_lem_618 (by nlinarith)
  have htan : Tangent2 (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (mvpolyPolySumDef_54 n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (mvpolyPolySumDef_54 n k.2) * artin_galois_eq_lem_56 x k =
          aeval (Sum.elim x Empty.elim) (mvpolyPolySumDef_54 n k.1) := by
    intro k
    rw [witt_subspace_eq_lem_1994, witt_subspace_eq_lem_1994]
    have := hz k.2
    exact ⟨this, by rw [artin_galois_eq_lem_56]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (mvpolyPolySumDef_54 n k.2) *
          IsMatrixDetNeZeroPred x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (mvpolyPolySumDef_54 n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (mvpolyPolySumDef_54 n k.2)) * artin_galois_eq_lem_56 x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, deriv_eq_lem_452, witt_subspace_eq_lem_1994]
    have := hz k.2
    unfold IsMatrixDetNeZeroPred
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => mvpolyPolySumDef_54 n k.1)
      (fun k => mvpolyPolySumDef_54 n k.2) hcard
      (fun i => i.elim) (fun k => ⟨supp_coeff_le_of_mvpoly_poly_lem_80 k.1, supp_coeff_le_of_mvpoly_poly_lem_80 k.2⟩) F (Sum.elim x Empty.elim) _ (artin_galois_eq_lem_56 x)
      (IsMatrixDetNeZeroPred x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using witt_subspace_le_lem_48 hL.1 g 0
    exact Or.inl (abelian_heights_prop_lem_178 ((hL.1.1         h1).trans hg3) hE)
  right
  have matrix_eq_zero_lem_168 : ∀ o, matrixDetDef_4 (artin_galois_eq_lem_56 x) (IsMatrixDetNeZeroPred x) (matrixDef_10 o) ≠ 0 := fun o h => by
    have := matrix_det_prod_eq_lem_30 x hz o
    rw [← matrix_det_eq_lem_98 x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => matrixDef_10 (wittSubspaceDef_676 x v)) (fun w => matrixDef_10 (wittSubspaceDef_676 x w)) (fun _ => matrix_eq_zero_lem_168 _)
    (fun _ => matrix_eq_zero_lem_168 _)
  have h_eq_hyp_7448 : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (sum_eq_lem_2612 x) := by
    have : sum_eq_lem_2612 x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have h_step_hyp_61488 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      WittSubspaceNs1084.logNorm w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := witt_subspace_le_lem_1158
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), WittSubspaceNs1084.logNorm w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [fin_place_log_height_sum_exists_lem x hz])
  have val_fld_4718 : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (witt_subspace_le_lem_48 hL.1 g (finrank ℚ F))
    have h2 := abelian_heights_le_lem_890 hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      mvpoly_poly_le_lem_240 hL (k := 4) (by norm_num) _
    omega
  have h_le_hyp_1966 : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast val_fld_4718
  unfold wittSubspaceDef_390
  nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_1966 hD]

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
