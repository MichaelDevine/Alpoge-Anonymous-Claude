module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldPlaceMatrixNeZero2
public import Proofs.NumberField.NumberFieldPlaceFinrank6
public import Proofs.Derivation.DerivationMvpolyMatrixEq7
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section AuxNs3655

variable {R : Type} [CommRing R]

private def aux_sym_10853 (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def auxDef_11055 (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem aux_eq_lem_5333 (x : Fin n → R) : aux_sym_10853 x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem aux_eq_lem_4552 (x : Fin n → R) (i : Fin n) :
    aux_sym_10853 x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem sum_eq_lem_592 (x : Fin n → R) : aux_sym_10853 x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem aux_eq_zero_lem_250 (s : Fin n) : auxDef_11055 (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem aux_eq_lem_16042 (s i : Fin n) :
    auxDef_11055 (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem aux_eq_lem_15059 (s : Fin n) : auxDef_11055 (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem aux_ne_lem_198 (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem aux_ne_lem_135 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem aux_lem_12401 {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem eq_of_ring_hom_lem_171 {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (aux_sym_10853 y j) = aux_sym_10853 (f ∘ y) j := by
  induction j using aux_lem_12401 <;> simp [map_sum]

end AuxNs3655

private def mvpolyDef_186 (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  aux_sym_10853 fun i => X (.inl i)

private theorem aeval_eq_lem_92 {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (mvpolyDef_186 n j) = aux_sym_10853 x j := by
  rw [mvpolyDef_186, ← AlgHom.coe_toRingHom, eq_of_ring_hom_lem_171]
  congr 1
  funext i
  simp

private theorem mvpoly_aeval_lem_37 {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (mvpolyDef_186 n j)) =
      auxDef_11055 s j := by
  unfold mvpolyDef_186
  induction j using aux_lem_12401 <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def aux_sym_288 (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def auxDef_9029 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  auxDef_11055 s k.1 / aux_sym_10853 x k.1 - auxDef_11055 s k.2 / aux_sym_10853 x k.2

private theorem matrix_det_eq_lem_36 (x : Fin n → F) (hx : ∀ j, aux_sym_10853 x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => auxDef_9029 x s (aux_sym_288 o c)).det * ∏ j, aux_sym_10853 x j =
      (if o = Fin.last _ then 1 else -1) * aux_sym_10853 x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, aux_sym_10853 x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have h_step_33477 : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have h_step_35208 : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using aux_lem_12401 with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false aux_ne_lem_135)]
    have hM : (Matrix.of fun s c => auxDef_9029 x s (aux_sym_288 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [auxDef_9029, aux_sym_288, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := AuxNs1561.matrix_det_eq_lem_42 n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, aux_eq_lem_5333]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => auxDef_9029 x s (aux_sym_288 i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [auxDef_9029, aux_sym_288, Matrix.of_apply]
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
    have h := AuxNs1561.matrix_det_eq_lem_42 n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, aux_eq_lem_4552]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (aux_ne_lem_198 i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => auxDef_9029 x s (aux_sym_288 (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [auxDef_9029, aux_sym_288, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := AuxNs1561.matrix_det_eq_lem_42 n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, sum_eq_lem_592, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem mvpoly_lem_226 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    aux_sym_388 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvpoly_sum_lem {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : aux_sym_388 g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      aux_sym_10678.AuxNs6472.aux_lem_10125 _ _
    change aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 _ ≤ _
    calc aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) +
            ∑ i, aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (X (f i) : MvPolynomial σ ℤ) :=
          (aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add_left (aux_sym_10678.AuxNs6472.sum_le_of_mvpoly_finset_lem_16 _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, aux_sym_10678.AuxNs6472.mvpoly_eq_lem_190]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem aux_lem_20392 {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    aux_sym_388 g (mvpolyDef_186 n j) := by
  unfold mvpolyDef_186
  induction j using aux_lem_12401 with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using mvpoly_lem_226 (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := mvpoly_sum_lem (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [sum_eq_lem_592]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 _ ≤ _
    rw [aux_sym_10678.AuxNs6472.eq_of_mvpoly_lem_133]
    exact hb.2

private theorem aux_lem_30530 {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : aux_sym_10853 x j = 0) : aux_sym_6190 e x := by
  revert hj
  induction j using aux_lem_12401 with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, mvpoly_lem_226 (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, mvpoly_sum_lem id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [sum_eq_lem_592, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem aux_le_lem_9836 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_le_lem_8078 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b ≤ G b := by
  have := aux_le_lem_9836 hG b
  nlinarith

private theorem aux_le_lem_615 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := aux_sym_3933 hG (g + d)
  have h2 := aux_le_lem_9836 hG (G (g + d))
  nlinarith

private theorem aux_le_lem_7166 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (aux_sym_3933 hL.1 b).le) hk) b).trans (hL.2 b)

private theorem aux_le_lem_9234 {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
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

private def aux_sym_177 (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  aux_sym_10853 x k.1 / aux_sym_10853 x k.2

private def auxDef_4171 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (auxDef_11055 s k.1 - auxDef_11055 s k.2 * aux_sym_177 x k) / aux_sym_10853 x k.2

private theorem matrix_det_lem_15 (x : Fin n → F) (hx : ∀ j, aux_sym_10853 x j ≠ 0) (o : Fin (n + 2)) :
    matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 o) =
      (Matrix.of fun s c => auxDef_9029 x s (aux_sym_288 o c)).det := by
  unfold matrixDetDef_2
  congr 1
  ext s c
  have h1 := hx (aux_sym_288 o c).1
  have h2 := hx (aux_sym_288 o c).2
  simp only [Matrix.of_apply, auxDef_4171, aux_sym_177, auxDef_9029]
  field_simp

private theorem log_sum_lem (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, aux_sym_10853 x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 o))) =
      Real.log (abv (aux_sym_10853 x o)) - ∑ j, Real.log (abv (aux_sym_10853 x j)) := by
  have h := congrArg abv (matrix_det_eq_lem_36 x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (aux_sym_10853 x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have aux_sym_5952 : abv (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 o)) =
      abv (aux_sym_10853 x o) / ∏ j, abv (aux_sym_10853 x j) := by
    rw [matrix_det_lem_15 x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [aux_sym_5952, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def aux_sym_6859 (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (aux_sym_10853 x j)).choose

private theorem i_sup_eq_lem_15 (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (aux_sym_10853 x j)) = f (aux_sym_10853 x (aux_sym_6859 x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (aux_sym_10853 x j)).choose_spec)
    (le_ciSup (f := fun j => f (aux_sym_10853 x j)) (Finite.bddAbove_range _) (aux_sym_6859 x f))

end Frames

section AuxNs2209

variable {F : Type} [Field F] [NumberField F]

private theorem sum_ne_of_place_lem (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (aux_sym_10853 x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using aux_lem_12401 with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [sum_eq_lem_592, map_neg_eq_map, h])

private theorem place_sum_le_lem (x : Fin n → F) (hx : ∀ j, aux_sym_10853 x j ≠ 0) :
    logHeight (aux_sym_10853 x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          AuxNs6103.aux_sym_4393 w ≤
      aux_sym_5267 (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x)) (fun I s => aux_sym_177 x (I s))
        (fun v => aux_sym_288 (aux_sym_6859 x v)) (fun w => aux_sym_288 (aux_sym_6859 x w)) := by
  classical
  obtain ⟨T, hT⟩ := AuxNs417.NumberFieldPlaceNs17.place_finset_ne_zero_of_number_field_lem (aux_sym_10853 x)
  have hunit : ∀ w ∉ T, ∀ j, w (aux_sym_10853 x j) = 1 := fun w hw j => hT w hw j (hx j)
  have h_step_19878 : ∀ (v : InfinitePlace F) o,
      Real.log (v (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 o))) =
        Real.log (v (aux_sym_10853 x o)) - ∑ j, Real.log (v (aux_sym_10853 x j)) :=
    fun v o => log_sum_lem v.1 x hx o
  have h_step_34225 : ∀ (w : FinitePlace F) o,
      Real.log (w (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 o))) =
        Real.log (w (aux_sym_10853 x o)) - ∑ j, Real.log (w (aux_sym_10853 x j)) :=
    fun w o => log_sum_lem w.1 x hx o
  have aux_sym_8200 : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (aux_sym_10853 x j)) +
      ∑ w ∈ T, Real.log (w (aux_sym_10853 x j)) = 0 :=
    fun j => AuxNs296.place_log_eq_zero_of_finset_lem _ (hx j) T fun w hw => hunit w hw j
  have h_step_3634 : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra h_step_41654
    rcases hw with h | ⟨i, h⟩
    · have := hunit w h_step_41654 (Fin.last _)
      rw [sum_eq_lem_592, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w h_step_41654 i.castSucc.succ)
  have h_step_54407 : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      AuxNs6103.aux_sym_4393 w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then AuxNs6103.aux_sym_4393 w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨h_step_3634 w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (aux_sym_10853 x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 (aux_sym_6859 x v)))) +
      ∑ w ∈ T, Real.log (w (matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 (aux_sym_6859 x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (aux_sym_10853 x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (aux_sym_10853 x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (aux_sym_10853 x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (aux_sym_10853 x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (aux_sym_10853 x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (aux_sym_10853 x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => aux_sym_8200 j
    rw [AuxNs417.NumberFieldPlaceNs17.place_log_eq_lem (aux_sym_10853 x) 0 (aux_eq_lem_5333 x) T hT]
    simp only [h_step_19878, h_step_34225, mul_sub, Finset.sum_sub_distrib, i_sup_eq_lem_15]
    linarith
  unfold aux_sym_5267
  rw [h_step_54407, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [aux_sym_177, map_div₀] at hs
        by_cases ha : w (aux_sym_10853 x (aux_sym_288 (aux_sym_6859 x w) s).1) = 1
        · refine absurd (sum_ne_of_place_lem x w (j := (aux_sym_288 (aux_sym_6859 x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (sum_ne_of_place_lem x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra h_step_41654
    apply hw
    have hnot : ¬∃ s, w (aux_sym_177 x (aux_sym_288 (aux_sym_6859 x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [aux_sym_177, map_div₀, hunit w h_step_41654, div_one]
    simp only [h_step_34225, hunit w h_step_41654, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end AuxNs2209

theorem aux_lem_20935 : auxDef_838 := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := aux_le_lem_7166 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, aux_sym_10853 x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := aux_sym_3933 hL.1 g
    have h2 := aux_sym_3933 hL.1 (G g)
    have h3 := aux_sym_3933 hL.1 (G (G g))
    exact Or.inl (aux_lem_30530 (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have aux_sym_7917 : ∀ j, aux_sym_388 ((g + 3) ^ 2)
      (mvpolyDef_186 n j) :=
    aux_lem_20392 (by nlinarith)
  have htan : AuxNs332 (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (mvpolyDef_186 n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (mvpolyDef_186 n k.2) * aux_sym_177 x k =
          aeval (Sum.elim x Empty.elim) (mvpolyDef_186 n k.1) := by
    intro k
    rw [aeval_eq_lem_92, aeval_eq_lem_92]
    have := hz k.2
    exact ⟨this, by rw [aux_sym_177]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (mvpolyDef_186 n k.2) *
          auxDef_4171 x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (mvpolyDef_186 n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (mvpolyDef_186 n k.2)) * aux_sym_177 x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mvpoly_aeval_lem_37, aeval_eq_lem_92]
    have := hz k.2
    unfold auxDef_4171
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => mvpolyDef_186 n k.1)
      (fun k => mvpolyDef_186 n k.2) hcard
      (fun i => i.elim) (fun k => ⟨aux_sym_7917 k.1, aux_sym_7917 k.2⟩) F (Sum.elim x Empty.elim) _ (aux_sym_177 x)
      (auxDef_4171 x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using aux_le_lem_615 hL.1 g 0
    exact Or.inl (aux_lem_7501 ((hL.1.1         h1).trans hg3) hE)
  right
  have aux_sym_5952 : ∀ o, matrixDetDef_2 (aux_sym_177 x) (auxDef_4171 x) (aux_sym_288 o) ≠ 0 := fun o h => by
    have := matrix_det_eq_lem_36 x hz o
    rw [← matrix_det_lem_15 x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => aux_sym_288 (aux_sym_6859 x v)) (fun w => aux_sym_288 (aux_sym_6859 x w)) (fun _ => aux_sym_5952 _)
    (fun _ => aux_sym_5952 _)
  have h_step_42719 : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (aux_sym_10853 x) := by
    have : aux_sym_10853 x ∘ Fin.castSucc = Fin.cons 1 x := by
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
  have h_step_54407 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      AuxNs6103.aux_sym_4393 w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := aux_le_lem_9234
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [place_sum_le_lem x hz])
  have aux_sym_7803 : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (aux_le_lem_615 hL.1 g (finrank ℚ F))
    have h2 := aux_le_lem_8078 hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      aux_le_lem_7166 hL (k := 4) (by norm_num) _
    omega
  have h_step_7246 : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast aux_sym_7803
  unfold auxDef_4561
  nlinarith [mul_le_mul_of_nonneg_right h_step_7246 hD]

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
