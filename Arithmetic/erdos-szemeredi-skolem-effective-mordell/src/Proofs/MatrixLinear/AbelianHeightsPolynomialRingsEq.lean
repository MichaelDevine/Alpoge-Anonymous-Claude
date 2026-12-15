module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PolynomialRingsNs810

namespace MatrixLinearNs2574

variable (matrix_linear_prop_lem_62 : MatrixLinearNs2574)
include matrix_linear_prop_lem_62

private lemma polynomial_rings_eq_lem_3380 (n : ℕ) (p q : PolynomialRingsNs810) :
    (add p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n + q.mvpolyPolyProdDef n := matrix_linear_prop_lem_62.1 n p q

private lemma polynomial_rings_eq_lem_1106 (n : ℕ) (p q : PolynomialRingsNs810) :
    (core_arithmetic_prop_lem_12 p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n - q.mvpolyPolyProdDef n := matrix_linear_prop_lem_62.2.1 n p q

private lemma polynomial_rings_eq_lem_7426 (n : ℕ) (p q : PolynomialRingsNs810) :
    (mul p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n * q.mvpolyPolyProdDef n := matrix_linear_prop_lem_62.2.2.1 n p q

private lemma abs_lt_lem_238 (n : ℕ) (p : PolynomialRingsNs810) (k : ℕ) :
    (pow p k).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n ^ k := matrix_linear_prop_lem_62.2.2.2.1 n p k

private lemma polynomial_rings_lt_lem_32 (n i : ℕ) (hi : i < n) : (polynomialRingsDef_42 i).mvpolyPolyProdDef n = X ⟨i, hi⟩ :=
  matrix_linear_prop_lem_62.2.2.2.2.2.1 n i hi

private lemma deriv_eq_of_mvpoly_poly_lem_198 (n i : ℕ) (hi : i < n) (p : PolynomialRingsNs810) :
    (PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem i p).mvpolyPolyProdDef n = MvPolynomial.pderiv ⟨i, hi⟩ (p.mvpolyPolyProdDef n) :=
  matrix_linear_prop_lem_62.2.2.2.2.2.2.1 n i hi p

private lemma sum_eq_lem_1904 (n : ℕ) (lam : List ℤ) (p : PolynomialRingsNs810) (h : lam.length = n) :
    (polynomialRingsDef_478 n lam p).mvpolyPolyProdDef n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.mvpolyPolyProdDef (n + 1)) :=
  matrix_linear_prop_lem_62.2.2.2.2.2.2.2.1 n lam p h

private lemma polynomial_rings_eq_lem_2234 (n : ℕ) (p : PolynomialRingsNs810) :
    (trunc n p).mvpolyPolyProdDef (n + 1) = rename Fin.castSucc (p.mvpolyPolyProdDef n) := matrix_linear_prop_lem_62.2.2.2.2.2.2.2.2.1 n p

private lemma polynomial_rings_eq_lem_3056 (n : ℕ) (l : List (PolynomialRingsNs810 × PolynomialRingsNs810)) :
    (polynomialRingsDef_58 l).mvpolyPolyProdDef n = (l.map fun x => x.1.mvpolyPolyProdDef n * x.2.mvpolyPolyProdDef n).sum :=
  matrix_linear_prop_lem_62.2.2.2.2.2.2.2.2.2.1 n l

private lemma coeff_iff_lem_82 (n : ℕ) (p q : PolynomialRingsNs810) : polynomialRingsDef_572 n p q = true ↔ p.mvpolyPolyProdDef n = q.mvpolyPolyProdDef n :=
  matrix_linear_prop_lem_62.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma matrix_linear_eq_lem_10922 (n : ℕ) (ok : ℕ → Bool) (p : PolynomialRingsNs810) (h : absDef_58 n ok p = true)
    (v : Fin n) (core_arithmetic_eq_lem_15176 : v ∈ (p.mvpolyPolyProdDef n).vars) : ok v = true :=
  matrix_linear_prop_lem_62.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v core_arithmetic_eq_lem_15176

private lemma matrix_linear_eq_zero_lem_556 {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (PolynomialRingsNs810 × PolynomialRingsNs810)) (h : ∀ p ∈ l, aeval x (p.2.mvpolyPolyProdDef n) = 0) :
    aeval x ((polynomialRingsDef_58 l).mvpolyPolyProdDef n) = 0 := by
  rw [matrix_linear_prop_lem_62.polynomial_rings_eq_lem_3056, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma sum_eq_lem_2278 {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (val_fld_4140 : lam.length = n) (x : Fin n → K) (p : PolynomialRingsNs810) :
    aeval x ((polynomialRingsDef_478 n lam p).mvpolyPolyProdDef n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.mvpolyPolyProdDef (n + 1)) := by
  rw [matrix_linear_prop_lem_62.sum_eq_lem_1904 n lam p val_fld_4140, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end MatrixLinearNs2574

namespace PolynomialRingsNs964

private structure DegAbsStruct (n : ℕ) (s : PolynomialRingsNs964) (ρ core_arithmetic_eq_lem_11594 : List PolynomialRingsNs810) : Prop where
  prop_fld_152 : s.mvpolyPolyDef_320.length = n
  val_fld_1988 : s.others.Nodup
  prop_fld_1760 : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  prop_fld_1872 : s.val_fld_4702.length = s.others.length
  prop_fld_2264 : absDef_58 (n + 1) (s.polynomialRingsDef_1224 n) s.leading = true
  abs_eq_fld_4 : absDef_58 (n + 1) (fun i => s.polynomialRingsDef_1224 n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  prop_fld_864 : absDef_58 (n + 1) (s.polynomialRingsDef_1224 n) s.denominator = true
  val_fld_856 :
    ∀ h ∈ s.val_fld_4702, absDef_58 (n + 1) (fun i => s.polynomialRingsDef_1224 n i || i == n) h = true
  discr_eq_fld_2 : absDef_58 (n + 1) (s.polynomialRingsDef_1224 n) s.discriminant = true
  artin_galois_eq_lem_1140 : polynomialRingsDef_572 (n + 1) (add (mul s.artin_galois_eq_lem_1140.1 (s.degDef_2 n))
    (mul s.artin_galois_eq_lem_1140.2 (PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem n (s.degDef_2 n)))) s.discriminant = true
  prop_fld_994 : polynomialRingsDef_572 (n + 1) (mul s.leading s.artinGaloisDef_70.1) s.delta = true
  matrix_linear_eq_of_matrix_det_lem_2 : polynomialRingsDef_572 (n + 1) (mul s.denominator s.artinGaloisDef_70.2.1) s.delta = true
  discr_eq_fld : polynomialRingsDef_572 (n + 1) (mul s.discriminant s.artinGaloisDef_70.2.2.1) s.delta = true
  witt_subspace_eq_of_sum_lem_10 : polynomialRingsDef_572 (n + 1) (mul (mul (PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem n (s.degDef_2 n))
    (pow s.denominator s.others.length)) s.artinGaloisDef_70.2.2.2) s.delta = true
  prop_fld_252 : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    polynomialRingsDef_572 (n + 1) (mul s.delta x.1) (polynomialRingsDef_58 (x.2.zip (s.equations n))) = true
  prop_fld_512 : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = core_arithmetic_eq_lem_11594.length ∧
    polynomialRingsDef_572 n (mul (pow (polynomialRingsDef_478 n s.mvpolyPolyDef_320 s.delta) s.val_fld_1352)
      (pow (polynomialRingsDef_478 n s.mvpolyPolyDef_320 x.1) s.val_fld_1352))
      (add (polynomialRingsDef_58 (x.2.1.zip ρ)) (polynomialRingsDef_58 (x.2.2.zip core_arithmetic_eq_lem_11594))) = true

private lemma matrix_linear_prop_lem_302 {n : ℕ} {s : PolynomialRingsNs964} {ρ core_arithmetic_eq_lem_11594 : List PolynomialRingsNs810}
    (h : s.check n ρ core_arithmetic_eq_lem_11594 = true) : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, core_arithmetic_eq_lem_23628⟩, h7⟩, h_dvd_hyp_98⟩, h_eq_hyp_32⟩, h_step_hyp_48100⟩, h_step_hyp_13094⟩, h12⟩,
    h13⟩, h_step_hyp_27294⟩, h_norm_lt_hyp_10⟩, h_norm_lt_hyp_22⟩, h_le_hyp_4630⟩, h_step_hyp_41014⟩, h_eq_hyp_1574⟩, h_le_hyp_11598⟩ := h
  exact ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10, h_norm_lt_hyp_22, h_le_hyp_4630, h_step_hyp_41014, h_eq_hyp_1574,
    fun x hx => ⟨(h_le_hyp_11598 x hx).1.1, (h_le_hyp_11598 x hx).1.2, (h_le_hyp_11598 x hx).2⟩⟩

variable (n : ℕ) (s : PolynomialRingsNs964)

private lemma matrix_linear_iff_lem_1150 (i : ℕ) : s.polynomialRingsDef_1224 n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [polynomialRingsDef_1224, h]

private def IsMatrixLinearIffPred30 : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.polynomialRingsDef_1224 n i = false

private lemma matrix_linear_iff_lem_744 (i : Fin (n + 1)) :
    i ∈ s.IsMatrixLinearIffPred30 n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [IsMatrixLinearIffPred30, matrix_linear_iff_lem_1150]

private lemma matrix_linear_mem_lem_2226 : Fin.last n ∈ s.IsMatrixLinearIffPred30 n :=
  (matrix_linear_iff_lem_744 n s _).2 (Or.inl (Fin.val_last n))

private def matrixLinearDef_1240 (i : ℕ) : PolynomialRingsNs810 :=
  if i = n then s.degDef_2 n
  else core_arithmetic_prop_lem_12 (mul s.denominator (polynomialRingsDef_42 i)) (s.val_fld_4702.getD (s.others.idxOf i) [])

variable {n s} {ρ core_arithmetic_eq_lem_11594 : List PolynomialRingsNs810}

private lemma matrix_linear_mem_lem_2482 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) {i : ℕ} (hi : i ∈ s.others) :
    s.val_fld_4702.getD (s.others.idxOf i) [] ∈ s.val_fld_4702 := by
  have hk : s.others.idxOf i < s.val_fld_4702.length := by
    rw [hc.prop_fld_1872]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (matrix_linear_prop_lem_62 : MatrixLinearNs2574)
include matrix_linear_prop_lem_62

private lemma matrix_linear_mem_lem_404 {p : PolynomialRingsNs810} (h : absDef_58 (n + 1) (s.polynomialRingsDef_1224 n) p = true) :
    ∀ v ∈ (p.mvpolyPolyProdDef (n + 1)).vars, v ∉ s.IsMatrixLinearIffPred30 n := by
  intro v core_arithmetic_eq_lem_15176 hmem
  have := matrix_linear_prop_lem_62.matrix_linear_eq_lem_10922 (n + 1) _ p h v core_arithmetic_eq_lem_15176
  simp only [IsMatrixLinearIffPred30, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma matrix_linear_mem_of_abs_lem_10 {p : PolynomialRingsNs810}
    (h : absDef_58 (n + 1) (fun i => s.polynomialRingsDef_1224 n i || i == n) p = true) :
    ∀ v ∈ (p.mvpolyPolyProdDef (n + 1)).vars, v ∉ s.IsMatrixLinearIffPred30 n ∨ v = Fin.last n := by
  intro v core_arithmetic_eq_lem_15176
  have := matrix_linear_prop_lem_62.matrix_linear_eq_lem_10922 (n + 1) _ p h v core_arithmetic_eq_lem_15176
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [IsMatrixLinearIffPred30, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma deg_eq_lem_108 :
    (s.degDef_2 n).mvpolyPolyProdDef (n + 1) =
      s.leading.mvpolyPolyProdDef (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.mvpolyPolyProdDef (n + 1) := by
  rw [degDef_2, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_3380, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.abs_lt_lem_238,
    matrix_linear_prop_lem_62.polynomial_rings_lt_lem_32 (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma polynomial_rings_mem_lem_200 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) :
    ∀ v ∈ ((s.degDef_2 n).mvpolyPolyProdDef (n + 1)).vars,
      v ∉ s.IsMatrixLinearIffPred30 n ∨ v = Fin.last n := by
  intro v core_arithmetic_eq_lem_15176
  rw [deg_eq_lem_108 matrix_linear_prop_lem_62] at core_arithmetic_eq_lem_15176
  rcases Finset.mem_union.1 (vars_add_subset _ _ core_arithmetic_eq_lem_15176) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (matrix_linear_mem_lem_404 matrix_linear_prop_lem_62 hc.prop_fld_2264 v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact matrix_linear_mem_of_abs_lem_10 matrix_linear_prop_lem_62 hc.abs_eq_fld_4 v h

omit matrix_linear_prop_lem_62 in
private lemma matrix_linear_eq_lem_8094 :
    (s.matrixLinearDef_1240 n (Fin.last n : ℕ)).mvpolyPolyProdDef (n + 1) =
      (s.degDef_2 n).mvpolyPolyProdDef (n + 1) := by
  rw [matrixLinearDef_1240]
  simp only [Fin.val_last, ↓reduceIte]

private lemma matrix_linear_eq_lem_9122 (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.matrixLinearDef_1240 n i).mvpolyPolyProdDef (n + 1) = s.denominator.mvpolyPolyProdDef (n + 1) * X i -
      (s.val_fld_4702.getD (s.others.idxOf (i : ℕ)) []).mvpolyPolyProdDef (n + 1) := by
  rw [matrixLinearDef_1240]
  simp only [hi, ↓reduceIte]
  rw [matrix_linear_prop_lem_62.polynomial_rings_eq_lem_1106, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.polynomial_rings_lt_lem_32 (n + 1) i i.isLt, Fin.eta]

private lemma matrix_linear_mem_lem_2528 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) (i : Fin (n + 1))
    (hi : i ∈ s.IsMatrixLinearIffPred30 n) :
    ∀ v ∈ ((s.matrixLinearDef_1240 n i).mvpolyPolyProdDef (n + 1)).vars,
      v ∉ s.IsMatrixLinearIffPred30 n ∨ v = Fin.last n ∨ v = i := by
  intro v core_arithmetic_eq_lem_15176
  by_cases core_arithmetic_prop_lem_2620 : (i : ℕ) = n
  · rw [matrixLinearDef_1240] at core_arithmetic_eq_lem_15176
    simp only [core_arithmetic_prop_lem_2620, ↓reduceIte] at core_arithmetic_eq_lem_15176
    rcases polynomial_rings_mem_lem_200 matrix_linear_prop_lem_62 hc v core_arithmetic_eq_lem_15176 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((matrix_linear_iff_lem_744 n s i).1 hi).resolve_left core_arithmetic_prop_lem_2620
    rw [matrix_linear_eq_lem_9122 matrix_linear_prop_lem_62 i core_arithmetic_prop_lem_2620] at core_arithmetic_eq_lem_15176
    rcases Finset.mem_union.1 ((vars_sub_subset ..) core_arithmetic_eq_lem_15176) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (matrix_linear_mem_lem_404 matrix_linear_prop_lem_62 hc.prop_fld_864 v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases matrix_linear_mem_of_abs_lem_10 matrix_linear_prop_lem_62
        (hc.val_fld_856 _ (matrix_linear_mem_lem_2482 hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma deriv_eq_lem_766 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) (i : Fin (n + 1))
    (hi : i ∈ s.IsMatrixLinearIffPred30 n) (core_arithmetic_prop_lem_2620 : (i : ℕ) ≠ n) :
    pderiv i ((s.matrixLinearDef_1240 n i).mvpolyPolyProdDef (n + 1)) = s.denominator.mvpolyPolyProdDef (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((matrix_linear_iff_lem_744 n s i).1 hi).resolve_left core_arithmetic_prop_lem_2620
  have coeff_ne_zero_of_val_lem : i ≠ Fin.last n := fun h => core_arithmetic_prop_lem_2620 (by rw [h, Fin.val_last])
  rw [matrix_linear_eq_lem_9122 matrix_linear_prop_lem_62 i core_arithmetic_prop_lem_2620, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => matrix_linear_mem_lem_404 matrix_linear_prop_lem_62 hc.prop_fld_864
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (matrix_linear_mem_of_abs_lem_10 matrix_linear_prop_lem_62
      (hc.val_fld_856 _ (matrix_linear_mem_lem_2482 hc hmem)) i h).elim (· hi) coeff_ne_zero_of_val_lem)]
  simp

omit matrix_linear_prop_lem_62 in
private lemma card_le_lem_322 :
    (s.IsMatrixLinearIffPred30 n).card ≤ s.others.length + 1 := by
  calc (s.IsMatrixLinearIffPred30 n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (matrix_linear_iff_lem_744 n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma matrix_det_deriv_dvd_lem (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) :
    (Matrix.of fun i j : s.IsMatrixLinearIffPred30 n =>
      pderiv (j : Fin (n + 1)) ((s.matrixLinearDef_1240 n (i : Fin (n + 1))).mvpolyPolyProdDef (n + 1))).det ∣
      s.delta.mvpolyPolyProdDef (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.IsMatrixLinearIffPred30 n := ⟨Fin.last n, matrix_linear_mem_lem_2226 n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.IsMatrixLinearIffPred30 n)),
        Matrix.of (fun i j : s.IsMatrixLinearIffPred30 n =>
          pderiv (j : Fin (n + 1)) ((s.matrixLinearDef_1240 n (i : Fin (n + 1))).mvpolyPolyProdDef (n + 1))) i i =
          s.denominator.mvpolyPolyProdDef (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have core_arithmetic_prop_lem_2620 : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact deriv_eq_lem_766 matrix_linear_prop_lem_62 hc i i.2 core_arithmetic_prop_lem_2620
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have artin_galois_exists_of_submodule_matrix_lem := (matrix_linear_prop_lem_62.coeff_iff_lem_82 _ _ _).1 hc.witt_subspace_eq_of_sum_lem_10
    rw [matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.abs_lt_lem_238,
      matrix_linear_prop_lem_62.deriv_eq_of_mvpoly_poly_lem_198 (n + 1) n (Nat.lt_succ_self n)] at artin_galois_exists_of_submodule_matrix_lem
    have hG : Matrix.of (fun i j : s.IsMatrixLinearIffPred30 n =>
        pderiv (j : Fin (n + 1)) ((s.matrixLinearDef_1240 n (i : Fin (n + 1))).mvpolyPolyProdDef (n + 1))) a a =
        pderiv (Fin.last n) ((s.degDef_2 n).mvpolyPolyProdDef (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [matrix_linear_eq_lem_8094]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ artin_galois_exists_of_submodule_matrix_lem)
    have := card_le_lem_322 (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have h_lt_hyp_1624 : (j : Fin (n + 1)) < i := hji
    rcases matrix_linear_mem_lem_2528 matrix_linear_prop_lem_62 hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ h_lt_hyp_1624.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ h_lt_hyp_1624) (lt_irrefl _)

private def mvpolyPolyIdealDef_4 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) : WittSubspaceNs72 (Fin (n + 1)) where
  dependent := s.IsMatrixLinearIffPred30 n
  eqn i := (s.matrixLinearDef_1240 n (i : Fin (n + 1))).mvpolyPolyProdDef (n + 1)
  Δ := s.delta.mvpolyPolyProdDef (n + 1)
  matrix_det_dvd_fld := matrix_det_deriv_dvd_lem matrix_linear_prop_lem_62 hc

private lemma matrix_linear_dvd_lem_78 {p q : PolynomialRingsNs810} (h : polynomialRingsDef_572 (n + 1) (mul p q) s.delta = true) :
    p.mvpolyPolyProdDef (n + 1) ∣ s.delta.mvpolyPolyProdDef (n + 1) := by
  rw [matrix_linear_prop_lem_62.coeff_iff_lem_82, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426] at h
  exact Dvd.intro _ h

private lemma matrix_linear_eq_lem_5944 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) :
    (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).Δ = s.delta.mvpolyPolyProdDef (n + 1) := rfl

private lemma matrix_linear_eq_lem_13328 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594)
    (i : (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).dependent) :
    (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).eqn i = (s.matrixLinearDef_1240 n (i : Fin (n + 1))).mvpolyPolyProdDef (n + 1) := rfl

private def matrixLinearDef_952 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) :
    (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).MvpolyPolyStruct100 where
  tower := Fin.last n
  convex_measure_eventually_lem_12 := matrix_linear_mem_lem_2226 n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.mvpolyPolyProdDef (n + 1)
  remainder := s.remainder.mvpolyPolyProdDef (n + 1)
  deg_eq_fld := by
    change (s.matrixLinearDef_1240 n (Fin.last n : ℕ)).mvpolyPolyProdDef (n + 1) = _
    rw [matrix_linear_eq_lem_8094, deg_eq_lem_108 matrix_linear_prop_lem_62]
  deg_lt_fld := matrix_linear_prop_lem_62.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  prop_fld_638 := by
    change ∀ v ∈ ((s.matrixLinearDef_1240 n (Fin.last n : ℕ)).mvpolyPolyProdDef (n + 1)).vars, _
    rw [matrix_linear_eq_lem_8094]
    exact polynomial_rings_mem_lem_200 matrix_linear_prop_lem_62 hc
  prop_fld_84 := matrix_linear_mem_lem_404 matrix_linear_prop_lem_62 hc.prop_fld_2264
  denominator := s.denominator.mvpolyPolyProdDef (n + 1)
  prop_fld_316 := matrix_linear_mem_lem_404 matrix_linear_prop_lem_62 hc.prop_fld_864
  mvpolyPolyMvpolyDef_170 x := (s.val_fld_4702.getD (s.others.idxOf (x : ℕ)) []).mvpolyPolyProdDef (n + 1)
  prop_fld_1594 x hx coeff_ne_zero_of_val_lem := matrix_linear_mem_of_abs_lem_10 matrix_linear_prop_lem_62 (hc.val_fld_856 _
    (matrix_linear_mem_lem_2482 hc (((matrix_linear_iff_lem_744 n s x).1 hx).resolve_left
      fun h => coeff_ne_zero_of_val_lem (Fin.ext (by rw [h, Fin.val_last])))))
  prop_fld_1286 x hx := matrix_linear_eq_lem_9122 matrix_linear_prop_lem_62 x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.mvpolyPolyProdDef (n + 1)
  discr_mem_fld := matrix_linear_mem_lem_404 matrix_linear_prop_lem_62 hc.discr_eq_fld_2
  wittSubspaceDef_508 := s.artin_galois_eq_lem_1140.1.mvpolyPolyProdDef (n + 1)
  IsCoprimeAbsNeZeroPred6 := s.artin_galois_eq_lem_1140.2.mvpolyPolyProdDef (n + 1)
  artin_galois_eq_lem_1140 := by
    have h := (matrix_linear_prop_lem_62.coeff_iff_lem_82 _ _ _).1 hc.artin_galois_eq_lem_1140
    rw [matrix_linear_prop_lem_62.polynomial_rings_eq_lem_3380, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426,
      matrix_linear_prop_lem_62.deriv_eq_of_mvpoly_poly_lem_198 (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.matrixLinearDef_1240 n (Fin.last n : ℕ)).mvpolyPolyProdDef (n + 1) +
      _ * pderiv (Fin.last n) ((s.matrixLinearDef_1240 n (Fin.last n : ℕ)).mvpolyPolyProdDef (n + 1)) = _
    rw [matrix_linear_eq_lem_8094]
    exact h
  val_fld_3820 := matrix_linear_dvd_lem_78 matrix_linear_prop_lem_62 hc.prop_fld_994
  val_fld_5818 := matrix_linear_dvd_lem_78 matrix_linear_prop_lem_62 hc.matrix_linear_eq_of_matrix_det_lem_2
  discr_dvd_fld := matrix_linear_dvd_lem_78 matrix_linear_prop_lem_62 hc.discr_eq_fld

omit matrix_linear_prop_lem_62 in
private lemma matrix_linear_mem_lem_1156 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) (i : Fin (n + 1))
    (hi : i ∈ s.IsMatrixLinearIffPred30 n) : s.matrixLinearDef_1240 n i ∈ s.equations n := by
  by_cases core_arithmetic_prop_lem_2620 : (i : ℕ) = n
  · rw [matrixLinearDef_1240]
    simp only [core_arithmetic_prop_lem_2620, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((matrix_linear_iff_lem_744 n s i).1 hi).resolve_left core_arithmetic_prop_lem_2620
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.val_fld_4702.length := hc.prop_fld_1872 ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.val_fld_4702).length := by
      rw [List.length_zip]; omega
    rw [matrixLinearDef_1240]
    simp only [core_arithmetic_prop_lem_2620, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit matrix_linear_prop_lem_62 in
private lemma matrix_linear_exists_lem_752 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) {e : PolynomialRingsNs810}
    (he : e ∈ s.equations n) : ∃ i ∈ s.IsMatrixLinearIffPred30 n, s.matrixLinearDef_1240 n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, matrix_linear_mem_lem_2226 n s, ?_⟩
    rw [matrixLinearDef_1240]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have schemes_curves_mem_lem_272 : k < s.others.length := by rw [List.length_zip] at hk; omega
    have core_arithmetic_eq_lem_1694 : k < s.val_fld_4702.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.prop_fld_1760 _ (List.getElem_mem schemes_curves_mem_lem_272)
    refine ⟨⟨s.others[k], by omega⟩,
      (matrix_linear_iff_lem_744 n s _).2 (Or.inr (List.getElem_mem schemes_curves_mem_lem_272)), ?_⟩
    rw [matrixLinearDef_1240]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.val_fld_1988.idxOf_getElem k schemes_curves_mem_lem_272]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem core_arithmetic_eq_lem_1694, Option.getD_some]

private lemma ideal_mem_lem_178 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) (j : Fin ρ.length) :
    (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).Δ * rename Fin.castSucc ((ρ.get j).mvpolyPolyProdDef n) ∈
      Ideal.span (Set.range (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.prop_fld_252]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [matrix_linear_prop_lem_62.coeff_iff_lem_82] at h
  simp only [List.getElem_zip, List.getElem_map, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_2234,
    matrix_linear_prop_lem_62.polynomial_rings_eq_lem_3056] at h
  change s.delta.mvpolyPolyProdDef (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, h_eq_hyp_2712⟩ := matrix_linear_exists_lem_752 hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.matrixLinearDef_1240 n i).mvpolyPolyProdDef (n + 1) = _
  rw [h_eq_hyp_2712]

private lemma matrix_linear_prop_lem_868 (hc : s.DegAbsStruct n ρ core_arithmetic_eq_lem_11594) {b : ℕ} (hb : s.size n ≤ b) :
    (mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 hc).AbelianHeightsNs38 b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.mvpolyPolyProdDef (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.mvpolyPolyProdDef (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := PolynomialRingsNs810.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (PolynomialRingsNs810.size (n + 1))).sum ≤ b := by
      unfold PolynomialRingsNs964.size at hb; omega
    obtain ⟨hd, h_step_hyp_40776⟩ := matrix_linear_prop_lem_62.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (h_step_hyp_40776 a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (matrix_linear_mem_lem_1156 hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold PolynomialRingsNs964.size at hb
  omega

omit matrix_linear_prop_lem_62 in
private lemma abs_le_lem_626 {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.mvpolyPolyDef_320.getD l 0| ≤ b := by
  have h : (s.mvpolyPolyDef_320.getD l 0).natAbs ≤ (s.mvpolyPolyDef_320.map Int.natAbs).sum := by
    by_cases hl : l < s.mvpolyPolyDef_320.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold PolynomialRingsNs964.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.mvpolyPolyDef_320.getD l 0).natAbs ≤ b by omega)

end PolynomialRingsNs964

theorem matrix_linear_eq_lem_11148 : IsPolynomialRingsEqPred696 := by
  classical
  intro matrix_linear_prop_lem_62 n ρ c h_step_hyp_32764
  simp only [polynomialRingsDef_890, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h_step_hyp_32764
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, coreArithmeticDef_2274⟩, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_32764
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).DegAbsStruct n ρ ((c.1.map (PolynomialRingsNs964.polynomialRingsDef_624 n)).take t) := by
    intro t
    have h := core_arithmetic_eq_lem_7230 t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact PolynomialRingsNs964.matrix_linear_prop_lem_302 h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ polynomialRingsDef_834 n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := PolynomialRingsNs964.size n) (List.get_mem c.1 t))
    unfold polynomialRingsDef_834
    omega
  refine ⟨fun t => PolynomialRingsNs964.mvpolyPolyIdealDef_4 matrix_linear_prop_lem_62 (hc t),
    fun t l => (c.1.get t).mvpolyPolyDef_320.getD l 0, fun t => ⟨⟨PolynomialRingsNs964.matrixLinearDef_952 matrix_linear_prop_lem_62 (hc t)⟩,
      PolynomialRingsNs964.matrix_linear_prop_lem_868 matrix_linear_prop_lem_62 (hc t) (hsize t),
      fun l => PolynomialRingsNs964.abs_le_lem_626 (hsize t) l⟩,
    fun t j => PolynomialRingsNs964.ideal_mem_lem_178 matrix_linear_prop_lem_62 (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.mvpolyPolyProdDef n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].polynomialRingsDef_624 n).mvpolyPolyProdDef n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((matrix_linear_prop_lem_62.coeff_iff_lem_82 _ _ _).1 coreArithmeticDef_2274)
    rw [matrix_linear_prop_lem_62.polynomial_rings_eq_lem_3380, map_add,
      matrix_linear_prop_lem_62.matrix_linear_eq_zero_lem_556 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      matrix_linear_prop_lem_62.matrix_linear_eq_zero_lem_556 x _ ?_, matrix_linear_prop_lem_62.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, coeff_ne_zero_of_val_lem, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].polynomialRingsDef_624 n).mvpolyPolyProdDef n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].polynomialRingsDef_624 n).mvpolyPolyProdDef n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((polynomialRingsDef_478 n (c.1.get ⟨t, ht⟩).mvpolyPolyDef_320
      (c.1.get ⟨t, ht⟩).delta).mvpolyPolyProdDef n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact coeff_ne_zero_of_val_lem
  have val_fld_4140 := hct.prop_fld_152
  have h_mem_hyp_4206 : ∀ e ∈ (c.1.map (PolynomialRingsNs964.polynomialRingsDef_624 n)).take t,
      aeval x (e.mvpolyPolyProdDef n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact artin_galois_exists_of_submodule_matrix_lem k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).mvpolyPolyDef_320.getD (l : ℕ) 0 : K) * x l) x)
          (e.mvpolyPolyProdDef (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.prop_fld_512]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((matrix_linear_prop_lem_62.coeff_iff_lem_82 _ _ _).1 h)
      rw [matrix_linear_prop_lem_62.polynomial_rings_eq_lem_7426, matrix_linear_prop_lem_62.abs_lt_lem_238, matrix_linear_prop_lem_62.abs_lt_lem_238, matrix_linear_prop_lem_62.polynomial_rings_eq_lem_3380, map_mul, map_pow,
        map_pow, map_add,
        matrix_linear_prop_lem_62.matrix_linear_eq_zero_lem_556 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        matrix_linear_prop_lem_62.matrix_linear_eq_zero_lem_556 x _ (fun p hp => h_mem_hyp_4206 _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [matrix_linear_prop_lem_62.sum_eq_lem_2278 val_fld_4140, List.getElem_zip] at h''
        exact h''
    intro i
    rw [PolynomialRingsNs964.matrix_linear_eq_lem_13328]
    exact heq _ (PolynomialRingsNs964.matrix_linear_mem_lem_1156 hct i i.2)
  · beta_reduce
    rw [PolynomialRingsNs964.matrix_linear_eq_lem_5944, ← matrix_linear_prop_lem_62.sum_eq_lem_2278 val_fld_4140]
    exact hne'

end Arithmetic2.AbelianHeights
