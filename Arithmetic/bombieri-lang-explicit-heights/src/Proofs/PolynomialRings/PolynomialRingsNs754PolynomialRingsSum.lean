import Proofs.PolynomialRings.PolynomialRingsNs754ListsPolynomialRingsEq

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs754

open MvPolynomial V.SchemeSetting Module

theorem polynomial_rings_prop_of_sum_lem_44 {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem polynomial_rings_prop_of_prod_lem {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : ArtinGaloisNs2698} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) (hT : ∀ i ∈ T, i < N)

include core_arithmetic_eq_lem_15176 in
theorem polynomial_rings_lt_lem_228 : 0 < c.2.1.length := by
  by_contra h
  have h1 := core_arithmetic_eq_lem_15176.2.1
  rw [polynomial_rings_eq_zero_lem_338 c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (polynomialRingsDef_528 c N T η) (Derivation ℚ (polynomialRingsDef_528 c N T η) (polynomialRingsDef_528 c N T η)))
  (hδ : ∀ l a, δ l (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT a) = if l = a then 1 else 0)

include hδ in
theorem polynomial_rings_eq_lem_5222 (l : Fin T.length) (k : ℕ) : δ l (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT k) = if k = l then 1 else 0 := by
  unfold core_arithmetic_eq_lem_25240
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem polynomial_rings_eq_lem_3432 (hL : IsMvpolyPolyDerivIffPred) (l : Fin T.length) (j : ℕ) :
    IsCoreArithmeticEqPred10 c N T η (δ l (mvpolyPolySuppDef_10 c N T η j)) = c.MatrixLinearNs108 N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := core_arithmetic_eq_lem_15176.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (computable_eq_lem_6 (mvpolyPolySuppDef_10 c N T η j) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT)) = 0 :=
      inj_eq_lem_342 c N T η ((polynomial_rings_eq_lem_6384 core_arithmetic_eq_lem_15176 hT _ _).trans (hs0.trans (map_zero _).symm))
    have coeff_ne_zero_of_val_lem : (Q.tendsto_exists_lem 0).val (computable_eq_lem_6 (mvpolyPolySuppDef_10 c N T η j) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT)) ≠ 0 := fun e =>
      hs1 (by rw [← polynomial_rings_eq_lem_4550, ← polynomial_rings_eq_lem_6384 core_arithmetic_eq_lem_15176 hT, e, map_zero])
    have h := sum_mem_lem_1608 hL (δ l) (computable_eq_lem_6 (mvpolyPolySuppDef_10 c N T η j) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [polynomial_rings_lt_lem, polynomial_rings_eq_lem_34, polynomial_rings_eq_lem_5222 core_arithmetic_eq_lem_15176 hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (mvpolyPolySuppDef_10 c N T η j) = 0 - (Q.tendsto_exists_lem (l + 1)).val (computable_eq_lem_6 (mvpolyPolySuppDef_10 c N T η j) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT)) /
          (Q.tendsto_exists_lem 0).val (computable_eq_lem_6 (mvpolyPolySuppDef_10 c N T η j) (core_arithmetic_eq_lem_25240 core_arithmetic_eq_lem_15176 hT)) := by
        field_simp
        linear_combination (-1 : polynomialRingsDef_528 c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, polynomial_rings_eq_lem_6384, polynomial_rings_eq_lem_6384]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [core_arithmetic_eq_lem_25240, not_lt.2 hk]
  · rw [polynomial_rings_eq_zero_lem_284 c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← core_arithmetic_eq_lem_15176.2.2.1] at h3
    simp [ArtinGaloisNs2698.MatrixLinearNs108, List.getElem?_eq_none h3]

include hδ in
theorem polynomial_rings_eq_lem_3164 (hL : IsMvpolyPolyDerivIffPred) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.mvpolyPolyMvpolyDef N T η b I = IsCoreArithmeticEqPred10 c N T η
      (Matrix.of fun a l : Fin T.length => δ l (mvpolyPolySuppDef_10 c N T η (I.getD a 0) / mvpolyPolySuppDef_10 c N T η b)).det := by
  rw [RingHom.map_det]
  unfold ArtinGaloisNs2698.mvpolyPolyMvpolyDef
  congr 1
  ext a l
  have polynomial_rings_eq_lem_496 : c.artinGaloisDef_50 N T η b ≠ 0 := (core_arithmetic_eq_lem_15176.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, polynomial_rings_eq_lem_4550, polynomial_rings_eq_lem_3432 core_arithmetic_eq_lem_15176 hT δ hδ hL]
  field_simp

include hδ in
theorem matrix_eq_of_sum_prod_lem (hL : IsMvpolyPolyDerivIffPred) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    polynomialRingsDef_1020 c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : polynomialRingsDef_528 c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => mvpolyPolySuppDef_10 c N T η j / mvpolyPolySuppDef_10 c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (mvpolyPolySuppDef_10 c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / mvpolyPolySuppDef_10 c N T η b)).det := by
  apply inj_eq_lem_342 c N T η
  have h7 := core_arithmetic_eq_lem_15176.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have coeff_ne_zero_of_val_lem : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ coeff_ne_zero_of_val_lem).2 h7
  have log_height_le_lem_26 : IsCoreArithmeticEqPred10 c N T η ∘ (fun j => mvpolyPolySuppDef_10 c N T η j / mvpolyPolySuppDef_10 c N T η b) =
      fun j => c.artinGaloisDef_50 N T η j / c.artinGaloisDef_50 N T η b := by
    funext j
    simp [map_div₀]
  rw [polynomial_rings_eq_zero_lem_144, hf, map_sum, polynomial_rings_prop_of_sum_lem_44, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [polynomial_rings_prop_of_prod_lem, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, artin_galois_eq_lem_8756, log_height_le_lem_26]
  simp only [polynomial_rings_eq_lem_3164 core_arithmetic_eq_lem_15176 hT δ hδ hL hb, mul_assoc]

include core_arithmetic_eq_lem_15176 hT in
theorem polynomial_rings_eq_lem_896 (hL : IsMvpolyPolyDerivIffPred) (hg : ArtinGaloisNs1996 T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => polynomialRingsDef_1020 c N T η (i + 1) / polynomialRingsDef_1020 c N T η 0 := by
  set ρ := fun i : Fin T.length => polynomialRingsDef_1020 c N T η (i + 1) / polynomialRingsDef_1020 c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := polynomial_rings_eq_lem_6376 core_arithmetic_eq_lem_15176 hT hL hg
  have ht : ∀ l, IsAlgebraic S (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := core_arithmetic_eq_lem_15176.2.2.2.2.2.1 l l.2
    let y : ℕ → polynomialRingsDef_528 c N T η := IsCoreArithmeticExistsPred22 (List.range T.length) fun i => polynomialRingsDef_1020 c N T η (i + 1) / polynomialRingsDef_1020 c N T η 0
    have hy : IsCoreArithmeticEqPred10 c N T η ∘ y =
        IsCoreArithmeticExistsPred22 (List.range T.length) fun i => c.sum_eq_lem_32 N T η (i + 1) / c.sum_eq_lem_32 N T η 0 := by
      rw [polynomial_rings_eq_lem_1262 _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, polynomial_rings_eq_zero_lem_144]
    have ha : IsCoreArithmeticEqPred10 c N T η (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l) = IsCoreArithmeticExistsPred22 T η l := by
      rw [polynomial_rings_eq_lem_6560 _ _ l.2]
      rfl
    have zmodDef_48 : ∀ p : SearchProcedure, IsCoreArithmeticEqPred10 c N T η (p.val (computable_eq_lem_6 (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT l) y)) = p.val (computable_eq_lem_6 (IsCoreArithmeticExistsPred22 T η l)
        (IsCoreArithmeticExistsPred22 (List.range T.length) fun i => c.sum_eq_lem_32 N T η (i + 1) / c.sum_eq_lem_32 N T η 0)) := by
      intro p
      rw [artin_galois_eq_lem_8756, polynomial_rings_eq_zero_lem_10, hy, ha]
    refine polynomial_rings_prop_lem_1346 hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, polynomial_rings_lt_lem_208]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact inj_eq_lem_342 c N T η ((zmodDef_48 _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← zmodDef_48, h, map_zero]
  have halg : Algebra.IsAlgebraic S (polynomialRingsDef_528 c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end Arithmetic2.SearchHeights.PolynomialRingsNs754
