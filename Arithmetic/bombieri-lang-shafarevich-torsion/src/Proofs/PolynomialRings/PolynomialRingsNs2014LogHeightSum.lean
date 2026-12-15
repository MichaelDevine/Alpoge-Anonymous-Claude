import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.WittSubspace.GInfPlaceProd
import Proofs.ArtinGalois.PolynomialRingsNs1996Zmod58
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.ArtinGalois.ArtinGaloisNs240AbsNeZero
import Proofs.CoreArithmetic.CCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CCoreArithmeticEqPart4
import Proofs.WittSubspace.WittSubspaceNs944LogHeightFinrank
import Proofs.MatrixLinear.MatrixLinearNs530MvpolyPolyLe
import Proofs.MatrixLinear.MatrixLinearNs1422SuppSum
import Proofs.AbelianHeights.AbelianHeightsNs328LogHeightLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open IntermediateField Polynomial Height

noncomputable section

theorem log_height_sum_le_lem_34 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_sum_le_lem_36 (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem log_height_le_lem_34 {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem log_height_log_sum_le_lem_2 {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ mvpolyPolyAbsDef_78, logHeight₁ (A mvpolyPolyAbsDef_78) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have h_le_hyp_5840 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_of_sum_lem_12 d hd r hr y h
  have h_lt_hyp_842 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) h_le_hyp_5840
  rw [Real.log_mul (pow_ne_zero _ h_lt_hyp_842) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := log_height_sum_le_lem_34 A
  have h4 := log_height_le_lem_34 δ φ
  linarith

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open IntermediateField Polynomial Height

noncomputable section

theorem poly_eq_lem_314 (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem core_arithmetic_eq_lem_23758 : TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs1640 := by
  intro G δ halg IsPolyCoeffNatDegLePred6
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      AbelianHeightsNs446.affineHeight ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ witt_subspace_prop_of_mvpoly_poly_lem_138 coeff_ne_zero_of_val_lem
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have h_step_hyp_40776 : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (IsPolyCoeffNatDegLePred6 i))]
  have hfy : f.eval y = 0 := by rw [← poly_eq_lem_314]; exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_35008 : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h_step_hyp_49946 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h_step_hyp_49946
    rw [hC, Polynomial.eval_C] at hfy
    apply coeff_ne_zero_of_val_lem
    rw [hC, hfy, map_zero]
  have h_step_hyp_888 : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L h_mvpoly_poly_hyp_50 h_ideal_mem_hyp_64 n
    by_cases hn : n ≤ G.natDegree
    · rw [h_step_hyp_40776]
      exact sum_mem fun j hj => mul_mem (h_ideal_mem_hyp_64 n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem h_mvpoly_poly_hyp_50 _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun mvpolyPolyAbsDef_78 : ℕ × ℕ => (G.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2))
  have h_mem_hyp_3218 : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨mvpolyPolyAbsDef_78, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have h_step_hyp_29812 : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun mvpolyPolyAbsDef_78 : ℕ × ℕ => (G.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2) hij))
  obtain ⟨artinGaloisDef_144, hF0, hm0⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_mem_lem_220 T h_mem_hyp_3218
  have h_step_hyp_47550 : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_144 := Algebra.IsAlgebraic.of_finite ℚ artinGaloisDef_144
    have hlift : f ∈ Polynomial.lifts (algebraMap artinGaloisDef_144 ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, h_step_hyp_888 artinGaloisDef_144 (hm0 φ (Finset.mem_insert_self _ _)) (h_step_hyp_29812 artinGaloisDef_144 hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply coeff_ne_zero_of_val_lem
      rw [← hg, Polynomial.map_zero]
    have h_step_hyp_4280 : IsAlgebraic artinGaloisDef_144 y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ h_step_hyp_4280
  obtain ⟨F, hF, hm⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_mem_lem_220 (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h_step_hyp_47550
    · exact h_mem_hyp_3218 z hz)
  have : NumberField F := {}
  have h_le_hyp_7224 : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have constantH := h_step_hyp_29812 F h_le_hyp_7224
  set d := f.natDegree with h_diff_on_diff_hyp_6
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun mvpolyPolyAbsDef_78 =>
    ⟨(G.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2, constantH _ (hA1 mvpolyPolyAbsDef_78.1) _ (hA2 mvpolyPolyAbsDef_78.2)⟩
  let φ' : F := ⟨φ, h_le_hyp_7224 φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have artin_galois_le_lem_3434 : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, h_step_hyp_40776, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := artin_galois_le_lem_3434 (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact coeff_ne_zero_of_val_lem (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, artin_galois_le_lem_3434]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := log_height_log_sum_le_lem_2 d δ hd A φ' y' hr hsum
  rw [TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.finrank_eq_lem_50 F] at hL
  have hn := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.finrank_lt_lem_70 F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with h_step_hyp_60768
  have hy : AbelianHeightsNs446.affineHeight y = logHeight₁ y' / n := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_finrank_eq_lem_72 F y'
  have h_ne_zero_hyp_700 : AbelianHeightsNs446.affineHeight φ = logHeight₁ φ' / n := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_finrank_eq_lem_72 F φ'
  have h_step_hyp_20170 : ∀ mvpolyPolyAbsDef_78, AbelianHeightsNs446.affineHeight ((G.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2) = logHeight₁ (A mvpolyPolyAbsDef_78) / n :=
    fun mvpolyPolyAbsDef_78 => TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_finrank_eq_lem_72 F (A mvpolyPolyAbsDef_78)
  have key : AbelianHeightsNs446.affineHeight y ≤ Real.log d + Real.log (δ + 1) +
      ∑ mvpolyPolyAbsDef_78 : Fin (d + 1) × Fin (δ + 1), AbelianHeightsNs446.affineHeight ((G.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2) + δ * AbelianHeightsNs446.affineHeight φ := by
    rw [hy, h_ne_zero_hyp_700, Finset.sum_congr rfl (fun mvpolyPolyAbsDef_78 _ => h_step_hyp_20170 mvpolyPolyAbsDef_78), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ mvpolyPolyAbsDef_78, logHeight₁ (A mvpolyPolyAbsDef_78) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ mvpolyPolyAbsDef_78, logHeight₁ (A mvpolyPolyAbsDef_78)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have h_log_le_hyp_836 : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast h_step_hyp_35008
    linarith
  have h_sum_hyp_90 : ∑ mvpolyPolyAbsDef_78 : Fin (d + 1) × Fin (δ + 1), AbelianHeightsNs446.affineHeight ((G.coeff mvpolyPolyAbsDef_78.1).coeff mvpolyPolyAbsDef_78.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        AbelianHeightsNs446.affineHeight ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), AbelianHeightsNs446.affineHeight ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), AbelianHeightsNs446.affineHeight ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => AbelianHeightsNs446.affineHeight ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), AbelianHeightsNs446.affineHeight ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ (halg _ _)
  linarith

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open TensorLiouvilleNs66

noncomputable section

theorem ideal_mem_lem_20 (z : PolynomialRingsNs360.AlgebraicNumbers) : IsAlgebraic ℚ (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem polynomial_rings_mem_of_ideal_lem_16 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ IsMvpolyPolyAbsExistsPred8 p) :
    P ∈ MatrixLinearNs838 p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (Q v)) F =
      algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem polynomial_rings_prop_of_ideal_lem_30 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ IsMvpolyPolyAbsExistsPred8 p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact ideal_mem_lem_20 (Q w)

theorem mvpoly_poly_prop_of_ideal_lem {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (core_arithmetic_eq_lem_15176 : v ∈ zmodDef_58 p) (w : Polynomial PolynomialRingsNs360.AlgebraicNumbers) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : MvpolyPolyIdealStruct156 n k) w ∉ p := by
  have hv' : ∀ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X v - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∉ p := core_arithmetic_eq_lem_15176
  intro h_step_hyp_52394
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at h_step_hyp_52394
  rcases hp.mem_or_mem h_step_hyp_52394 with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, h_step_hyp_4534⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using h_step_hyp_4534)

def polyPolyDef_2 (polynomial_rings_lt_lem_158 : Polynomial PolynomialRingsNs360.AlgebraicNumbers) (MatrixLinearNs1222 : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) :
    Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers) :=
  Polynomial.C polynomial_rings_lt_lem_158 - Polynomial.X * MatrixLinearNs1222

theorem polynomial_rings_exists_of_ideal_lem_4 (h_step_hyp_23234 : IsMatrixLinearEqPred1664) (h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12) (h5 : PolynomialRingsNs1640) {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : IsMvpolyPolyIdealEqPred10 p)
    (v : Fin n ⊕ Fin k) (core_arithmetic_eq_lem_15176 : v ∈ zmodDef_58 p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, P ∉ E → AbelianHeightsNs446.affineHeight (P w) ≤ δ * AbelianHeightsNs446.affineHeight (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : MvpolyPolyIdealStruct156 n k) ∈ p
  · refine ⟨0, AbelianHeightsNs446.affineHeight (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := polynomial_rings_mem_of_ideal_lem_16 p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨polynomial_rings_lt_lem_158, MatrixLinearNs1222, hw0, hG⟩ := h_step_hyp_23234 n k p hp v core_arithmetic_eq_lem_15176 (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222).map (Polynomial.mapRingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact ideal_mem_lem_20 _
    have IsPolyCoeffNatDegLePred6 : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg IsPolyCoeffNatDegLePred6
    have hF := mvpoly_poly_prop_of_ideal_lem p hp.1 v core_arithmetic_eq_lem_15176 polynomial_rings_lt_lem_158 hw0
    refine ⟨δ, C, {P | P ∈ MatrixLinearNs838 p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : MvpolyPolyIdealStruct156 n k) polynomial_rings_lt_lem_158) = 0}, (h_step_hyp_45158 n k p hp _ hF).1, ?_⟩
    intro P hP h_ne_zero_hyp_1314
    have hPG := polynomial_rings_mem_of_ideal_lem_16 p P hP
    have hwv : Polynomial.aeval (P v) polynomial_rings_lt_lem_158 ≠ 0 := by
      intro h0
      apply h_ne_zero_hyp_1314
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.mvpoly_poly_eq_lem_2598, MvPolynomial.aeval_X] at hrel
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.poly_eq_lem_120]
      simp only [polyPolyDef_2, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have coeff_ne_zero_of_val_lem : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, polyPolyDef_2, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (polynomial_rings_prop_of_ideal_lem_30 p P hP v) witt_subspace_prop_of_mvpoly_poly_lem_138 coeff_ne_zero_of_val_lem

theorem abs_sum_le_lem_176 (h_step_hyp_23234 : IsMatrixLinearEqPred1664) (h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12) (h5 : PolynomialRingsNs1640) : TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs2688 := by
  intro n k p hp v core_arithmetic_eq_lem_15176
  classical
  choose δ C E hE hb using fun w => polynomial_rings_exists_of_ideal_lem_4 h_step_hyp_23234 h_step_hyp_45158 h5 p hp v core_arithmetic_eq_lem_15176 w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP h_ne_zero_hyp_1314 w
  have h_eq_hyp_998 : P ∉ E w := fun h => h_ne_zero_hyp_1314 (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP h_eq_hyp_998
  have h0 : 0 ≤ AbelianHeightsNs446.affineHeight (P v) := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ (polynomial_rings_prop_of_ideal_lem_30 p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have h_le_hyp_8244 := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ AbelianHeightsNs446.affineHeight (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have matrix_linear_eq_lem_9940 : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

theorem poly_iff_lem_10 : TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs2688 := abs_sum_le_lem_176 TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.matrix_linear_eq_lem_13570 TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.matrix_linear_eq_lem_4388 core_arithmetic_eq_lem_23758

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open Polynomial

noncomputable section

theorem polynomial_rings_iff_lem_504 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem polynomial_rings_eq_zero_lem_492 : AbelianHeightsNs446.affineHeight (1 : ℂ) = 0 := by
  have h := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.abs_eq_lem_348 (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem polynomial_rings_le_lem_1588 (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : AbelianHeightsNs446.affineHeight (u ^ j) ≤ j * AbelianHeightsNs446.affineHeight u := by
  have h := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.abs_eq_lem_348 u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem polynomial_rings_le_lem_1872 (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    AbelianHeightsNs446.affineHeight s.prod ≤ (s.map AbelianHeightsNs446.affineHeight).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [polynomial_rings_eq_zero_lem_492]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [polynomial_rings_iff_lem_504]
      exact multiset_prod_mem s fun z hz => (polynomial_rings_iff_lem_504 z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_482 a s.prod ha hp
    linarith [ih hs']

theorem polynomial_rings_le_lem_1502 (a : ℕ) : AbelianHeightsNs446.affineHeight (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_eq_lem_62 (a : ℚ)
  have h2 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_finrank_log_le_lem_4 (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem det_nat_deg_le_of_poly_matrix_lem_2 {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem poly_nat_deg_le_of_coeff_lem (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply det_nat_deg_le_of_poly_matrix_lem_2
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem poly_eq_lem_280 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (poly_eq_lem_314 a y G).symm

theorem polynomial_rings_iff_of_poly_lem (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, poly_eq_lem_314]

theorem poly_eq_zero_lem_28 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [poly_eq_lem_280 Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (polynomial_rings_iff_of_poly_lem Φ hΦ x y).mpr h1, h2⟩

theorem polynomial_rings_eq_zero_of_poly_lem_8 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := poly_eq_lem_280 Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (polynomial_rings_iff_of_poly_lem Φ hΦ a y).mp hy, hy0⟩

theorem poly_ne_zero_lem_26 (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have core_arithmetic_eq_lem_7230 : ∀ a : ℂ, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := polynomial_rings_eq_zero_of_poly_lem_8 Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := PolynomialRingsNs360.C.artin_galois_eq_lem_5402 N hN
  have : {x : ℂ | PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x x} = Set.univ := Set.eq_univ_of_forall core_arithmetic_eq_lem_7230
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open Polynomial

noncomputable section

theorem log_nat_deg_le_of_poly_coeff_lem (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (IsPolyCoeffNatDegLePred6 : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    AbelianHeightsNs446.affineHeight (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        AbelianHeightsNs446.affineHeight ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * AbelianHeightsNs446.affineHeight a + G.natDegree * AbelianHeightsNs446.affineHeight y) := by
  classical
  set n := G.natDegree with hn
  have h_step_hyp_36938 : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (polynomial_rings_iff_lem_504 _).2 (mul_mem (mul_mem ((polynomial_rings_iff_lem_504 _).1 (halg l j)) (pow_mem ((polynomial_rings_iff_lem_504 _).1 ha) _))
      (pow_mem ((polynomial_rings_iff_lem_504 _).1 hy) _))
  have h_step_hyp_57824 : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (polynomial_rings_iff_lem_504 _).2 (sum_mem fun j _ => (polynomial_rings_iff_lem_504 _).1 (h_step_hyp_36938 l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [poly_eq_lem_314, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (IsPolyCoeffNatDegLePred6 l)),
      Finset.sum_mul]
  have ha0 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 a ha
  have hy0 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 y hy
  refine ⟨heq ▸ (polynomial_rings_iff_lem_504 _).2 (sum_mem fun l _ => (polynomial_rings_iff_lem_504 _).1 (h_step_hyp_57824 l)), ?_⟩
  rw [heq]
  have h1 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_card_sum_le_lem_86 (Finset.range (n + 1)) _ (fun l _ => h_step_hyp_57824 l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      AbelianHeightsNs446.affineHeight (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (AbelianHeightsNs446.affineHeight ((G.coeff l).coeff j) + (δ * AbelianHeightsNs446.affineHeight a + n * AbelianHeightsNs446.affineHeight y)) := by
    intro l hl
    have h3 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_card_sum_le_lem_86 (Finset.range (δ + 1)) _ (fun j _ => h_step_hyp_36938 l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_482 ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((polynomial_rings_iff_lem_504 _).2 (mul_mem ((polynomial_rings_iff_lem_504 _).1 (halg l j)) (pow_mem ((polynomial_rings_iff_lem_504 _).1 ha) j)))
      ((polynomial_rings_iff_lem_504 _).2 (pow_mem ((polynomial_rings_iff_lem_504 _).1 hy) l))
    have e2 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_482 ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((polynomial_rings_iff_lem_504 _).2 (pow_mem ((polynomial_rings_iff_lem_504 _).1 ha) j))
    have matrix_linear_eq_lem_9940 := polynomial_rings_le_lem_1588 a j ha
    have matrix_linear_eq_lem_662 := polynomial_rings_le_lem_1588 y l hy
    have matrix_linear_eq_lem_8308 : (j : ℝ) * AbelianHeightsNs446.affineHeight a ≤ δ * AbelianHeightsNs446.affineHeight a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have core_arithmetic_eq_lem_18972 : (l : ℝ) * AbelianHeightsNs446.affineHeight y ≤ n * AbelianHeightsNs446.affineHeight y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open Polynomial

noncomputable section

theorem polynomial_rings_le_of_poly_coeff_lem_6 (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ AbelianHeightsNs446.affineHeight (evalEval a z G) ≤ K * (1 + AbelianHeightsNs446.affineHeight a + AbelianHeightsNs446.affineHeight z) := by
  classical
  obtain ⟨δ, IsPolyCoeffNatDegLePred6⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have h_sum_le_hyp_108 : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      AbelianHeightsNs446.affineHeight ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ (halg l j)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have val_fld_1682 : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        AbelianHeightsNs446.affineHeight ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) polynomial_rings_mem_of_mvpoly_poly_lem_170
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        AbelianHeightsNs446.affineHeight ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := log_nat_deg_le_of_poly_coeff_lem G δ halg IsPolyCoeffNatDegLePred6 a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 a ha
  have h_step_hyp_21172 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + AbelianHeightsNs446.affineHeight a + AbelianHeightsNs446.affineHeight z)
  have s2 : (δ : ℝ) * AbelianHeightsNs446.affineHeight a + G.natDegree * AbelianHeightsNs446.affineHeight z ≤
      ((δ : ℝ) + G.natDegree) * (1 + AbelianHeightsNs446.affineHeight a + AbelianHeightsNs446.affineHeight z) := by
    linarith [mul_nonneg prop_fld_1244 h_step_hyp_21172, mul_nonneg core_arithmetic_le_lem_1142 ha0]
  have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, witt_subspace_eq_lem_2272]

theorem poly_coeff_le_of_log_lem (ArtinGaloisNs674 : ℝ) (val_fld_1540 : 0 < ArtinGaloisNs674)
    (h_step_hyp_49376 : ∀ (N : ℕ) (x y : ℂ), PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y → IsAlgebraic ℚ x →
      AbelianHeightsNs446.affineHeight y ≤ ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y → evalEval x y G = 0 → AbelianHeightsNs446.affineHeight x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨ConvexMeasureGenNs, h_step_hyp_9172, h_step_hyp_10222⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.witt_subspace_eq_lem_2992
  obtain ⟨δ, IsPolyCoeffNatDegLePred6⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, h_le_hyp_9416⟩ := polynomial_rings_le_of_poly_coeff_lem_6 G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have h_le_hyp_9722 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨PolynomialRingsNs498, h_ne_zero_hyp_1368⟩ : ∃ PolynomialRingsNs498 : ℝ, PolynomialRingsNs498 = K * (2 + 3 * ArtinGaloisNs674) + 1 := ⟨_, rfl⟩
  have h_lt_hyp_686 : 0 < PolynomialRingsNs498 := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * ArtinGaloisNs674)
    linarith
  refine ⟨ConvexMeasureGenNs * PolynomialRingsNs498 * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ h_step_hyp_29972 h_cont_hyp_42 hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have val_fld_4958 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have h_deg_hyp_20 : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact poly_nat_deg_le_of_coeff_lem Φ G _ (fun i => (h_cont_hyp_42 i).trans (le_max_left _ _))
      (fun i => (IsPolyCoeffNatDegLePred6 i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast h_step_hyp_29972
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left val_fld_4958 core_arithmetic_le_lem_1142
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left val_fld_4958 prop_fld_1244
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_496 : 0 ≤ K * (1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1) := mul_nonneg val_fld_1540.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) polynomial_rings_eq_lem_496
  have zmodDef_48 : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      AbelianHeightsNs446.affineHeight ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (polynomial_rings_iff_lem_504 _).2 (natCast_mem _ a)
    have polynomial_rings_lt_lem_106 : AbelianHeightsNs446.affineHeight (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := polynomial_rings_le_lem_1502 a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have h_log_le_hyp_632 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N a z :=
      fun z hz => (hiff _ _).mp ((polynomial_rings_iff_of_poly_lem Φ hΦ _ _).mp hz)
    have h_mem_hyp_4100 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => PolynomialRingsNs360.C.core_arithmetic_eq_lem_8760 N _ _ (witt_subspace_prop_of_mvpoly_poly_lem_138 z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        AbelianHeightsNs446.affineHeight (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := h_le_hyp_9416 _ _ ha (h_mem_hyp_4100 z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := h_step_hyp_49376 N _ _ (witt_subspace_prop_of_mvpoly_poly_lem_138 z hz) ha
      have polynomial_rings_eq_lem_4406 : AbelianHeightsNs446.affineHeight z ≤ ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) val_fld_1540.le)
      linarith
    rw [poly_eq_lem_280 Φ G hΦ]
    have h_mem_hyp_352 : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(polynomial_rings_iff_lem_504 _).2 (multiset_prod_mem _ fun w hw => (polynomial_rings_iff_lem_504 w).1 (h_mem_hyp_352 w hw)), ?_⟩
    refine (polynomial_rings_le_lem_1872 _ h_mem_hyp_352).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ polynomial_rings_eq_lem_496
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have h_step_hyp_40776 := h_step_hyp_10222 e (Polynomial.resultant Φ G) B h_deg_hyp_20 zmodDef_48
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    poly_eq_zero_lem_28 Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_coeff_le_of_poly_lem _ hR (fun i => (h_step_hyp_40776 i).1) x hx0
  obtain ⟨complexAnalyticDef_134, hbc⟩ : ∃ complexAnalyticDef_134 : ℝ, complexAnalyticDef_134 = ConvexMeasureGenNs * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have h_log_le_hyp_998 : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have h_le_hyp_350 : 0 ≤ complexAnalyticDef_134 := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg h_step_hyp_9172.le (by positivity)) (add_nonneg hB0 h_log_le_hyp_998)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      AbelianHeightsNs446.affineHeight ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * complexAnalyticDef_134 := by
    refine (Finset.sum_le_card_nsmul _ _ complexAnalyticDef_134 fun i _ => ?_).trans ?_
    · rw [hbc]; exact (h_step_hyp_40776 i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ h_le_hyp_350
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_deg_hyp_20
      push_cast
      linarith
  have h_log_le_hyp_836 : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_deg_hyp_20
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : AbelianHeightsNs446.affineHeight x ≤ ((e : ℝ) + 1) * complexAnalyticDef_134 + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have polynomial_rings_le_lem_644 : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ val_fld_4958
  have h_le_hyp_1918 : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h_le_hyp_656 : 1 ≤ Q := polynomial_rings_le_lem_644.trans h_le_hyp_1918
  have val_fld_2826 : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have h_le_hyp_15030 : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ val_fld_4958 (by norm_num)
    linarith
  have h_ne_zero_hyp_118 : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have h_step_hyp_2524 : Q ≤ Q ^ 2 := le_self_pow₀ h_le_hyp_656 (by norm_num)
  have h_step_hyp_57196 : B ≤ K * (2 + 3 * ArtinGaloisNs674) * Q ^ 2 := by
    rw [hB]
    have core_arithmetic_le_lem_4728 : 1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * ArtinGaloisNs674) * Q := by
      have : ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1) ≤ ArtinGaloisNs674 * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) val_fld_1540.le
      have : (2 + 3 * ArtinGaloisNs674) * Q = 2 * Q + ArtinGaloisNs674 * (3 * Q) := by ring
      linarith
    have core_arithmetic_le_lem_2850 : K * (1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * ArtinGaloisNs674) * Q) :=
      mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4728 hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + ArtinGaloisNs674 * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * ArtinGaloisNs674) * Q)) := mul_le_mul h_le_hyp_15030 core_arithmetic_le_lem_2850 polynomial_rings_eq_lem_496 (by linarith)
      _ = K * (2 + 3 * ArtinGaloisNs674) * Q ^ 2 := by ring
  have h_log_hyp_64 : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) val_fld_2826 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ PolynomialRingsNs498 * Q ^ 2 := by
    rw [h_ne_zero_hyp_1368]
    have : (K * (2 + 3 * ArtinGaloisNs674) + 1) * Q ^ 2 = K * (2 + 3 * ArtinGaloisNs674) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have h_le_hyp_14440 : complexAnalyticDef_134 ≤ ConvexMeasureGenNs * (Q ^ 2 * (PolynomialRingsNs498 * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) h_step_hyp_9172.le
  have hfin : ((e : ℝ) + 1) * complexAnalyticDef_134 + e ≤ Q * (ConvexMeasureGenNs * (Q ^ 2 * (PolynomialRingsNs498 * Q ^ 2))) + Q := by
    have := mul_le_mul val_fld_2826 h_le_hyp_14440 h_le_hyp_350 (by linarith)
    linarith
  have h_le_hyp_8546 : Q * (ConvexMeasureGenNs * (Q ^ 2 * (PolynomialRingsNs498 * Q ^ 2))) = ConvexMeasureGenNs * PolynomialRingsNs498 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have h_le_hyp_14170 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [h_le_hyp_8546] at hfin
  have : (ConvexMeasureGenNs * PolynomialRingsNs498 * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      ConvexMeasureGenNs * PolynomialRingsNs498 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open Polynomial TensorLiouvilleNs66

noncomputable section

def mvpolyPolyDef_454 {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers) →+* MvpolyPolyIdealStruct156 n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers (MvpolyPolyIdealStruct156 n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem mvpoly_poly_eq_lem_1094 {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) :
    MvPolynomial.aeval P (mvpolyPolyDef_454 a b Ψ) = evalEval (P a) (P b) (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers Ψ) := by
  simp only [PolynomialRingsNs360.C.polyDef_30, Polynomial.coe_mapRingHom]
  rw [TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.poly_eq_lem_120]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers (MvpolyPolyIdealStruct156 n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : MvpolyPolyIdealStruct156 n k →ₐ[PolynomialRingsNs360.AlgebraicNumbers] ℂ) : MvpolyPolyIdealStruct156 n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [mvpolyPolyDef_454, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem coeff_prop_of_poly_lem (G : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) (i j : ℕ) :
    IsAlgebraic ℚ (((PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers G).coeff i).coeff j) := by
  simp only [PolynomialRingsNs360.C.polyDef_30, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact ideal_mem_lem_20 _

theorem polynomial_rings_mem_of_ideal_lem_18 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (v : Fin n ⊕ Fin k) (core_arithmetic_eq_lem_15176 : v ∉ zmodDef_58 p) :
    ∃ a : PolynomialRingsNs360.AlgebraicNumbers, ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, P v = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a := by
  have hv' : ∃ a : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X v - MvPolynomial.C a : MvpolyPolyIdealStruct156 n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact core_arithmetic_eq_lem_15176 hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := polynomial_rings_mem_of_ideal_lem_16 p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem poly_irred_ne_zero_of_ideal_lem {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : IsMvpolyPolyIdealEqPred10 p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ zmodDef_58 p) (hb : b ∈ zmodDef_58 p) :
    ∃ G : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers), Irreducible G ∧ G.natDegree ≠ 0 ∧ mvpolyPolyDef_454 a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (mvpolyPolyDef_454 a b) p).IsPrime := Ideal.comap_isPrime _ _
  have h_le_hyp_11880 : (MvPolynomial.X b : MvpolyPolyIdealStruct156 n k) ∉ p := by
    have hb' : ∀ c : PolynomialRingsNs360.AlgebraicNumbers, (MvPolynomial.X b - MvPolynomial.C c : MvpolyPolyIdealStruct156 n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨polynomial_rings_lt_lem_158, MatrixLinearNs1222, hw0, hG⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.matrix_linear_eq_lem_13570 n k p hp a ha (MvPolynomial.X b) h_le_hyp_11880
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : mvpolyPolyDef_454 a b (polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222) = Polynomial.aeval (MvPolynomial.X a : MvpolyPolyIdealStruct156 n k) polynomial_rings_lt_lem_158 -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (MatrixLinearNs1222.map (Polynomial.mapRingHom (algebraMap PolynomialRingsNs360.AlgebraicNumbers (MvpolyPolyIdealStruct156 n k)))) := by
    rw [TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs530.poly_eq_lem_120]
    simp [mvpolyPolyDef_454, polyPolyDef_2, Polynomial.aeval_def]
  have hrel : polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222 ∈ Ideal.comap (mvpolyPolyDef_454 a b) p := by
    rw [Ideal.mem_comap, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact hG
  have coeff_ne_zero_of_val_lem : polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [polyPolyDef_2, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod coeff_ne_zero_of_val_lem
  have mvpoly_poly_tot_deg_le_lem_206 : (UniqueFactorizationMonoid.factors (polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222)).prod ∈
      Ideal.comap (mvpolyPolyDef_454 a b) p := by
    have e : (UniqueFactorizationMonoid.factors (polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222)).prod =
        polyPolyDef_2 polynomial_rings_lt_lem_158 MatrixLinearNs1222 * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, h_step_hyp_25696⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 mvpoly_poly_tot_deg_le_lem_206
  have h_eq_hyp_9334 := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, h_eq_hyp_9334, ?_, h_step_hyp_25696⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact h_eq_hyp_9334.ne_zero hC
  have hmem : mvpolyPolyDef_454 a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact h_step_hyp_25696
  have : mvpolyPolyDef_454 a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : MvpolyPolyIdealStruct156 n k) (q.coeff 0) := by
    simp [mvpolyPolyDef_454, Polynomial.aeval_def]
  rw [this] at hmem
  exact mvpoly_poly_prop_of_ideal_lem p hpr a ha _ hc0 hmem

theorem poly_exists_of_irred_lem (G Ψ : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) (w : Polynomial PolynomialRingsNs360.AlgebraicNumbers), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial PolynomialRingsNs360.AlgebraicNumbers) (FractionRing (Polynomial PolynomialRingsNs360.AlgebraicNumbers))
  have hprim := hG.isPrimitive hd
  have h_irred_hyp_78 : Irreducible (G.map (algebraMap (Polynomial PolynomialRingsNs360.AlgebraicNumbers)
      (FractionRing (Polynomial PolynomialRingsNs360.AlgebraicNumbers)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial PolynomialRingsNs360.AlgebraicNumbers))).1 hG
  have h_not_hyp_40 : ¬ (G.map (algebraMap (Polynomial PolynomialRingsNs360.AlgebraicNumbers) (FractionRing (Polynomial PolynomialRingsNs360.AlgebraicNumbers)))) ∣
      (Ψ.map (algebraMap (Polynomial PolynomialRingsNs360.AlgebraicNumbers) (FractionRing (Polynomial PolynomialRingsNs360.AlgebraicNumbers)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (h_irred_hyp_78.coprime_iff_not_dvd).2 h_not_hyp_40
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

open Polynomial TensorLiouvilleNs66

noncomputable section

theorem poly_ne_zero_of_ideal_lem {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (h_step_hyp_27564 : IsIdealIdealExistsPred4 p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial PolynomialRingsNs360.AlgebraicNumbers)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (h_eq_hyp_2620 : mvpolyPolyDef_454 (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y) :
    Polynomial.resultant Φ (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286 N hN
  obtain ⟨Q, hQ, h_nat_deg_hyp_20⟩ := h_step_hyp_27564.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_nat_deg_hyp_20 ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← mvpoly_poly_eq_lem_1094, hc, map_mul, map_mul, polynomial_rings_mem_of_ideal_lem_16 p Q hQ _ h_eq_hyp_2620, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := poly_exists_of_irred_lem G (Ψ j) hG hd hnd
  have core_arithmetic_eq_lem_7230 : ∀ a : ℂ, (w.map (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := polynomial_rings_eq_zero_of_poly_lem_8 Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers (G * u + Ψ j * v)) =
        evalEval a y (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers (Polynomial.C w)) =
        (w.map (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ)).eval a := by
      simp [PolynomialRingsNs360.C.polyDef_30, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [core_arithmetic_eq_lem_7230 a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ).injective).mp hw0)

theorem log_abs_le_lem_28 {N : ℕ} {x y : ℂ} (h : PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 x y)
  · exact h0

theorem log_le_lem_1614 (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (infPlaceFinPlaceDiscrDef : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have diff_on_diff_exists_lem_8 : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef h1
  linarith

theorem polynomial_rings_le_of_ideal_lem_4 (h2 : PolynomialRingsNs38) {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (hp : IsMvpolyPolyIdealEqPred10 p) (h_step_hyp_27564 : IsIdealIdealExistsPred4 p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, ∀ N : ℕ, PolynomialRingsNs360.MatrixLinearNs100 N (matrixLinearDef_100 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ zmodDef_58 p ∧
        AbelianHeightsNs446.affineHeight (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨ArtinGaloisNs674, val_fld_1540, h_step_hyp_49376⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ zmodDef_58 p
    · have h_eq_hyp_7670 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [PolynomialRingsNs360.C.polyDef_30]
      obtain ⟨C, hC, h_eq_hyp_322⟩ := poly_coeff_le_of_log_lem ArtinGaloisNs674 val_fld_1540 h_step_hyp_49376
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [h_eq_hyp_7670]; exact coeff_prop_of_poly_lem _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨absDef_164, hN2⟩ := hrel
      have h_eq_hyp_1908 := hN2 rfl
      obtain ⟨m, Φ, hm, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, hiff⟩ :=
        TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs1422.matrix_linear_exists_lem_1452 N (by omega)
      exact h_eq_hyp_322 N Φ (by omega) h_step_hyp_18768 (IsPolyCoeffNatDegLePred6.trans hm) (fun j => (h_step_hyp_40776 j).trans hm) hiff
        (poly_ne_zero_lem_26 N h_eq_hyp_1908 Φ h_step_hyp_18768 hiff) _ _ absDef_164
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, matrixLinearDef_100, sub_self])
    · obtain ⟨a, ha⟩ := polynomial_rings_mem_of_ideal_lem_18 p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨absDef_164, hN2⟩ := hrel
      have hx : matrixLinearDef_100 P i = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a := ha P hP
      rw [hx] at absDef_164
      have abs_eq_lem_1044 : PolynomialRingsNs360.IsCM (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a) := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 _).2 ⟨N, hN2 rfl, absDef_164⟩
      obtain ⟨P', hP', coeff_ne_zero_of_val_lem⟩ := h_step_hyp_27564.1 i _ abs_eq_lem_1044
      exact coeff_ne_zero_of_val_lem (ha P' hP')
  · by_cases hi : Sum.inl i ∈ zmodDef_58 p
    · by_cases hi' : Sum.inl i' ∈ zmodDef_58 p
      · obtain ⟨G, hG, hd, h_eq_hyp_2620⟩ := poly_irred_ne_zero_of_ideal_lem p hp _ _ hi hi'
        obtain ⟨C, hC, h_eq_hyp_322⟩ := poly_coeff_le_of_log_lem ArtinGaloisNs674 val_fld_1540 h_step_hyp_49376 (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers G) (coeff_prop_of_poly_lem G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨absDef_164, -⟩ := hrel
        have hN := log_abs_le_lem_28 absDef_164
        obtain ⟨m, Φ, hm, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, hiff⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs1422.matrix_linear_exists_lem_1452 N hN
        have h_step_hyp_8710 : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (PolynomialRingsNs360.C.polyDef_30 PolynomialRingsNs360.AlgebraicNumbers G) = 0 := by
          rw [← mvpoly_poly_eq_lem_1094]
          exact polynomial_rings_mem_of_ideal_lem_16 p P hP _ h_eq_hyp_2620
        exact h_eq_hyp_322 N Φ hN h_step_hyp_18768 (IsPolyCoeffNatDegLePred6.trans hm) (fun j => (h_step_hyp_40776 j).trans hm) hiff
          (poly_ne_zero_of_ideal_lem p h_step_hyp_27564 i i' hii G hG hd h_eq_hyp_2620 N hN Φ h_step_hyp_18768 hiff) _ _ absDef_164 h_step_hyp_8710
      · obtain ⟨a', ha'⟩ := polynomial_rings_mem_of_ideal_lem_18 p _ hi'
        have h0 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ (ideal_mem_lem_20 a')
        refine ⟨ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a') + 2), mul_pos val_fld_1540 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨absDef_164, -⟩ := hrel
        have hN := log_abs_le_lem_28 absDef_164
        have hsym := PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 N _ _ absDef_164
        have hx : matrixLinearDef_100 P i' = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := h_step_hyp_49376 N _ _ hsym (ideal_mem_lem_20 a')
        have hl := log_le_lem_1614 N hN _ h0
        calc AbelianHeightsNs446.affineHeight (P (Sum.inl i)) ≤
            ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ ArtinGaloisNs674 * ((AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl val_fld_1540.le
          _ = ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := polynomial_rings_mem_of_ideal_lem_18 p _ hi
      by_cases hi' : Sum.inl i' ∈ zmodDef_58 p
      · have h0 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ (ideal_mem_lem_20 a)
        refine ⟨ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a) + 2), mul_pos val_fld_1540 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨absDef_164, -⟩ := hrel
        have hN := log_abs_le_lem_28 absDef_164
        have hx : matrixLinearDef_100 P i = algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a := ha P hP
        rw [hx] at absDef_164
        have hb := h_step_hyp_49376 N _ _ absDef_164 (ideal_mem_lem_20 a)
        have hl := log_le_lem_1614 N hN _ h0
        calc AbelianHeightsNs446.affineHeight (P (Sum.inl i')) ≤
            ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ ArtinGaloisNs674 * ((AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl val_fld_1540.le
          _ = ArtinGaloisNs674 * (AbelianHeightsNs446.affineHeight (algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := polynomial_rings_mem_of_ideal_lem_18 p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨absDef_164, -⟩ := hrel
        obtain ⟨Q, hQ, h_nat_deg_hyp_20⟩ := h_step_hyp_27564.2.1 i i' N hii
        apply h_nat_deg_hyp_20
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact absDef_164

theorem sum_le_lem_1476 (h2 : PolynomialRingsNs38) : TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs1458 := by
  intro n k p hp h_step_hyp_27564
  classical
  choose C hC hb using fun ii : Fin n × Fin n => polynomial_rings_le_of_ideal_lem_4 h2 p hp h_step_hyp_27564 ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_54200, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_54200, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014

theorem polynomial_rings_eq_lem_2850 : TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs1458 := sum_le_lem_1476 TensorLiouvilleNs66.PolynomialRingsNs1996.abelian_heights_eq_lem_1458

end TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs2014
