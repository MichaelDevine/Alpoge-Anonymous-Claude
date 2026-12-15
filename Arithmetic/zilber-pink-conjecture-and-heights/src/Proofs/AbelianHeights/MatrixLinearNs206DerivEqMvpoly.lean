import Proofs.AbelianHeights.MatrixLinearNs206Mono
import Proofs.WittSubspace.KMatrix10

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372.CurveReduction MvPolynomial Height
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht discrFinrankLogDef_6 ConvexMeasureNs1494)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : AlgClosureLoc10} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {schemes_curves_prop_lem_1272 : ValuationSubring ℂ → Prop} {t : ℝ}

theorem deriv_eq_of_mvpoly_poly_lem_90 {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    val_iff_lem_160 z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [val_iff_lem_160, Pi.single_apply]

theorem matrix_linear_exists_lem (matrixMatrixDef_250 : H.MvpolyPolyInfPlaceStruct4 (absDef_436 20)) (h : AbelianHeightsNs16 X Y (Sum.elim κ x)) (hW : ConvexMeasureNs1494 k schemes_curves_prop_lem_1272 t) : IsSubmodulePropPred2 (artinGaloisDef_1596 (absDef_436 4 X) κ x) x schemes_curves_prop_lem_1272
    (2 * ht (Sum.elim κ x) / Y + absDef_436 20 Y * (discrFinrankLogDef_6 k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d matrixLinearDef_900 s y y' ha hρ hd sumDef_200 hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 .inl
  have coreArithmeticDef_1234 := (h.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 4).mono h.le
  have one : 1 ≤ absDef_436 40 Y := le_trans (by norm_num) (coreArithmeticDef_1234.absDef_436 40)
  have inj := inj_eq_lem_24 c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : artinGaloisDef_1596 (absDef_436 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.matrix_linear_eq_of_mvpoly_poly_lem_8 v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_linear_le_lem_1280 (matrix_linear_le_lem_2098 h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, matrix_linear_iff_lem_1184.2 (e.symm ▸ matrix_linear_le_lem_2098 h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (sumDef z I' P s)
  have sumZmodDef_10 : ∀ j, Sum.elim (z ∘ I') z ∘ polynomial_rings_exists_lem_684 .inl (.inr j) = z ∘ polynomial_rings_exists_lem_684 I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, WittSubspaceNs1172, g⟩ := OptimalSubvarieties.MatrixLinearNs1842.K.tac_step_26 (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ submoduleDef_32 (absDef_436 4 X) z := hz ▸ matrix_linear_iff_lem_1184.1 (hd i)
      refine (sum_eq_of_deriv_lem_2 c1.sep (fun j => m1 _ (artin_galois_prop_of_mvpoly_poly_lem_46 (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * sumDef z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact sumDef_200 (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs core_arithmetic_eq_lem_15176 => by
      subst hz
      obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hl v
      obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := artin_galois_prop_of_exp_lem_2 ha v matrixLinearDef_900 x d s sumDef_200 hs core_arithmetic_eq_lem_15176 (fun j hj e => (witt_subspace_eq_lem_336 j hj e).1) core_arithmetic_exists_lem_182
      refine ⟨fun j => .inr (I j), fun j => matrixLinearDef_900 (I j), core_arithmetic_le_lem_2850, fun j => witt_subspace_eq_lem_336 _ (core_arithmetic_le_lem_4728 j), le_trans (le_of_eq ?_) core_arithmetic_le_lem_3670⟩
      refine (sum_eq_lem_140 n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (witt_subspace_eq_of_fin_place_val_lem_2 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (witt_subspace_eq_of_fin_place_val_lem_2 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := matrixMatrixDef_250 _ _ (fun j => rename (polynomial_rings_exists_lem_684 .inl (.inr j)) (P j)) Y coreArithmeticDef_1234 (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.coreArithmeticDef_56 cd) (.coreArithmeticDef_56 hc)) h.matrix_linear_mem_of_mvpoly_poly_lem_134) h.le)
    (fun j => artin_galois_prop_of_mvpoly_poly_lem_46 ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, sumZmodDef_10, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (polynomial_rings_exists_lem_684 .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ polynomial_rings_exists_lem_684 I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← deriv_eq_of_mvpoly_poly_lem_90, deriv_sum_eq_of_mvpoly_poly_lem_40, sumZmodDef_10]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (deriv_sum_eq_of_mvpoly_poly_lem_40 (V s) _ _ _).trans (by
        simp only [sumZmodDef_10, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, sumDef]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (tensor_liouville_eq_lem_104 (inj_eq_lem_34 c1.ind (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by norm_num) Y)) fun _ => rfl) A B A1 WittSubspaceNs1172
  have d0 := finrank_le_lem_6 (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [sum_eq_lem_140] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, card_sum_le_lem_150, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (abelian_heights_le_of_inj_lem z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact abelian_heights_le_of_inj_lem κ (inj_eq_lem_24 c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (discrFinrankLogDef_6 k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [absSumDef_22, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem polynomial_rings_le_lem_468 {K X : ℕ} (h : ContainsSpecialLinear X) : 4 * absDef_436 K X * absDef_436 16 X ≤ absDef_436 (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .abelian_heights_le_lem_14 (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (Nat.le_add_right K 16) X)))
    (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (Nat.le_add_left 16 K) X)) (h.absDef_436 _)).trans_eq ?_
  rw [CoreArithmeticNs1418.abs_le_lem_1250]; congr 1; omega
theorem polynomial_rings_le_lem_48 {K X P c n : ℕ} (h : ContainsSpecialLinear X) (h2 : X ≤ absDef_436 ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * absDef_436 K X * (absDef_436 20 (absDef_436 (4 + (K + 26)) X) + 2 + X) ≤ absDef_436 ((K + 99) * (2 ^ n + 1)) P := by
  have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (show K ≤ 4 + (K + 26) by omega) X).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 20 _)
  have polynomial_rings_eq_lem_4406 := (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 K X).trans mvpoly_poly_eq_lem_1986
  refine (Le.add (j := 3) .abelian_heights_le_lem_14 (Le.mul (j := 2) (Le.mul (j := 1) .abelian_heights_le_lem_14 (.coreArithmeticDef_56 mvpoly_poly_eq_lem_1986)) (Le.add (j := 1)
    (Le.add (j := 0) (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 polynomial_rings_eq_lem_4406))) ((h.absDef_436 _).absDef_436 20)).trans ?_
  rw [CoreArithmeticNs1418.abs_le_lem_1250, CoreArithmeticNs1418.abs_le_lem_1250]
  refine (CoreArithmeticNs1418.abs_le_lem_1406 _ h2).trans ?_
  rw [CoreArithmeticNs1418.abs_le_lem_1250, mul_add (K + 99), mul_one, add_comm]
  exact CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem witt_subspace_le_lem_932 {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (core_arithmetic_ne_zero_lem_70 : 1 ≤ d) (matrix_linear_le_lem_512 : 0 ≤ c) (core_arithmetic_iff_lem_736 : 0 ≤ h) (matrix_linear_eq_lem_10522 : 0 ≤ z)
    (linear_recurrence_eq_lem_476 : 0 ≤ k) (x0 : 0 ≤ X) (IsPolynomialRingsExistsPred146 : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ IsPolynomialRingsExistsPred146 two_pos]
    linarith [mul_le_mul_of_nonneg_left a linear_recurrence_eq_lem_476, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg matrix_linear_le_lem_512 p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 linear_recurrence_eq_lem_476]

theorem coreArithmeticDef_1732 (matrixMatrixDef_250 : H.MvpolyPolyInfPlaceStruct4 (absDef_436 20)) (hW : ConvexMeasureNs1494 k schemes_curves_prop_lem_1272 t) {h_step_hyp_23374 : Type} [Fintype h_step_hyp_23374] (e : h_step_hyp_23374 → ν) {P n K : ℕ} (hP : ContainsSpecialLinear P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (IsPrimeCardLePred : n ≤ P) (inj : ∀ v ∈ submoduleDef_32 P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → AbelianHeightsNs16 X Y (Sum.elim κ x) → IsSubmodulePropPred2 (artinGaloisDef_1596 (absDef_436 4 X) κ x) x schemes_curves_prop_lem_1272 B →
      ht κ + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ absDef_436 K X * B) :
    ht (x ∘ e) ≤ absDef_436 ((K + 99) * (2 ^ n + 1)) P * (ht κ + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := matrix_linear_le_lem_32 (Sum.elim κ x) (K + 26) hP (m.trans IsPrimeCardLePred)
  obtain ⟨p1, p2, -⟩ := det_lt_of_coprime_lem k hW
  have core_arithmetic_ne_zero_lem_70 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v core_arithmetic_eq_lem_15176 => inj v (matrix_linear_le_lem_2098 (h1.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 _ _)) core_arithmetic_eq_lem_15176)
  rw [Sum.elim_comp_map, card_sum_le_lem_150 (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (polynomial_rings_le_lem_468 (K := K) s.matrix_linear_mem_of_mvpoly_poly_lem_134)
  have polynomial_rings_not_lem_24 := (Nat.cast_le (α := ℝ)).2 (polynomial_rings_le_lem_48 s.matrix_linear_mem_of_mvpoly_poly_lem_134 h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 polynomial_rings_not_lem_24
  exact (witt_subspace_le_lem_932 p1 p2 core_arithmetic_ne_zero_lem_70 (matrix_linear_exists_lem_1318 κ) (matrix_linear_exists_lem_1318 _) (matrix_linear_exists_lem_1318 _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 _).absDef_436 20))) n1 a (h X _ _ h1 s (matrix_linear_exists_lem matrixMatrixDef_250 s hW))).trans (mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 (by linarith [matrix_linear_exists_lem_1318 κ]))

end ArtinGaloisNs298.MatrixLinearNs206
