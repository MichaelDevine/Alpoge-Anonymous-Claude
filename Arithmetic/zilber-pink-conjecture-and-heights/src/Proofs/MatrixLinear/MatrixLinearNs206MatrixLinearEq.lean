import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220
import Proofs.MatrixLinear.CoreArithmeticNs3844MatrixLinearSum
import Proofs.MatrixLinear.MatrixLinearNs796ArtinGaloisExists
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties
open MvPolynomial (aeval)
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht MatrixLinearSizeNs derivDef_10 deriv_eq_lem_18)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open ArtinGaloisNs298.H (PolynomialRingsNs1400)
variable {g r M N : ℕ} {k : AlgClosureLoc10} {X α : Type} [Fintype X] [Fintype α] {D : CoreArithmeticNs2664 g r M k X α}

theorem matrix_linear_eq_of_mvpoly_poly_lem_156 {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (core_arithmetic_eq_lem_13294 ζ u p q) P : k) : ℂ) = aeval (core_arithmetic_eq_lem_13294 (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (witt_subspace_eq_of_mvpoly_poly_lem_66 (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (artin_galois_eq_lem_7654 (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem matrix_linear_le_lem_2428 [NumberField k] : absSumDef_22 (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [absSumDef_22, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace CoreArithmeticNs2664.ConvexMeasureSitesNs2
variable (h : D.ConvexMeasureSitesNs2 N)
include h
theorem matrix_linear_ne_zero_lem_650 (c : MatrixLinearNs774 M D.T) (o : complexAnalyticDef_96 r) : MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) ≠ 0 :=
  left_ne_zero_of_mul (complex_analytic_eq_lem_226 h.mem.1 o (c.1 o) ▸ c.2 o)
theorem abelianHeightsDef_14 (c : MatrixLinearNs774 M D.T) (o : complexAnalyticDef_96 r) (b : MatrixLinearNs1568 g M) :
    (D.x (c, .inl (o, b)) : ℂ) = MatrixLinearSizeNs M (tau_2 D.T) b (coeff_exists_lem_24 D.T o) / MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) :=
  (h.x c _).trans (by rw [mvpolyPolySuppDef_90, Sum.elim_inl, complex_analytic_eq_lem_226 h.mem.1, complex_analytic_eq_lem_226 h.mem.1, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)])
theorem abelian_heights_ne_zero_lem_288 (c : MatrixLinearNs774 M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem matrix_linear_eq_lem_11600 {v : D.matrixLinearDef_1086 → k} {Δ} (t : D.MatrixLinearNs1736 v Δ) (o : complexAnalyticDef_96 r) (b : MatrixLinearNs1568 g M) :
    (D.towerBound v (o, b) : ℂ) = derivDef_10 M (tau_2 D.T) (D.c₀.1 none) 0 (coeff_exists_lem_24 Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {c : MatrixLinearNs774 M D.T} {o : complexAnalyticDef_96 r} {A : MatrixLinearNs1568 g M → k} {b : MatrixLinearNs1568 g M} (e : ∀ w, derivDef_10 M (tau_2 D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * derivDef_10 M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) w a) {v : D.matrixLinearDef_1086 → k} (t : ∃ Δ, D.MatrixLinearNs1736 v Δ) :
    D.towerBound v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.matrix_linear_eq_lem_11600 t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem mvpolyPolyDef_950 (c : MatrixLinearNs774 M D.T) (o : complexAnalyticDef_96 r) (a : MatrixLinearNs1568 g M) : ∃ J : MatrixLinearNs1568 g M → k, ∀ v : D.matrixLinearDef_1086 → k, (∃ Δ, D.MatrixLinearNs1736 v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.towerBound v (o, b) :=
  ⟨fun b => aeval (core_arithmetic_eq_lem_13294 D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.idealSubmoduleDef _ _ (coeff_exists_lem_24 Δ o) (h.matrix_linear_ne_zero_lem_650 c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((matrix_linear_eq_of_mvpoly_poly_lem_156 ..).trans (by
        simp only [h.ζ, h.u, h.abelianHeightsDef_14]; rfl)) (h.matrix_linear_eq_lem_11600 t o b)))).symm))⟩
theorem sum_exists_lem_250 (c : MatrixLinearNs774 M D.T) (χ : X) : ∃ J : tensorLiouvilleDef_74 g r M → k, ∀ v : D.matrixLinearDef_1086 → k, (∃ Δ, D.MatrixLinearNs1736 v Δ) →
    D.artin_galois_prop_of_ideal_lem_22 v (c, χ) - D.artin_galois_prop_of_ideal_lem_22 v (D.c₀, χ) = ∑ p, J p * D.towerBound v p := by
  choose J matrix_eq_zero_lem_168 using fun o => h.mvpolyPolyDef_950 D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← matrix_eq_zero_lem_168 _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := tensor_liouville_eq_lem_34 h.mem.2 (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.matrix_linear_ne_zero_lem_650 D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.matrix_linear_ne_zero_lem_650 c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, matrixDef_200, matrixDef_200, add_sub_add_right_eq_sub, h.abelianHeightsDef_14, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem matrix_linear_eq_zero_lem_764 {δ : D.matrixLinearDef_1086 → k} (z : D.towerBound δ = 0) : D.absDef_14 δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((matrix_linear_eq_of_mvpoly_poly_lem_156 ..).trans ?_))).symm
  have := (h.idealSubmoduleDef _ _ 0 (h.matrix_linear_ne_zero_lem_650 D.c₀ o)).2
  rw [show derivDef_10 M (tau_2 D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [derivDef_10]] at this
  simp only [h.ζ, h.u, h.abelianHeightsDef_14, z]
  exact this.symm.trans (by simp [deriv_eq_lem_18])
theorem matrix_linear_mem_of_val_lem_10 (v : AbsoluteValue k ℝ) : ∃ c, D.IsSubmoduleExistsPred90 v c := by
  have : Nonempty (MatrixLinearNs1568 g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, OptimalSubvarieties.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem card_le_lem_468 : Fintype.card (D.matrixLinearDef_1086 ⊕ D.Φ) ≤ N ∧ Fintype.card (tensorLiouvilleDef_74 g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (complexAnalyticDef_96 r × Option (Fin 4 × MatrixLinearNs1568 g M)) ≤ N ∧ Fintype.card (complexAnalyticDef_96 r) ≤ N ∧ Fintype.card (MatrixLinearNs1568 g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.matrixLinearDef_1086 := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.matrixLinearDef_1086)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.matrixLinearDef_1086 := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.matrixLinearDef_1086) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : complexAnalyticDef_96 r × Option (Fin 4 × MatrixLinearNs1568 g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ MatrixLinearNs1620 g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (tensorLiouvilleDef_74 g r M) := Fintype.card_le_of_injective (fun o : complexAnalyticDef_96 r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (tensorLiouvilleDef_74 g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end CoreArithmeticNs2664.ConvexMeasureSitesNs2

def MatrixLinearNs2008 {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.matrixLinearDef_1086 → ν) (x : ν → k) (matrixLinearDef_900 : ν → Bool) (d : Fin ρ → ν → k)
    (c : MatrixLinearNs774 M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.towerBound (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.artin_galois_prop_of_ideal_lem_22 (d i ∘ ι) (c, χ)) ∨ ∃ j, matrixLinearDef_900 j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.ConvexMeasureSitesNs2 N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.PolynomialRingsStruct14 ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : IsSubmodulePropPred2 W x D.schemes_curves_prop_lem_1272 Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.matrixLinearDef_1086 → ν) (hx : ∀ j, x (ι j) = D.x j) (matrixLinearDef_900 : ν → Bool)
    (l1 : ∀ j, matrixLinearDef_900 (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ absDef_436 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.MatrixLinearNs1736 (d i ∘ ι) Δ) {y y' : k} (sumDef_200 : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.IsSubmoduleExistsPred90 v c → ArtinGaloisLocNs v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, MatrixLinearNs2008 v ι x matrixLinearDef_900 d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : absSumDef_22 (y / y') ≤ absDef_436 8 N * Y := by
  classical
  have : Nonempty (MatrixLinearNs1568 g M) := ⟨D.c₀.1 none⟩
  have h_le_hyp_11496 : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → MatrixLinearNs1568 g M) + N * ρ) * a) d matrixLinearDef_900 (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) sumDef_200 fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.matrix_linear_mem_of_val_lem_10 v
    refine ⟨{j | matrixLinearDef_900 j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.abelian_heights_ne_zero_lem_288 c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have PolynomialRingsNs1206 : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have matrixLinearDef_216 : ∀ j, matrixLinearDef_900 j = false → (matrixLinearDef_900 j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (core_arithmetic_iff_lem_702 matrixLinearDef_900 x d j = fun i => d i j) ∧
        IsArtinGaloisLtPred98 v matrixLinearDef_900 x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [core_arithmetic_iff_lem_702, e], by simp [IsArtinGaloisLtPred98, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → MatrixLinearNs1568 g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have mvpoly_poly_eq_lem_1986 : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) PolynomialRingsNs1206
      have matrix_linear_eq_lem_4104 : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (mvpoly_poly_eq_lem_1986 j)
      refine (matrix_det_card_le_lem_2 (C := MatrixLinearNs1568 g M) hE hR (fun j => (matrix_linear_lt_lem_62 _ _ _ _).le) hM matrix_linear_eq_lem_4104 fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, polynomial_rings_le_lem_1128⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_le_lem_1128 · e) (hd i).2).trans ?_),
            fun c' => ⟨(matrixLinearDef_216 _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (matrix_linear_lt_lem_62 _ _ _ _).le (zero_le_one.trans PolynomialRingsNs1206)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (matrixLinearDef_216 _ (l1 _)).2.1 i).symm
          · exact ((matrixLinearDef_216 _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact IsMultiplicativeSpectrumPoint.one' (matrix_linear_eq_lem_4104 j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [core_arithmetic_iff_lem_702, l1, hx, CoreArithmeticNs2664.artin_galois_prop_of_ideal_lem_22]),
            le_trans (by simp [IsArtinGaloisLtPred98, l1]) (a1.trans (mvpoly_poly_eq_lem_1986 j))⟩
        · exact IsMultiplicativeSpectrumPoint.one' (matrix_linear_eq_lem_4104 j) ⟨f, (matrixLinearDef_216 f a0).1, a2.trans (matrixLinearDef_216 f a0).2.1.symm, (matrixLinearDef_216 f a0).2.2.trans_le (a3.trans (mvpoly_poly_eq_lem_1986 j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have linear_recurrence_eq_lem_476 : 0 ≤ ht κ := (MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86 κ).symm ▸ Finset.sum_nonneg fun _ _ => log_height_le_lem_46 _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → MatrixLinearNs1568 g M) + N * ρ) * a) ≤ absDef_436 8 N :=
    ((Le.core_arithmetic_eq_lem_126 (by omega)).add (Le.mul Le.abelian_heights_le_lem_14 (Le.add (fun _ => hn) ((((Le.coreArithmeticDef_56 h_le_hyp_11496).card_eq_lem_414.card_prop_lem_34 (Le.coreArithmeticDef_56 h.card_le_lem_468.2.2.2.2.2)).add
      ((Le.coreArithmeticDef_56 le_rfl).mul (Le.coreArithmeticDef_56 h_le_hyp_11496))).mul (Le.core_arithmetic_eq_lem_126 (by omega))))) : Le 8 N _) h.matrix_linear_mem_of_mvpoly_poly_lem_134
  generalize n + (Fintype.card (Fin ρ → MatrixLinearNs1568 g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := matrix_linear_le_lem_2428 (k := k)
  change absSumDef_22 (2⁻¹ : k) + ∑ i, absSumDef_22 (κ i) + 1 ≤ _
  rw [← MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86, Nat.cast_ofNat]
  linarith
theorem val_iff_lem_104 [NumberField k] (hN : ContainsSpecialLinear N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (IsPolynomialRingsExistsPred146 : 0 ≤ Y) {y : β → k}
    (h : ∀ i, absSumDef_22 (y i) ≤ absDef_436 8 N * Y) : ht y ≤ absDef_436 9 N * Y := by
  rw [MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.coreArithmeticDef_56 c).mul (fun _ => le_rfl) : Le 9 N _) hN)) IsPolynomialRingsExistsPred146

theorem artin_galois_eq_lem_4852 : MatrixLinearStruct122 := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, matrix_eq_zero_lem_168⟩ h_step_hyp_61992 hc fr hY
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, -⟩ := h.card_le_lem_468
  have linear_recurrence_eq_lem_476 : 0 ≤ ht κ := (MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86 κ).symm ▸ Finset.sum_nonneg fun _ _ => log_height_le_lem_46 _
  refine val_iff_lem_104 h.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_lem_12938 (by linarith) fun χ => ?_
  rw [← div_one (D.absDef_14 _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := absDef_436 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.abelian_heights_le_lem_14 : Le 5 N _) h.matrix_linear_mem_of_mvpoly_poly_lem_134)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, MatrixLinearNs2008 v .inl (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun matrix_eq_zero_lem_168 j) i).symm⟩⟩
  have a1 := artin_galois_exists_of_val_lem_6 v H h1 0 (h1 0)
  have a2 := artin_galois_exists_of_val_lem_6 v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := artin_galois_exists_of_val_lem_6 v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : PolynomialRingsNs1400 (absDef_436 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (ArtinGaloisNs298.H.PolynomialRingsNs1400.core_arithmetic_prop_lem_8 fun o _ => (ArtinGaloisNs298.H.PolynomialRingsNs1400.int ((h.e χ).2 o)).mul ((h.sq _).1.core_arithmetic_eq_lem_22754 _)).mvpoly_poly_eq_lem_14.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl) : Le 1 N _) h.matrix_linear_mem_of_mvpoly_poly_lem_134))
  have polynomial_rings_le_lem_1128 := ArtinGaloisNs298.H.artin_galois_exists_of_mvpoly_poly_lem_16 _ k v E _ (fun p : complexAnalyticDef_96 r × _ => core_arithmetic_eq_lem_13294 D.ζ D.u (fun b => D.towerBound (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 1) (combinatoricsGraphDef_634.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 1 N)) s hE h2 fun p =>
      artin_galois_prop_lem_2140 (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (h_step_hyp_61992 ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := witt_subspace_le_lem_932 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 polynomial_rings_le_lem_1128
    (CoreArithmeticNs1418.abs_le_lem_1250 3 1 N).le
  refine ⟨?_, (map_one v).le.trans polynomial_rings_eq_lem_3516⟩
  rw [← hc c, pow_succ', mul_assoc, CoreArithmeticNs2664.absDef_14, sub_eq_add_neg]
  refine hE.add mvpoly_poly_eq_lem_1986 (le_trans (le_of_eq (congrArg v ?_)) polynomial_rings_eq_lem_4406)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem matrix_linear_eq_lem_13264 : ArtinDedekindLSeries := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y CoreArithmeticNs2152 mkPlacedTensor fr hY
  obtain ⟨c1, c2, -⟩ := h.card_le_lem_468
  rw [Fintype.card_sum] at c1
  have linear_recurrence_eq_lem_476 : 0 ≤ ht κ := (MatrixLinearNs1842.MatrixLinearNs796.finrank_lt_lem_86 κ).symm ▸ Finset.sum_nonneg fun _ _ => log_height_le_lem_46 _
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 CoreArithmeticNs2152)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, h_step_hyp_61992⟩ : ∃ Ω : tensorLiouvilleDef_74 g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.towerBound (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : MatrixLinearNs774 M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.artin_galois_prop_of_ideal_lem_22 (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨IsCoreArithmeticLtPred24, m, inj, hcb⟩ : ∃ IsCoreArithmeticLtPred24 : (Fin (ρ + 1) → k) → D.matrixLinearDef_1086 → k, (∀ x, IsCoreArithmeticLtPred24 x ∈ W) ∧ (∀ x, IsCoreArithmeticLtPred24 x = 0 → x = 0) ∧
      ∀ x j, IsCoreArithmeticLtPred24 x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have matrix_linear_le_lem_2040 : ∀ x p, D.towerBound (IsCoreArithmeticLtPred24 x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [CoreArithmeticNs2664.towerBound, hcb, dotProduct, h_step_hyp_61992, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have polynomial_rings_le_lem_1078 : ∀ x c χ, D.artin_galois_prop_of_ideal_lem_22 (IsCoreArithmeticLtPred24 x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [CoreArithmeticNs2664.artin_galois_prop_of_ideal_lem_22, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have core_arithmetic_le_lem_1400 : ∀ δ ∈ W, D.towerBound δ = 0 → ∀ c χ, D.artin_galois_prop_of_ideal_lem_22 δ (c, χ) = D.artin_galois_prop_of_ideal_lem_22 δ (D.c₀, χ) := fun δ a z c χ =>
    (h.sum_exists_lem_250 c χ).elim fun J e => sub_eq_zero.1 ((e δ (mkPlacedTensor δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.towerBound (IsCoreArithmeticLtPred24 x) = 0 := funext fun p => (matrix_linear_le_lem_2040 x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.mvpolyPolyDef_950 c o a).elim fun J e => (e _ (mkPlacedTensor _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((core_arithmetic_le_lem_1400 _ (m x) z c χ).trans ((polynomial_rings_le_lem_1078 x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.abelian_heights_ne_zero_lem_288 c χ))
  have key : ∀ I : Fin (ρ + 1) → tensorLiouvilleDef_74 g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI coeff_ne_zero_of_val_lem c => by
    refine matrix_det_eq_of_finrank_submodule_lem ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) coeff_ne_zero_of_val_lem
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.sum_exists_lem_250 c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, h_step_hyp_61992, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (mkPlacedTensor _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : absSumDef_22 (0 : k) ≤ absDef_436 8 N * Y := le_trans (by simp [absSumDef_22]) (mul_nonneg (Nat.cast_nonneg _) IsPolynomialRingsExistsPred146)
  obtain ⟨x, x0, x1, core_arithmetic_le_lem_5742⟩ | ⟨Z, J, core_arithmetic_le_lem_1694, y2⟩ := MatrixLinearNs2698.matrix_linear_mem_lem_1406 k {z | absSumDef_22 z ≤ absDef_436 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases polynomial_rings_not_lem_24 : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [polynomial_rings_not_lem_24, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, mkPlacedTensor _ (B i).2⟩) polynomial_rings_not_lem_24 fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → tensorLiouvilleDef_74 g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, h_step_hyp_61992 p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) polynomial_rings_not_lem_24 c]
      exact ⟨fin I, fin I'⟩
  · have z : D.towerBound (IsCoreArithmeticLtPred24 x) = 0 := funext fun p => (matrix_linear_le_lem_2040 x p).trans (x1 p)
    exact .inl ⟨IsCoreArithmeticLtPred24 x, m x, fun e => x0 (inj x e), z, h.matrix_linear_eq_zero_lem_764 z, val_iff_lem_104 h.matrix_linear_mem_of_mvpoly_poly_lem_134 ((Nat.le_add_left _ _).trans c1) IsPolynomialRingsExistsPred146
      fun ⟨c, χ⟩ => by rw [core_arithmetic_le_lem_1400 _ (m x) z, polynomial_rings_le_lem_1078]; exact core_arithmetic_le_lem_5742 χ⟩
  · exact .inr ⟨ρ, fun i => IsCoreArithmeticLtPred24 fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (matrix_linear_le_lem_2040 _ _).trans (congrFun (congrFun core_arithmetic_le_lem_1694 j) i)⟩, val_iff_lem_104 h.matrix_linear_mem_of_mvpoly_poly_lem_134 c2 IsPolynomialRingsExistsPred146 fun p => by rw [matrix_linear_le_lem_2040]; exact y2 p 0⟩
end ArtinGaloisNs298.MatrixLinearNs206
