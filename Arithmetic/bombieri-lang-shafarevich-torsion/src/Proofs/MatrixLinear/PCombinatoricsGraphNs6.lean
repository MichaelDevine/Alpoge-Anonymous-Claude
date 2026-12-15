import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.MatrixLinear.PMatrixLinearEqPart3
set_option autoImplicit false

namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P
variable [MatrixLinearNs16]
open MvPolynomial hiding funext
open ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm Finset Matrix
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : PolynomialRingsNs2078 M κ δ} {R : MvpolyPolyIdealStruct146 D k j G U} (Γ : CoreArithmeticNs3620 R m g₁ g)
abbrev CombinatoricsGraphNs6 := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev MatrixLinearNs2 := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev MatrixLinearNs2262 := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ CombinatoricsGraphNs6 Γ ⊕ MatrixLinearNs2 Γ
abbrev MatrixLinearNs1568 := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : MatrixLinearNs2262 Γ → A)
def CoreArithmeticNs4006 (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := abelianHeightsDef_16 (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def LinearRecurrenceNs128 (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, CoreArithmeticNs4006 Γ u a (T i) i
def WittSubspaceNs304 : Option (MatrixLinearNs1568 Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => CoreArithmeticNs4006 Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => CoreArithmeticNs4006 Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.IsCoreArithmeticExistsPred526 l).1))) * CoreArithmeticNs4006 Γ u 0 (Γ.IsCoreArithmeticExistsPred526 l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * CoreArithmeticNs4006 Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * CoreArithmeticNs4006 Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * LinearRecurrenceNs128 Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * LinearRecurrenceNs128 Γ u t.1 t.2.1
theorem matrix_linear_eq_lem_1076 [Algebra ℤ A] (o) : aeval (R := ℤ) u (WittSubspaceNs304 Γ X o) = WittSubspaceNs304 Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (CoreArithmeticNs4006 Γ X a l i) = CoreArithmeticNs4006 Γ u a l i := fun a l i =>
    (matrix_linear_eq_lem_5140 (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ abelianHeightsDef_16 (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (MatrixLinearNs2262 Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [WittSubspaceNs304, LinearRecurrenceNs128, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] MatrixLinearNs1892 abelianHeightsDef_16 in
theorem matrix_linear_eq_lem_272 (h : M ≤ m) (h' : g₁ ≤ m) (o) : MatrixLinearNs1892 12 m (WittSubspaceNs304 Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => card_le_lem_778 abelian_heights_eq_lem_562 (abelian_heights_eq_lem_562 (by have := r a; omega))
  have p : ∀ a l i, MatrixLinearNs1892 4 m (CoreArithmeticNs4006 Γ X a l i) := fun a l i => matrix_linear_prop_of_mvpoly_poly_lem_38 h (by have := a.2; omega) (fun _ => mvpoly_poly_eq_lem_344 _) fun _ => mvpoly_poly_eq_lem_344 _
  have s : ∀ a J, MatrixLinearNs1892 7 m (LinearRecurrenceNs128 Γ X a J) := fun a J => mvpoly_poly_card_le_lem_12 (c a 4) fun T => (mvpoly_poly_eq_lem_344 _).mul (mvpoly_poly_matrix_le_lem_10 abelian_heights_eq_lem_562 fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [WittSubspaceNs304]
  · exact (MatrixLinearNs1892.mul (j := 9) (mvpoly_poly_matrix_le_lem_10 (card_le_lem_316 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562) fun _ => mvpoly_poly_eq_lem_344 _) (MatrixLinearNs1892.mul (mvpoly_poly_matrix_le_lem_10 abelian_heights_eq_lem_562 fun a => (matrix_det_prop_of_mvpoly_poly_lem (abelian_heights_eq_lem_562 (by have := r a; omega))
      fun _ _ => p _ _ _).mul (matrix_det_prop_of_mvpoly_poly_lem (c a 2) fun _ _ => mvpoly_poly_eq_lem_344 _)) (mvpoly_poly_matrix_le_lem_10 (card_le_lem_306 (mvpoly_poly_card_le_lem_6 fun a => c a 3)) fun _ => mvpoly_poly_eq_lem_344 _))).up
  · exact (MatrixLinearNs1892.core_arithmetic_prop_lem_12 (j := 5) (p _ _ _).up ((mvpoly_poly_eq_lem_344 _).mul (p _ _ _))).up
  · exact (((mvpoly_poly_eq_lem_344 _).mul ((mvpoly_poly_eq_lem_344 _).mul (p _ _ _))).core_arithmetic_prop_lem_12 (mvpoly_poly_card_le_lem_12 abelian_heights_eq_lem_562 fun _ => (mvpoly_poly_eq_lem_344 _).mul (p _ _ _))).up
  · exact (((mvpoly_poly_eq_lem_344 _).mul (s _ _)).core_arithmetic_prop_lem_12 ((mvpoly_poly_eq_lem_344 _).mul (s _ _))).up
theorem MatrixLinearNs310 {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (core_arithmetic_le_lem_5216 a x).trans (core_arithmetic_le_lem_1846
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_4 (j := 0) (m := x) absDef_12 absDef_12))) 1)
theorem submodule_abs_mem_lem_28 {x y : ℕ} (h : x ≤ y) : W x ≤ W y := core_arithmetic_le_lem_1846 (core_arithmetic_le_lem_3260 le_rfl h) 1
theorem matrix_linear_le_lem_1430 (x : ℕ) : x ≤ W x := (core_arithmetic_le_lem_3080 0 x).trans (MatrixLinearNs310 zero_le)
theorem abelian_heights_le_of_abs_lem {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (polynomial_rings_lt_lem_158 : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l polynomial_rings_lt_lem_158]) e0

attribute [local irreducible] W PolynomialRingsNs1172.T abelianHeightsDef_16 affineHeight in
set_option maxHeartbeats 1600000 in
theorem matrix_linear_eq_lem_13616 : matrix_linear_le_lem_1954 := fun polynomial_rings_exists_lem_648 gen h_step_hyp_52348 polynomial_rings_le_lem_1402 M κ δ D k G ok k' j m G₀ U IsCoreArithmeticLePred110 polynomial_rings_le_lem_1506 matrix_linear_ne_zero_lem_760 matrixLinearDef_936 g1 PolynomialRingsNs994 low R => by
  have convexMeasureDef_642 := ok.le
  have l1 := R.le
  have sqrtNormIntegralDef := (core_arithmetic_le_lem_3080 50 j).trans matrix_linear_ne_zero_lem_760
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) polynomial_rings_le_lem_1506 m matrix_linear_ne_zero_lem_760 (polynomial_rings_exists_lem_648 M κ δ k' j G₀ U D R (by omega) polynomial_rings_le_lem_1506)
  obtain ⟨nil, snoc⟩ := h_step_hyp_52348 M κ δ k' j G₀ U D R (by omega) polynomial_rings_le_lem_1506 (W (W m)) matrixLinearDef_936
  have core_arithmetic_le_lem_1308 := Γ.le.trans matrix_linear_ne_zero_lem_760
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => card_le_lem_778 abelian_heights_eq_lem_562 (abelian_heights_eq_lem_562 (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.polynomial_rings_le_lem_1686 a).trans (polynomial_rings_le_lem_4 absDef_12 ((add_assoc _ _ _).trans_le (polynomial_rings_le_lem_990 absDef_12 absDef_12)))
  obtain ⟨c, φ, H⟩ := polynomial_rings_le_lem_1402 Γ.L _ _ (CombinatoricsGraphNs6 Γ) (MatrixLinearNs2 Γ) (MatrixLinearNs1568 Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.CoreArithmeticNs1746 Γ.v
    (primeDef_258 R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (WittSubspaceNs304 Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => matrix_linear_le_lem_32 R (Γ.w a) m X) R.b ok.deg Γ.mvpolyPolySuppDef_10 Γ.lin_indep_exists_lem
    (core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_990 (j := 8) (polynomial_rings_le_lem_990 (polynomial_rings_le_lem_990 (card_sum_eq_lem_42 (mvpoly_poly_card_le_lem_6 fun a => card_le_lem_316 (abelian_heights_eq_lem_562 (by have := r a; omega)) (card_le_lem_778 abelian_heights_eq_lem_562 (abelian_heights_eq_lem_562 (by have := a.2; omega))))
      (card_sum_eq_lem_42 (card_le_lem_316 (card_le_lem_316 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562) (card_le_lem_306 abelian_heights_eq_lem_562)) (mvpoly_poly_card_le_lem_6 fun a => card_le_lem_316 (cf a 0) (cf a 0)))) (card_le_lem_306 (mvpoly_poly_card_le_lem_6 fun a => cf a 2))) (polynomial_rings_le_lem_446 absDef_12 absDef_12))
      ((Fin.sum_univ_two _).trans_le (polynomial_rings_le_lem_990 (polynomial_rings_le_lem_990 (cf 0 4) (card_le_lem_316 (card_le_lem_306 abelian_heights_eq_lem_562) (card_le_lem_778 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562))) (polynomial_rings_le_lem_990 (cf 1 4) (card_le_lem_316 (card_le_lem_306 abelian_heights_eq_lem_562) (card_le_lem_778 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (matrix_linear_eq_lem_272 Γ (by omega) matrix_linear_ne_zero_lem_760 o).up) (fun a o => (matrix_linear_prop_lem_484 R (by omega) (by omega) le_rfl le_rfl (core_arithmetic_le_lem_1264 (wl a m (by omega))) o).up)
    (fun o => by
      rw [matrix_linear_eq_lem_1076]
      rcases o with _ | l | w | t <;> simp only [WittSubspaceNs304, LinearRecurrenceNs128, CoreArithmeticNs4006, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.prop_fld_1984 l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (mvpoly_poly_le_lem_16 R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → PolynomialRingsStruct12) → MatrixLinearNs2262 Γ → ArtinGaloisStruct462, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → PolynomialRingsStruct12) (h : ∀ i, (fun l => (z i l : ArtinGaloisStruct462)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : ArtinGaloisStruct462)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [matrix_linear_eq_lem_1076, mvpoly_poly_le_lem_16] at H
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, affineHeight ![1, (R.b i : ArtinGaloisStruct462)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : ArtinGaloisStruct462)] = algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462 ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.MatrixLinearNs2398.matrix_linear_exists_lem_724]
    exact R.low i
  have matrixLinearDef_510 : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((tensorLiouvilleDef_134 2 0 ((Le.coreArithmeticDef_56 absDef_12).pow (Le.coreArithmeticDef_56 absDef_12)) le_rfl).trans
    (MatrixLinearNs310 (x := m) (by omega)))).trans (matrix_linear_le_lem_1430 _)
  have lw : ∀ x ∈ D.P 1, affineHeight x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := submodule_abs_mem_lem_28 ((core_arithmetic_le_lem_6424 le_rfl).trans (MatrixLinearNs310 (by omega)))
  have H2 := fun z h (e : ¬ Exceptional (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ primeDef_258 R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_486 PolynomialRingsNs994)
    (fun ⟨Q, a, b, d⟩ => e (B.PolynomialRingsNs1214.core_arithmetic_eq_lem_22754 Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.PolynomialRingsNs568.mvpoly_poly_eq_lem_512 ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((MatrixLinearNs70.log_height_abs_exists_lem_2 _ ![R.e 0, p.2]).trans (lw _ (D.norm_sum_le_lem (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) matrixLinearDef_510) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) linear_recurrence_eq_lem_486))
      exact le_of_eq (congrArg affineHeight (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have linear_recurrence_exists_of_matrix_lem_4 : ∀ l < m, ∀ x, tac_step_4 R (W (W m)) l x → ∃ H, D.MatrixLinearNs2764 (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → tac_step_4 R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((core_arithmetic_le_lem_6424 (k := 2) (by
      have := (matrix_linear_le_lem_1430 m).trans (matrix_linear_le_lem_1430 _)
      exact polynomial_rings_le_lem_990 (polynomial_rings_le_lem_990 absDef_12 absDef_12) (polynomial_rings_le_lem_4 absDef_12 absDef_12))).trans (MatrixLinearNs310 (by omega))), b.2⟩⟩, fun z h => a.2 z (D.norm_sum_le_lem (matrix_linear_le_lem_1430 _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, tac_step_4 R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, tac_step_4 R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (linear_recurrence_exists_of_matrix_lem_4 l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.norm_sum_le_lem g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [WittSubspaceNs304, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → ArtinGaloisNs1316 M ArtinGaloisStruct462, ∀ a l, P a l = C.matrixLinearDef_1116 fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ submodule_val_le_lem_2 _
  have ev : ∀ z a l i, CoreArithmeticNs4006 Γ (u z) a l i = aeval (fun l => (z i l : ArtinGaloisStruct462)) (P a l) := fun z a l i => by rw [hP, matrix_linear_eq_lem_13092, hu]; rfl
  have IsSubmoduleAbsExistsPred82 : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have artin_galois_eq_lem_1126 : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X ArtinGaloisStruct462 i)
  have matrix_det_eq_lem_252 : ∀ Q : ArtinGaloisNs1316 M ArtinGaloisStruct462, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → PolynomialRingsStruct12, WittSubspaceNs304 Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : ArtinGaloisStruct462)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((polynomial_rings_le_lem_990 (j := 0) absDef_12 absDef_12).trans ((MatrixLinearNs310 (x := m) (by omega)).trans
        ((matrix_linear_le_lem_1430 _).trans (matrix_linear_le_lem_1430 _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := matrix_linear_mem_lem_2228 a b.2.2
    rw [h_val_hyp_172, PolynomialRingsNs6.polynomial_rings_eq_of_mvpoly_poly_lem_856 q, PolynomialRingsNs6.polynomial_rings_eq_of_mvpoly_poly_lem_856 d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.norm_sum_le_lem ((matrix_linear_le_lem_1430 _).trans g1) y2, core_arithmetic_le_lem_1694, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.IsCoreArithmeticExistsPred526 l,
      (Ideal.Quotient.eq.2 (matrix_det_eq_lem_252 _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [WittSubspaceNs304, ev, artin_galois_eq_lem_1126, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [IsSubmoduleAbsExistsPred82] using (n₀.2.1 a).2, tac_step_4 R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    linear_recurrence_exists_of_matrix_lem_4, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : ArtinGaloisStruct462)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ ArtinGaloisStruct462 D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (matrix_det_eq_lem_252 (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ ArtinGaloisStruct462 _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [WittSubspaceNs304, ev, artin_galois_eq_lem_1126, IsSubmoduleAbsExistsPred82, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((IsSubmoduleAbsExistsPred82 z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ ArtinGaloisStruct462 D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [WittSubspaceNs304, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => mvpoly_poly_val_exists_lem_12 O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (prod_eq_lem_464 R O _ _ _).trans ?_⟩
    rw [max_eq_left (show valDef_34 O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (matrix_linear_eq_of_mvpoly_poly_lem_274 R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : ArtinGaloisStruct462, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ sum_iff_lem_44 (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (LinearRecurrenceNs128 Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have core_arithmetic_le_lem_4728 : u z (.inr (.inr (some ⟨a, J₀⟩))) * LinearRecurrenceNs128 Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * LinearRecurrenceNs128 Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (LinearRecurrenceNs128 Γ _ a J₀), ← core_arithmetic_le_lem_4728, mul_div_cancel_left₀ _ (n.2.2 _), LinearRecurrenceNs128, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, IsSubmoduleAbsExistsPred82, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact PolynomialRingsNs6.polynomial_rings_eq_of_mvpoly_poly_lem_856 (hom a _) _ _)
  have mvpoly_poly_eq_lem_1986 : affineHeight (matrix_linear_le_lem_32 R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (witt_subspace_le_lem_482 (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : ArtinGaloisStruct462)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => abelianHeightsDef_16 ((fun i => (R.b i : ArtinGaloisStruct462)) ∘ R.f l) x)^[m] (fun l => (z i l : ArtinGaloisStruct462)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((abs_sum_le_lem_146 m fun i l => (fun x l => abelianHeightsDef_16 ((fun i => (R.b i : ArtinGaloisStruct462)) ∘ R.f l) x)^[m] (fun l => (z i l : ArtinGaloisStruct462)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [witt_subspace_eq_lem_3438, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((matrix_sum_le_lem_14 _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := matrix_linear_exists_lem_842 R ok m 1 (D.norm_sum_le_lem matrixLinearDef_510 (h' i).1)
      rw [witt_subspace_eq_lem_3438, e]
      exact mul_le_mul_of_nonneg_left ((abs_exists_lem_120 t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg affineHeight ht).trans_le ((abs_exists_lem_120 _ _).trans (le_trans (le_of_eq (congrArg affineHeight (funext fun J => congrFun (hu z) _))) ((abelian_heights_le_of_abs_lem (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add mvpoly_poly_eq_lem_1986 le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans MatrixLinearNs16.one))))))
  exact_mod_cast (polynomial_rings_le_lem_990 (j := 6) (core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_990 (polynomial_rings_le_lem_4 (polynomial_rings_le_lem_4 absDef_12 absDef_12) absDef_12) (wl a k' le_rfl))) (polynomial_rings_le_lem_4 absDef_12 absDef_12) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end CoreArithmeticNs1970.P
