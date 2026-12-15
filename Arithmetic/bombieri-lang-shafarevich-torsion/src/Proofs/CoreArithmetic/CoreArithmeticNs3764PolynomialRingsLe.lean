import Proofs.CoreArithmetic.CoreArithmeticNs3764PolynomialRingsEq

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialRingsNs1080.CoreArithmeticNs3764
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.MatrixLinearNs1998.InjTypeclass
variable {Γ : CoreArithmeticNs2664} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem polynomial_rings_le_lem_12 (Γ : CoreArithmeticNs2664) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (core_arithmetic_eq_zero_lem_388 (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (core_arithmetic_eq_zero_lem_780 z.2)
theorem polynomial_rings_le_lem_16 (Γ : CoreArithmeticNs2664) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (core_arithmetic_eq_zero_lem_388 (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (tot_deg_le_lem_164 z.2)
theorem polynomial_rings_le_lem_2 (Γ : CoreArithmeticNs2664) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := core_arithmetic_eq_lem_16074 (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem det_eq_lem_342 (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem core_arithmetic_eq_lem_14340 (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) (hH : WittSubspaceNs282 Γ H) :
    PolynomialRingsNs1076 Γ fun a => R (F a) (G a) (H a) := by
  have h : PolynomialRingsNs1076 (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.core_arithmetic_eq_lem_22754 _ id _ hR .id core_arithmetic_ne_zero_lem_70, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := polynomial_rings_le_lem_12 (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (polynomial_rings_le_lem_2 (U (U Γ)) z 1).trans (polynomial_rings_le_lem_12 (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (polynomial_rings_le_lem_2 (U (U Γ)) z 2).trans ((polynomial_rings_le_lem_2 (U Γ) z.1 1).trans (polynomial_rings_le_lem_12 Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.finrank_det_le_of_submodule_matrix_lem (k.finrank_det_le_of_submodule_matrix_lem (k.finrank_det_le_of_submodule_matrix_lem h (k.core_arithmetic_eq_lem_20546 (k.core_arithmetic_eq_lem_20546 hF))) (k.core_arithmetic_eq_lem_20546 hG)) hH :)
theorem mvpoly_poly_tot_deg_exists_lem_18 (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) (hH : WittSubspaceNs282 Γ H) : PolynomialRingsNs1076 Γ fun a => F a = G a + H a := (k.core_arithmetic_eq_lem_14340 (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem core_arithmetic_eq_lem_13686 (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) (hH : WittSubspaceNs282 Γ H) : PolynomialRingsNs1076 Γ fun a => F a = G a * H a := (k.core_arithmetic_eq_lem_14340 (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a + G a := (k.mvpoly_poly_tot_deg_exists_lem_18 (k.polynomialRingsDef_42 Γ) (k.core_arithmetic_eq_lem_20546 hF) (k.core_arithmetic_eq_lem_20546 hG) :)
theorem mul (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a * G a := (k.core_arithmetic_eq_lem_13686 (k.polynomialRingsDef_42 Γ) (k.core_arithmetic_eq_lem_20546 hF) (k.core_arithmetic_eq_lem_20546 hG) :)
theorem abelian_heights_lt_lem_46 (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a - G a :=
  polynomial_rings_eq_lem_78 (k.mvpoly_poly_tot_deg_exists_lem_18 (k.core_arithmetic_eq_lem_20546 hF) (k.polynomialRingsDef_42 Γ) (k.core_arithmetic_eq_lem_20546 hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem mvpoly_poly_eq_lem_20 (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 Γ fun _ => 0 := polynomial_rings_eq_lem_78 (k.mvpoly_poly_tot_deg_exists_lem_18 (k.polynomialRingsDef_42 Γ) (k.polynomialRingsDef_42 Γ) (k.polynomialRingsDef_42 Γ)) fun _ => left_eq_add.symm
theorem mvpoly_poly_eq_lem (Γ : CoreArithmeticNs2664) : WittSubspaceNs282 Γ fun _ => 1 :=
  polynomial_rings_eq_lem_78 (k.core_arithmetic_eq_lem_264 (k.core_arithmetic_eq_lem_13686 (k.polynomialRingsDef_42 Γ) (k.polynomialRingsDef_42 Γ) (k.polynomialRingsDef_42 Γ)) (k.core_arithmetic_eq_lem_174 (k.mvpoly_poly_tot_deg_exists_lem_18 (k.polynomialRingsDef_42 Γ) (k.polynomialRingsDef_42 Γ) (k.polynomialRingsDef_42 Γ)))) fun _ => core_arithmetic_iff_lem_852 _
theorem artin_galois_eq_lem_8180 [DecidablePred P] (h : PolynomialRingsNs1076 Γ P) (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => if P a then F a else G a :=
  polynomial_rings_eq_lem_78 (k.core_arithmetic_eq_lem_20328 (k.polynomial_rings_eq_lem_4466 (k.core_arithmetic_le_lem_90 Γ) h) (k.eq (k.polynomialRingsDef_42 Γ) (k.core_arithmetic_eq_lem_20546 hF)) (k.eq (k.polynomialRingsDef_42 Γ) (k.core_arithmetic_eq_lem_20546 hG))) fun _ => core_arithmetic_eq_lem_6280 _ _ _
theorem coreArithmeticDef_72 (hn : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.core_arithmetic_eq_lem_22754 _ id _ Γ.L.add .id (core_arithmetic_eq_lem_60 hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (polynomial_rings_le_lem_2 Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (det_eq_lem_342 ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [polynomial_rings_le_lem_12, e1, polynomial_rings_le_lem_16, add_zero]

theorem core_arithmetic_eq_lem_10050 [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) (hn : PolynomialRingsNs1072 Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : WittSubspaceNs282 (Γ.primeDef_258 ι) fun z => s z.1 0 z.2)
    (hψ : WittSubspaceNs282 (((N Γ).polynomialRingsDef_562 fun z => ι z.1).primeDef_258 fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : WittSubspaceNs282 (Γ.primeDef_258 ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : PolynomialRingsNs1072 Γ fun a => n a + 1 := core_arithmetic_eq_lem_12164 hn _ .succ fun _ => rfl
  have h_step_hyp_2486 := k.submoduleDef_184 (k.matrix_linear_eq_zero_of_norm_lem_2 n1) t
  have polynomial_rings_le_lem_1280 := k.matrix_linear_eq_lem_120 Γ fun a => Fin (n a + 1) × ι a
  have vA := k.core_arithmetic_eq_lem_9548 Γ fun a => Fin (n a + 1) × ι a
  have init : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.core_arithmetic_eq_lem_10620 (Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : PolynomialRingsNs280 ((Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a).primeDef_258 fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := convex_measure_eq_zero_lem_18 _ fun _ => rfl
    exact (k.polynomial_rings_exists_lem_342 (k.polynomial_rings_eq_lem_72 polynomial_rings_le_lem_1280 t) (k.eq (k.core_arithmetic_eq_lem_4396 vA (k.IsMatrixLinearLePred76 (Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.mvpoly_poly_eq_lem_28 e d)) (k.polynomial_rings_eq_lem_7108 h0 polynomial_rings_le_lem_1280)) :)
  have step : PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have coreArithmeticDef_2210 := k.IsMatrixLinearLePred76 (Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.core_arithmetic_eq_lem_20708 (k.core_arithmetic_eq_lem_10620 (Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := core_arithmetic_eq_lem_12164 d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := core_arithmetic_eq_lem_12164 d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have matrix_linear_eq_lem_9940 := core_arithmetic_eq_lem_12164 d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have polynomialRingsDef_1172 := k.IsMatrixLinearLePred76 ((Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a).primeDef_258 fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.core_arithmetic_eq_lem_4396 vA (k.polynomial_rings_eq_of_matrix_lem_166 coreArithmeticDef_2210 polynomialRingsDef_1172)
      (k.mvpoly_poly_eq_lem_28 (k.matrix_det_sum_eq_lem polynomialRingsDef_1172 e2) (k.core_arithmetic_eq_lem_10620 ((Γ.polynomialRingsDef_562 fun a => Fin (n a + 1) × ι a).primeDef_258 fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.core_arithmetic_eq_lem_2602 (Γ := N Γ) (fun z => ι z.1) (k.polynomial_rings_eq_lem_72 (k.IsMatrixLinearLePred76 Γ fun _ => ℕ) t) hψ (k.witt_subspace_eq_lem_6 (fun _ => ℕ) (k.polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_le_lem_1280 coreArithmeticDef_2210) matrix_linear_eq_lem_9940) Y d2
    exact (k.polynomial_rings_exists_lem_342 (k.polynomial_rings_eq_lem_72 polynomial_rings_le_lem_1280 (k.submoduleDef_184 (k.matrix_linear_eq_zero_of_norm_lem_2 hn) t)) (k.eq (k.core_arithmetic_eq_lem_4396 vA coreArithmeticDef_2210 (k.mvpoly_poly_eq_lem_28 e1 d2)) Z) :)
  have m0 := k.IsMvpolyPolyLtPred22 (k.IsMatrixLinearLePred76 Γ ι) fun _ => Unit
  have m1 := k.artin_galois_le_lem_818 (fun a => Fin (n a + 1) × ι a) m0
  have log_sum_prod_exists_lem := k.matrix_linear_eq_lem_120 (U (Γ.primeDef_258 ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := core_arithmetic_eq_lem_12164 (k.matrix_det_sum_eq_lem (k.polynomial_rings_eq_of_matrix_lem_166 m0 log_sum_prod_exists_lem) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.matrix_det_sum_eq_lem (k.polynomial_rings_eq_of_matrix_lem_166 (k.core_arithmetic_le_lem_90 (Γ.primeDef_258 ι)) log_sum_prod_exists_lem) (k.core_arithmetic_eq_lem_10620 Γ ι)
  have A := k.sum_eq_lem_680 (k.polynomial_rings_eq_lem_72 m0 h_step_hyp_2486) (k.core_arithmetic_eq_lem_240 (k.polynomial_rings_eq_lem_4466 m1 (k.core_arithmetic_eq_lem_264 init step)) (k.eq (k.polynomial_rings_eq_lem_48 log_sum_prod_exists_lem (k.polynomialRingsDef_42 (Γ.primeDef_258 ι))) (k.core_arithmetic_eq_lem_4396 vA m1 (k.mvpoly_poly_eq_lem_28 e1 e2))))
  exact polynomial_rings_eq_lem_78 A fun z => core_arithmetic_eq_lem_13682 (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem core_arithmetic_eq_lem_15794 (hn : PolynomialRingsNs1072 Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : WittSubspaceNs282 Γ fun a => s a 0)
    (hψ : WittSubspaceNs282 (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : WittSubspaceNs282 Γ fun a => s a (n a) :=
  (k.core_arithmetic_eq_lem_4396 (k.core_arithmetic_eq_lem_10050 (k.core_arithmetic_eq_lem_19620 Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.polynomial_rings_eq_lem_48 (k.IsMatrixLinearLePred76 Γ fun _ => Unit) h0 :)
    (k.polynomial_rings_eq_lem_48 (k.IsMatrixLinearLePred76 (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (convex_measure_eq_zero_lem_18 (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : WittSubspaceNs282 Γ F) (hn : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => F a ^ n a :=
  k.core_arithmetic_eq_lem_15794 hn (fun a m => F a ^ m) (fun a _ u => u * F a) (matrix_linear_le_lem_368 (k.mvpoly_poly_eq_lem Γ) fun _ => pow_zero _)
    (k.mul (k.polynomialRingsDef_42 (N Γ)) (k.core_arithmetic_eq_lem_20546 (k.polynomial_rings_eq_lem_48 (k.IsMatrixLinearLePred76 Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (hn : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => (n a : ℂ) :=
  k.core_arithmetic_eq_lem_15794 hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (matrix_linear_le_lem_368 (k.mvpoly_poly_eq_lem_20 Γ) fun _ => Nat.cast_zero)
    (k.add (k.polynomialRingsDef_42 (N Γ)) (k.mvpoly_poly_eq_lem (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : PolynomialRingsNs280 Γ z) : WittSubspaceNs282 Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.artin_galois_eq_lem_8180 (k.tot_deg_eq_of_mvpoly_poly_lem_16 h (k.num.1 Γ _ _ a a).2.2.1) (k.polynomial_rings_eq_of_mvpoly_poly_lem_4 a) (k.abelian_heights_lt_lem_46 (k.mvpoly_poly_eq_lem_20 Γ) (k.polynomial_rings_eq_of_mvpoly_poly_lem_4 a))
  exact matrix_linear_le_lem_368 b fun a => inj_iff_lem_14 (z a)
section
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) {x : ∀ a, ι a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x)
include t hx
theorem ext (c : ℂ) (hc : WittSubspaceNs282 (U (N Γ)) fun _ => c) : WittSubspaceNs282 (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.IsMvpolyPolyLtPred22 (k.IsMatrixLinearLePred76 Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.IsMatrixLinearLePred76 (U (N Γ)) fun z => ι z.1.1
  have e1 := core_arithmetic_eq_lem_12164 (k.core_arithmetic_eq_lem_10620 (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.tot_deg_eq_of_mvpoly_poly_lem_16 e1 (k.matrix_det_sum_eq_lem (k.polynomial_rings_eq_of_matrix_lem_166 (k.core_arithmetic_le_lem_90 (N Γ)) m1) (k.core_arithmetic_eq_lem_10620 Γ fun _ => ℕ))
  have A := k.core_arithmetic_eq_lem_264 (k.polynomial_rings_exists_lem_342 (k.polynomial_rings_eq_lem_72 m0 t) (k.core_arithmetic_eq_lem_240 e (k.eq (k.polynomial_rings_eq_lem_48 m1 (k.polynomialRingsDef_42 (N Γ))) (k.polynomial_rings_eq_lem_7108 hx m0))))
    (k.core_arithmetic_eq_lem_240 (k.polynomial_rings_exists_lem_342 (k.polynomial_rings_eq_lem_72 m0 t) (k.core_arithmetic_eq_lem_174 e)) (k.eq (k.polynomialRingsDef_42 (N Γ)) hc))
  exact polynomial_rings_eq_lem_78 A fun z => core_arithmetic_iff_of_inj_lem_4 inj (x z.1.1) c (z.2 ()) z.1.2
theorem core_arithmetic_prop_lem_8 : WittSubspaceNs282 Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.core_arithmetic_eq_lem_15794 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (matrix_linear_le_lem_368 (k.mvpoly_poly_eq_lem_20 Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.polynomialRingsDef_42 (N Γ)) (k.core_arithmetic_eq_lem_20546 (k.ext t hx 0 (k.mvpoly_poly_eq_lem_20 _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact matrix_linear_le_lem_368 A fun a => sum_ext inj (x a) (h a).1
theorem sum_prod_mem_of_mvpoly_poly_lem : WittSubspaceNs282 Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.core_arithmetic_eq_lem_15794 (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (matrix_linear_le_lem_368 (k.mvpoly_poly_eq_lem Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.polynomialRingsDef_42 (N Γ)) (k.core_arithmetic_eq_lem_20546 (k.ext t hx 1 (k.mvpoly_poly_eq_lem _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact matrix_linear_le_lem_368 A fun a => prod_ext inj (x a) (h a).1
theorem abs_le_lem_10 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 ι) fun z => φ z.1 z.2) (hn : PolynomialRingsNs1072 Γ n) : IsPolynomialRingsEqPred490 Γ fun a => (φ a)^[n a] (x a) :=
  (k.core_arithmetic_eq_lem_10050 t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.polynomial_rings_eq_lem_7108 hφ (k.artin_galois_le_lem_818 ι (k.IsMatrixLinearLePred76 Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) : IsPolynomialRingsEqPred490 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := linear_recurrence_eq_of_computable_lem (Γ := U (Γ.primeDef_258 ι)) (Δ := U (Γ.primeDef_258 fun a => Option (ι a))) rfl hx pp
  have p : PolynomialRingsNs1076 (U (Γ.primeDef_258 fun a => Option (ι a))) fun b => ((U (Γ.primeDef_258 fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.card_abs_prod_le_lem ⟨fun k => k.unpair.2 = 0, core_arithmetic_eq_zero_lem_70, fun _ => Iff.rfl⟩
  have A := k.core_arithmetic_eq_lem_20328 p (k.eq (k.polynomialRingsDef_42 (Γ.primeDef_258 fun a => Option (ι a))) (k.mvpoly_poly_eq_lem _)) r1
  refine polynomial_rings_eq_lem_78 A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact core_arithmetic_iff_lem_14 (core_arithmetic_iff_lem_250 (c := Γ.enc a) rfl) Iff.rfl
  · have e := core_arithmetic_eq_zero_lem_290 (c := Γ.enc a) (n := cd i) rfl
    exact core_arithmetic_iff_lem_20 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem core_arithmetic_eq_lem_8516 {x : ∀ a, ι a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) {y : ∀ a, κ a → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y) : IsPolynomialRingsEqPred490 Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := linear_recurrence_eq_of_computable_lem (Γ := U (Γ.primeDef_258 ι)) (Δ := U (Γ.primeDef_258 fun a => ι a ⊕ κ a)) rfl hx absDef_232
  obtain ⟨S, s1, s2⟩ := linear_recurrence_eq_of_computable_lem (Γ := U (Γ.primeDef_258 κ)) (Δ := U (Γ.primeDef_258 fun a => ι a ⊕ κ a)) rfl hy absDef_232
  have p : PolynomialRingsNs1076 (U (Γ.primeDef_258 fun a => ι a ⊕ κ a)) fun b => ((U (Γ.primeDef_258 fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.card_abs_prod_le_lem ⟨fun k => k.unpair.2 % 2 = 0, combinatorics_graph_eq_lem_5482, fun _ => Iff.rfl⟩
  have A := k.core_arithmetic_eq_lem_20328 p r1 s1
  refine polynomial_rings_eq_lem_78 A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := core_arithmetic_eq_zero_lem_602 (c := Γ.enc a) (n := cd i) rfl
    exact core_arithmetic_iff_lem_14 e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := core_arithmetic_eq_zero_lem_654 (c := Γ.enc a) (n := cd i) rfl
    exact core_arithmetic_iff_lem_20 e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem core_arithmetic_eq_lem_20320 (mor : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred1008) (core_arithmetic_eq_lem_18562 : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsEqPred162) (core_arithmetic_eq_lem_18274 : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsIffPred30) (num : PolynomialRingsNs1080.MatrixLinearNs1998.CoreArithmeticNs938) : PolynomialRingsNs1080.MatrixLinearNs1998.IsSumProdEqPred4 := by
  have k : K := ⟨mor, core_arithmetic_eq_lem_18562, core_arithmetic_eq_lem_18274, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.abelian_heights_lt_lem_46 hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.artin_galois_eq_lem_8180 hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.coreArithmeticDef_72 h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.core_arithmetic_prop_lem_8 t hx, k.sum_prod_mem_of_mvpoly_poly_lem t hx, k.opt hx, fun κ _ y hy => k.core_arithmetic_eq_lem_8516 hx hy, fun F hF => (k.core_arithmetic_eq_lem_21386 t hF hx :), fun φ n hφ hn => k.abs_le_lem_10 t hx hφ hn⟩
end PolynomialRingsNs1080.CoreArithmeticNs3764
