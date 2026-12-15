import Proofs.ComplexAnalytic.QComplexAnalyticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L PureShimura.CoreArithmeticNs1968.Q Filter Topology
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Lie (MatrixLinearNs34)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {q c : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {Z a z : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l}
  {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {N M : ℕ} {θ : CoreArithmeticNs1920 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N} {ξ : g.R →+* ℂ}

theorem norm_le_of_matrix_abs_lem_2 {n : ℕ} {A B : CoreArithmeticNs1920 n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : CoreArithmeticNs1920 m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : CoreArithmeticNs1920 m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, matrix_linear_eq_lem_4104, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ matrix_linear_eq_lem_4104 (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem val_eq_lem_8 (F : Type) [Field F] [CharZero F] (t : IsPolynomialRingsEqPred490 D.n ℤ) : (ad D.L ℚ (submoduleDef_248 t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, submoduleDef_248]
theorem mvpoly_poly_coeff_ne_zero_lem_2 (G : GeneralPosition D U t y) : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := by
  rw [matrix_eq_lem_1910, neg_eq_zero, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← val_eq_lem_8]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem matrix_linear_eq_of_ideal_lem (p : PolynomialRingsNs8 s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (mvpoly_poly_eq_lem_294.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.sum_eq_lem_1098 (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem mvpolyPolyDef_720 (T : CoreArithmeticNs1748 D t θ M) (p : PolynomialRingsNs8 s E 0 y) (h : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0) : mvpoly_poly_eq_lem_4 θ y = y ∧ ∃ c, MatrixLinearNs34 s.H.L c ∧ CoreArithmeticNs3732 s.H s.μ c ∧
    E * coeff_deg_sum_mem_lem θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := T.2.2 1 one_pos
  rw [pow_one] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0 := fun i => (eq_or_ne (submoduleDef_248 t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, sum_eq_zero_lem_176, zero_mulVec]⟩) fun e => ⟨_, e, matrix_linear_eq_zero_lem_986 _⟩
  have e1 := @norm_le_of_matrix_abs_lem_2 _ _ _ T.2.1 0 1 (fun a => by simpa using (linear_recurrence_eq_lem_500 a).2) (by simpa using o)
  have e2 := @norm_le_of_matrix_abs_lem_2 _ _ _ linear_recurrence_eq_lem_486 1 0 (fun a => by simpa using (linear_recurrence_eq_lem_500 a).1) (by simpa [linear_recurrence_eq_lem_500] using o)
  have f : mvpoly_poly_eq_lem_4 θ y = y := by
    simpa [mvpoly_poly_eq_lem_4] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [matrix_eq_lem_1910, neg_eq_zero, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← val_eq_lem_8] at h
      simpa using h)
  have f' : mvpoly_poly_eq_lem_4 θ⁻¹ y = y := by rw [← f, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 T.1, matrix_linear_ne_zero_lem_240, f]
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := complex_analytic_exists_lem_66 p (f' ▸ complex_analytic_eq_lem_962 (E' := E * coeff_deg_sum_mem_lem θ) p (core_arithmetic_eq_lem_25606 T.1) (by
    rw [Matrix.mul_assoc, ← PureShimura.CoreArithmeticNs1734.K.matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 T.1, PureShimura.CoreArithmeticNs1734.K.matrix_mem_lem_142, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (mvpoly_poly_eq_lem_294.1 p).2.1
  refine ⟨f, c, c1, c2, matrix_linear_eq_lem_12938, fun z => ?_⟩
  rw [← u.sum_eq_lem_1098 z, sub_mulVec, sub_eq_zero, one_mulVec]
  have combinatoricsGraphDef_634 : ∀ a, E *ᵥ coeff_deg_sum_mem_lem θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) matrix_linear_eq_lem_12938).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (combinatoricsGraphDef_634 _).symm.trans ((e1 (fun a => val_eq_lem_8 ℂ t ▸ u.matrix_linear_eq_lem_13958 _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.matrix_linear_eq_lem_13958 _ _).symm.trans (val_eq_lem_8 ℂ t ▸ (e2 combinatoricsGraphDef_634 (b.trans (by simp))).trans (by simp))⟩
theorem val_ne_zero_lem_46 (A : IsPolynomialRingsEqPred386 s U t y Λ (q * E)) (u : MatrixLinearNs34 s.H.L q) : z ∈ E.mulVec '' convexMeasureDef_320 D U t y ↔ q *ᵥ z ∈ contDef_50 s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem matrix_linear_mem_of_submodule_lem_186 (gt : IsArtinGaloisIffPred64) (A : IsPolynomialRingsEqPred386 s U t y Λ (q * E)) (u : MatrixLinearNs34 s.H.L q) : z ∈ E.mulVec '' convexMeasureDef_320 D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ MatrixLinearNs1736 s Λ (q *ᵥ z) := by
  rw [val_ne_zero_lem_46 A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem artin_galois_ne_zero_lem_16 (h : g.ArtinGaloisNs2186 ξ y E) : PolynomialRingsNs8 s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, core_arithmetic_eq_zero_lem_780, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem polynomial_rings_eq_lem_3516 (C : D.LinearRecurrenceNs6) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem artin_galois_ne_zero_lem_332 (h : g.ArtinGaloisNs2186 ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (polynomial_rings_eq_lem_3516 C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem polynomial_rings_exists_lem_10 (h : MatrixLinearNs34 s.H.L q) : IsArtinGaloisNeZeroPred6 s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
