import Proofs.CoreArithmetic.ArtinGaloisNs1316NormLePred22

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura PureShimura.L Matrix Complex
open PureShimura.ComplexAnalyticNs6 (matrix_linear_eq_lem_128)
variable {D : PolynomialRingsNs280} {N m e e' : ℕ} {s : AbelianHeightsNs16 N} {ι κ : Type}

theorem CombinatoricsGraphNs366.matrix_linear_eq_lem_120 [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : CombinatoricsGraphNs366 s m e A) (b : ∀ i, ConvexMeasureGenNs s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : ConvexMeasureGenNs s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .core_arithmetic_prop_lem_8 _ l (c.trans (ConvexMeasureGenNs.coreArithmeticDef_106 _)) fun k => (a i k).mul (b k)
theorem CombinatoricsGraphNs366.coeff_eq_lem_2 {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : CombinatoricsGraphNs366 s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → IsPolynomialRingsEqPred490 D.n ℂ}
include hn hc l
theorem cont_eq_lem_186 (a : ∀ i, ConvexMeasureGenNs s m e (x · i)) : CombinatoricsGraphNs366 s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (ConvexMeasureGenNs.core_arithmetic_prop_lem_8 Finset.univ l (hn.trans (ConvexMeasureGenNs.coreArithmeticDef_106 _)) fun i => (a i).mul (CombinatoricsGraphNs366.coeff_eq_lem_2 (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem matrix_linear_eq_lem_9996 (a : ∀ i, ConvexMeasureGenNs s m e (x · i)) : CombinatoricsGraphNs366 s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ CombinatoricsGraphNs366 s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → IsPolynomialRingsEqPred490 D.n ℂ, (∀ i, ConvexMeasureGenNs s m (e + 1) (x · i)) → CombinatoricsGraphNs366 s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((CombinatoricsGraphNs366.mvpoly_poly_eq_lem l).add (cont_eq_lem_186 hn hc l a)).add (((cont_eq_lem_186 hn hc l a).mul (cont_eq_lem_186 hn hc l a) l hn).matrix_linear_le_lem_2338 (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [PolynomialRingsNs280.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).matrix_linear_le_lem_2338 (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem core_arithmetic_eq_lem_6054 : CombinatoricsGraphNs366 s m 3 (fun _ => matrix_linear_mem_lem_2370 D.L ℂ) ∧ CombinatoricsGraphNs366 s m (s.b + 6) fun _ => (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ := by
  have a : CombinatoricsGraphNs366 s m 3 fun _ => matrix_linear_mem_lem_2370 D.L ℂ := fun i j => (ConvexMeasureGenNs.core_arithmetic_prop_lem_8 Finset.univ l (hn.trans (ConvexMeasureGenNs.coreArithmeticDef_106 _)) fun r =>
    (CombinatoricsGraphNs366.coeff_eq_lem_2 (M := (D.L.c i).map Int.cast) l (hc i)).mul (CombinatoricsGraphNs366.coeff_eq_lem_2 (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [matrix_linear_mem_lem_2370, trace, Matrix.mul_apply]
  refine ⟨a, (((a.matrix_linear_eventually_lem_2 l hn).matrix_linear_le_lem_2338 (c := (matrix_linear_mem_lem_2370 D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (matrix_linear_mem_lem_2370 D.L ℂ).det = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := det_ne_zero_lem_14 (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem core_arithmetic_eq_lem_4422 {σ τ : (Fin N → ℂ) → MatrixLinearNs2886 D (Fin N)} (a : CombinatoricsGraphNs366 s m e σ) (b : CombinatoricsGraphNs366 s m e τ) :
    CombinatoricsGraphNs366 s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ CombinatoricsGraphNs366 s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : CombinatoricsGraphNs366 s m (2 * e + 4) fun v => core_arithmetic_le_lem_90 (σ v) (τ v) := fun i p =>
    ((cont_eq_lem_186 hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).matrix_linear_eq_lem_120 (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.det_ne_zero_of_lin_indep_lem b).mono le_rfl (by omega)).det_ne_zero_of_lin_indep_lem u, (((b.matrix_linear_le_lem_2338 (by norm_num)).det_ne_zero_of_lin_indep_lem (a.matrix_linear_le_lem_2338 (by norm_num))).mono le_rfl (by omega)).det_ne_zero_of_lin_indep_lem
    fun i p => u i p.swap⟩
end

theorem core_arithmetic_prop_of_det_norm_lem (K : MatrixLinearNs826.CoreArithmeticNs812 D) {s : AbelianHeightsNs16 K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : CoreArithmeticNs1920 D.n ℂ} (h_step_hyp_24770 : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, ConvexMeasureGenNs s 3 0 (· p)) (ht : ∀ b, ConvexMeasureGenNs s 3 2 (t b))
    (hd : ConvexMeasureGenNs s 3 (4 * s.b) fun v => (matrix_linear_eq_lem_128 t v).det⁻¹) : CombinatoricsGraphNs366 s 2 3 (matrix_linear_eq_lem_128 t) ∧ CombinatoricsGraphNs366 s 0 (300 * s.b) (ArtinGaloisNs516 K t ε) ∧ CombinatoricsGraphNs366 s 0 (300 * s.b) (coreArithmeticDef_1510 K t ε Ψ) ∧
      (∀ r, CombinatoricsGraphNs366 s 0 (300 * s.b) fun v => towerBound K t ε Ψ v r) ∧ CombinatoricsGraphNs366 s 0 (300 * s.b) fun v => (ArtinGaloisNs516 K t ε v)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * ArtinGaloisNs516 K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have convexMeasureDef_642 : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := core_arithmetic_eq_lem_6054 hn hc l
  have p : CombinatoricsGraphNs366 s 1 (2 * s.b) fun _ => tensor_liouville_eq_lem K := (k'.mul (CombinatoricsGraphNs366.coeff_eq_lem_2 (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := CombinatoricsGraphNs366.coeff_eq_lem_2 (M := K.B) l fun i j => (hA i j).2
  have E := CombinatoricsGraphNs366.coeff_eq_lem_2 (M := ε) l fun i j => (he i j).1
  have j : CombinatoricsGraphNs366 s 2 3 (matrix_linear_eq_lem_128 t) := fun b q => (ht b).deriv_sum_eq_of_coeff_lem q
  have mvpolyPolyDef_950 := j.mono one_le_two le_rfl
  have j' : CombinatoricsGraphNs366 s 1 (6 * s.b) fun v => (matrix_linear_eq_lem_128 t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (mvpolyPolyDef_950.matrix_linear_eventually_lem_2 l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, ConvexMeasureGenNs s 1 (7 * s.b) fun v => ((2 : ℂ) • IsNormLePred22 K t v) q := fun q => (((ConvexMeasureGenNs.core_arithmetic_prop_lem_8 Finset.univ l (hN.trans (ConvexMeasureGenNs.coreArithmeticDef_106 _))
    fun i => j.deriv_sum_eq_of_coeff_lem j' l n' i i q).matrix_linear_le_lem_2338 (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, IsNormLePred22, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_9996 hn hc l (x := measurableDef_2 K t) (p.matrix_linear_eq_lem_120 c l hN)
  obtain ⟨h3, h4⟩ := matrix_linear_eq_lem_9996 hn hc l (x := fun v => K.B *ᵥ v) (B.matrix_linear_eq_lem_120 (fun q => (co q).mono l le_rfl) l hN)
  have g : CombinatoricsGraphNs366 s 1 (37 * s.b) (matrixLinearDef_1624 K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : CombinatoricsGraphNs366 s 1 (37 * s.b) (coreArithmeticDef_2804 K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := core_arithmetic_eq_lem_4422 hn hc l (e := 44 * s.b) ((g.mul (p.mul mvpolyPolyDef_950.mvpoly_poly_eq_lem_4 l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : CombinatoricsGraphNs366 s 1 (2 * (44 * s.b) + 4) (ArtinGaloisNs516 K t ε) := r.det_ne_zero_of_lin_indep_lem (E.mono le_rfl (by omega))
  have G' : CombinatoricsGraphNs366 s 0 (164 * s.b) (coreArithmeticDef_1510 K t ε Ψ) := fun i => i.rec (((r'.mvpoly_poly_eq_lem_4.mul k l hn).mul ((g.mul (CombinatoricsGraphNs366.coeff_eq_lem_2 (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.deriv_sum_eq_of_coeff_lem (j'.mono zero_le_one le_rfl) convexMeasureDef_642 n' q)
    convexMeasureDef_642 hn).mono le_rfl (by omega), ((G.mvpoly_poly_eq_lem_4.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
