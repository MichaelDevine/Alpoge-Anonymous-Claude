import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties Filter Topology
open MvPolynomial (aeval pderiv)
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 CombinatoricsGraphNs978 MatrixLinearSizeNs derivDef_10 deriv_eq_lem_18)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open ArtinGaloisNs298.H (PolynomialRingsNs1400 mvpoly_poly_eq_lem_10)

def ArtinGaloisNs1868 {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, CoreArithmeticNs3798 Y f ∧ ∀ s, aeval (y s) f = h s
namespace ArtinGaloisNs1868
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : ArtinGaloisNs1868 y Y h) (l : Y ≤ Y') : ArtinGaloisNs1868 y Y' h := let ⟨f, p, e⟩ := a; ⟨f, CoreArithmeticNs3798.mono p l, e⟩
theorem congr (a : ArtinGaloisNs1868 y Y h) (l : ∀ s, h s = h' s) : ArtinGaloisNs1868 y Y h' := funext l ▸ a
theorem core_arithmetic_eq_lem_22754 (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : CoreArithmeticNs3798 Y f) : ArtinGaloisNs1868 y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, artin_galois_prop_of_mvpoly_poly_lem_46 p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem polynomialRingsDef_42 (hw : ∃ j, ∀ s, y s j = h s) : ArtinGaloisNs1868 y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, MatrixLinearNs1270.mono (MatrixLinearNs1270.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : ArtinGaloisNs1868 y Y fun _ => n :=
  ⟨_, MatrixLinearNs1270.mono (MatrixLinearNs1270.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem convex_measure_eq_lem_2568 {n : ℤ} (l : n.natAbs ≤ Y) : ArtinGaloisNs1868 y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem IsCoreArithmeticEqPred2 : ArtinGaloisNs1868 y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : ArtinGaloisNs1868 y Y h) (b : ArtinGaloisNs1868 y Y' h') : ArtinGaloisNs1868 y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, MatrixLinearNs1270.mono (MatrixLinearNs1270.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem core_arithmetic_prop_lem_12 (a : ArtinGaloisNs1868 y Y h) (b : ArtinGaloisNs1868 y Y h') : ArtinGaloisNs1868 y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, MatrixLinearNs1270.mono (MatrixLinearNs1270.core_arithmetic_prop_lem_12 p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem core_arithmetic_prop_lem_8 (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, ArtinGaloisNs1868 y Y (F i)) : ArtinGaloisNs1868 y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, MatrixLinearNs1270.mono (MatrixLinearNs1270.core_arithmetic_prop_lem_8 t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem cont_measurable_norm_eq_lem (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : PolynomialRingsNs1400 Y f) :
    ArtinGaloisNs1868 y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (core_arithmetic_eq_lem_22754 hw (f := P) (MatrixLinearNs1270.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem has_deriv_eq_of_mvpoly_poly_lem_8 {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (val_iff_lem_160 (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, mvpoly_poly_eq_zero_lem_136]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, matrix_eq_lem_1552]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, witt_subspace_ne_zero_lem_262, deriv_eq_lem_666, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem sum_eq_lem_20 {k : AlgClosureLoc10} {z v : ι → k} (a : ArtinGaloisNs1868 y Y h) (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_32 Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := matrix_linear_eq_of_mvpoly_poly_lem_400 (z := z) (v := v) (algebraMap k ℂ) f
  have sumDef_200 : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [sumDef_200, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := has_deriv_eq_of_mvpoly_poly_lem_8 (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [core_arithmetic_eq_lem_15176 f p m.1, map_zero]))
end ArtinGaloisNs1868

theorem has_deriv_le_lem (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem polynomial_rings_le_lem_86 {a Y : ℕ} (h : ContainsSpecialLinear Y) (l : a ≤ 99 * Y) : a ≤ absDef_436 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((CoreArithmeticNs1418.sqrt_norm_sum_le_lem h).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (a := 1) (by norm_num) Y))

namespace CoreArithmeticNs2664
variable {g r M N : ℕ} {k : AlgClosureLoc10} {X α ι : Type} [Fintype X] [Fintype α] {D : CoreArithmeticNs2664 g r M k X α} {δ : D.matrixLinearDef_1086 → k} {Δ : ArtinGaloisNs1088 (g + r)}
namespace ConvexMeasureSitesNs2
theorem card_le_lem_590 (ok : D.ConvexMeasureSitesNs2 N) : Fintype.card D.matrixLinearDef_1086 ≤ N ∧ Fintype.card (MatrixLinearNs1568 g M) ≤ N ∧ Fintype.card (complexAnalyticDef_96 r) ≤ N :=
  have a : Fintype.card D.matrixLinearDef_1086 ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.matrixLinearDef_1086)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.matrixLinearDef_1086)) fun _ _ h => by simpa using h).trans a⟩
theorem tensor_liouville_iff_lem_34 (ok : D.ConvexMeasureSitesNs2 N) (c : MatrixLinearNs774 M D.T) (o : complexAnalyticDef_96 r) : MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) ≠ 0 :=
  left_ne_zero_of_mul (complex_analytic_eq_lem_226 ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem polynomial_rings_eq_lem_5546 (ok : D.ConvexMeasureSitesNs2 N) (c : MatrixLinearNs774 M D.T) (o : complexAnalyticDef_96 r) (b : MatrixLinearNs1568 g M) :
    (D.x (c, .inl (o, b)) : ℂ) = MatrixLinearSizeNs M (tau_2 D.T) b (coeff_exists_lem_24 D.T o) / MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) := by
  rw [ok.x, mvpolyPolySuppDef_90, Sum.elim_inl, complex_analytic_eq_lem_226 ok.mem.1, complex_analytic_eq_lem_226 ok.mem.1, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)]
theorem artin_galois_ne_lem (ok : D.ConvexMeasureSitesNs2 N) (c : MatrixLinearNs774 M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem matrix_sum_eq_lem_172 (ok : D.ConvexMeasureSitesNs2 N) (t : D.MatrixLinearNs1736 δ Δ) (o : complexAnalyticDef_96 r) (b : MatrixLinearNs1568 g M) :
    (D.towerBound δ (o, b) : ℂ) = derivDef_10 M (tau_2 D.T) (D.c₀.1 none) 0 (coeff_exists_lem_24 Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem polynomial_rings_eq_lem_3804 (ok : D.ConvexMeasureSitesNs2 N) (p q : MatrixLinearNs1568 g M → k) : (fun i => ((core_arithmetic_eq_lem_13294 D.ζ D.u p q i : k) : ℂ)) =
    core_arithmetic_eq_lem_13294 (MatrixLinearNs1842.hasDerivDef_8 M) (artin_galois_eq_lem_56 M (D.c₀.1 none) (tau_2 D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact artin_galois_eq_lem_7654 (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem mvpoly_poly_ideal_eq_zero_lem_10 (ok : D.ConvexMeasureSitesNs2 N) (t : D.MatrixLinearNs1736 δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.PolynomialRingsStruct14 i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.towerBound δ p)
    (o : complexAnalyticDef_96 r) (c b : MatrixLinearNs1568 g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = MatrixLinearSizeNs M (tau_2 D.T) e (z s) / MatrixLinearSizeNs M (tau_2 D.T) c (z s)) :
    ∃ h, ArtinGaloisNs1868 y (3 * N + 1) h ∧ ∀ s, MatrixLinearSizeNs M (tau_2 D.T) c (z s) ≠ 0 → h s = 2 ^ N * derivDef_10 M (tau_2 D.T) c (z s) (coeff_exists_lem_24 Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = core_arithmetic_eq_lem_13294 (MatrixLinearNs1842.hasDerivDef_8 M) (artin_galois_eq_lem_56 M (D.c₀.1 none) (tau_2 D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.polynomial_rings_eq_lem_3804 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = core_arithmetic_eq_lem_13294 (MatrixLinearNs1842.hasDerivDef_8 M) (artin_galois_eq_lem_56 M (D.c₀.1 none) (tau_2 D.T)) 0
      (fun e => MatrixLinearSizeNs M (tau_2 D.T) e (z s) / MatrixLinearSizeNs M (tau_2 D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (ArtinGaloisNs1868.core_arithmetic_prop_lem_8 Finset.univ fun e => (ArtinGaloisNs1868.cont_measurable_norm_eq_lem a' ((ok.sq c).2 b e)).mul (ArtinGaloisNs1868.polynomialRingsDef_42 (h2 (o, e)))).mono
    (by have := ok.card_le_lem_590.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.idealSubmoduleDef c _ (coeff_exists_lem_24 Δ o) hs).1 b, ok.matrix_sum_eq_lem_172 t, Finset.mul_sum, mul_assoc]
end ConvexMeasureSitesNs2
end CoreArithmeticNs2664

theorem polynomial_rings_exists_lem_526 : IsCardLePred50 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.matrixLinearDef_1086 → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine matrix_linear_iff_lem_1184.2 fun f sf linear_recurrence_eq_lem_96 => ?_
  let y : ℂ → γ' ⊕ D.matrixLinearDef_1086 ⊕ D.Φ → ℂ := fun s => Sum.elim (mvpoly_poly_eq_lem_10 κ') (Sum.elim (mvpoly_poly_eq_lem_10 D.x) fun j => D.artin_galois_prop_of_ideal_lem_22 δ j + s * φ j)
  have IsAbelianHeightsLePred24 : ∀ a ∈ Set.range κ ∪ Set.range (D.towerBound δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, ArtinGaloisNs1868 y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.mvpoly_poly_ideal_eq_zero_lem_10 t (fun i => IsAbelianHeightsLePred24 _ (.inl (hκ ⟨i, rfl⟩))) (fun p => IsAbelianHeightsLePred24 _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => coeff_exists_lem_24 D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.polynomial_rings_eq_lem_5546 c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.tensor_liouville_iff_lem_34 c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((ArtinGaloisNs1868.IsCoreArithmeticEqPred2 (Y := N)).mul ((ArtinGaloisNs1868.polynomialRingsDef_42 (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (ArtinGaloisNs1868.polynomialRingsDef_42 ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.artin_galois_ne_lem c χ), mul_left_comm _ s]
  have P : ∀ j, ArtinGaloisNs1868 y (Y + Y) fun _ => aeval (mvpoly_poly_eq_lem_10 (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    ArtinGaloisNs1868.core_arithmetic_eq_lem_22754 (w := fun _ => mvpoly_poly_eq_lem_10 (Sum.elim κ D.x)) (Sum.rec (fun i => IsAbelianHeightsLePred24 _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (MatrixLinearNs1270.mono ((CurveReduction.ArtinGaloisNs678.core_arithmetic_ne_zero_lem_70 _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.matrixLinearDef_1086 → k, ∑ j, (v j : ℂ) * aeval (mvpoly_poly_eq_lem_10 (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (val_iff_lem_160 (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(matrix_linear_eq_of_mvpoly_poly_lem_400 _ f).2, val_iff_lem_160, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [matrix_linear_iff_lem_1184.1 hδ f sf linear_recurrence_eq_lem_96, map_zero] at e0
  have K := ((ArtinGaloisNs1868.core_arithmetic_prop_lem_8 Finset.univ fun j => (G j).mul (P j)).mono (polynomial_rings_le_lem_86 (ok.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hN)
    ((Nat.add_le_add_right ok.card_le_lem_590.1 _).trans (by have : 65536 ≤ N := ok.matrix_linear_mem_of_mvpoly_poly_lem_134; omega)))).sum_eq_lem_20 (matrix_linear_iff_lem_1184.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, has_deriv_le_lem _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (val_iff_lem_160 (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((has_deriv_le_lem _ _).1.trans (mul_zero _)) (has_deriv_le_lem _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem polynomial_rings_mem_lem_296 : IsSumExistsPred26 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : tau_2 D.T ∈ absDef_314 g := ok.mem.2
  have abs_lt_lem_418 : 65536 ≤ N := ok.matrix_linear_mem_of_mvpoly_poly_lem_134
  have h_mem_hyp_3274 := ok.card_le_lem_590.2.2
  have z0 : ∀ o, coeff_exists_lem_24 D.T o + (0 : ℂ) • coeff_exists_lem_24 Δ o = coeff_exists_lem_24 D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : MatrixLinearNs774 M D.T) o, MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o + (0 : ℂ) • coeff_exists_lem_24 Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.tensor_liouville_iff_lem_34 c o
  let y : ℂ → γ ⊕ D.matrixLinearDef_1086 ⊕ D.Φ → ℂ := fun s => Sum.elim (mvpoly_poly_eq_lem_10 κ) (Sum.elim (fun j => j.2.elim (fun p =>
    MatrixLinearSizeNs M (tau_2 D.T) p.2 (coeff_exists_lem_24 D.T p.1 + s • coeff_exists_lem_24 Δ p.1) / MatrixLinearSizeNs M (tau_2 D.T) (j.1.1 p.1) (coeff_exists_lem_24 D.T p.1 + s • coeff_exists_lem_24 Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.artin_galois_prop_of_ideal_lem_22 δ j + s * φ j)
  have IsAbelianHeightsLePred24 : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, ArtinGaloisNs1868 y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (polynomial_rings_le_lem_86 ok.matrix_linear_mem_of_mvpoly_poly_lem_134 l)).sum_eq_lem_20 (matrix_linear_iff_lem_1184.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.polynomial_rings_eq_lem_5546 c o b).symm, (has_deriv_eq_lem_86 τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact has_deriv_le_lem _ _
      · exact has_deriv_le_lem _ _)
  have V : ∀ j, ArtinGaloisNs1868 y 1 fun s => D.artin_galois_prop_of_ideal_lem_22 δ j + s * φ j := fun j => ArtinGaloisNs1868.polynomialRingsDef_42 ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MatrixLinearNs774 M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * deriv_eq_lem_18 M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.mvpoly_poly_ideal_eq_zero_lem_10 t (fun i => IsAbelianHeightsLePred24 _ (hκ ⟨i, rfl⟩)) (fun p => IsAbelianHeightsLePred24 _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => coeff_exists_lem_24 D.T o + s • coeff_exists_lem_24 Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have linear_recurrence_eq_lem_486 := K ((((ArtinGaloisNs1868.IsCoreArithmeticEqPred2 (Y := N)).mul ((V (c, χ)).core_arithmetic_prop_lem_12 (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).core_arithmetic_prop_lem_12
      ((ArtinGaloisNs1868.core_arithmetic_prop_lem_8 Finset.univ fun o => (ArtinGaloisNs1868.convex_measure_eq_lem_2568 ((ok.e χ).2 o)).mul
        ((ArtinGaloisNs1868.polynomialRingsDef_42 (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.artin_galois_prop_of_ideal_lem_22 δ (c, χ) + s * φ (c, χ) - (D.artin_galois_prop_of_ideal_lem_22 δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (CoreArithmeticNs2332 M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) s - CoreArithmeticNs2332 M (tau_2 D.T) (D.c₀.1 o) (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) s)))
      ((eventually_all.2 fun o => (abelian_heights_eventually_lem_10 τ _ (coeff_exists_lem_24 Δ o) (ok.tensor_liouville_iff_lem_34 D.c₀ o)).and (abelian_heights_eventually_lem_10 τ _ (coeff_exists_lem_24 Δ o) (ok.tensor_liouville_iff_lem_34 c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← tensor_liouville_eq_lem_34 τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, matrixDef_200, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((has_deriv_le_lem _ _).2.fun_sub (has_deriv_le_lem _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((has_deriv_deriv_eq_lem_16 τ _ _ (n0 c o)).fun_sub (has_deriv_deriv_eq_lem_16 τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have linear_recurrence_eq_lem_500 := (mul_eq_zero.1 linear_recurrence_eq_lem_486).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at linear_recurrence_eq_lem_500
    rw [hψ, hψ]
    linear_combination linear_recurrence_eq_lem_500
  obtain ⟨n, m, b, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := ok.cons
  have polynomial_rings_eq_of_matrix_lem_166 : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans h_mem_hyp_3274)
  have lin : ∀ χ (u : complexAnalyticDef_96 r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, convexMeasureDef_106, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have linear_recurrence_eq_lem_486 := K ((((ArtinGaloisNs1868.convex_measure_eq_lem_2568 polynomial_rings_not_lem_24).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).core_arithmetic_prop_lem_12
      ((ArtinGaloisNs1868.core_arithmetic_prop_lem_8 m fun μ => (ArtinGaloisNs1868.convex_measure_eq_lem_2568 ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((has_deriv_le_lem _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (has_deriv_le_lem _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 linear_recurrence_eq_lem_486]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := tensor_liouville_eq_lem_182 (fun o : complexAnalyticDef_96 r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * primeDef S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.absDef_14 δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (deriv_eq_lem_18 M (tau_2 D.T) (c'.1 o) (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) - deriv_eq_lem_18 M (tau_2 D.T) (D.c₀.1 none) 0 (coeff_exists_lem_24 Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.idealSubmoduleDef _ _ (coeff_exists_lem_24 Δ o) (ok.tensor_liouville_iff_lem_34 c' o)).2, ← funext (ok.matrix_sum_eq_lem_172 t o), ← funext (ok.polynomial_rings_eq_lem_5546 c' o),
      ← ok.polynomial_rings_eq_lem_3804, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end ArtinGaloisNs298.MatrixLinearNs206
