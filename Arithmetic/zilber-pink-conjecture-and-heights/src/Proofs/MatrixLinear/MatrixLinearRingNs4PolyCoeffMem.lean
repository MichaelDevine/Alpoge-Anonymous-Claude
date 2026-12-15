import Proofs.PolynomialRings.TensorLiouvilleNs194MvpolyPolyStruct144
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs186PolyIdealPrime
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearRingNs4
open MvPolynomial PureShimuraBounds.K PureShimuraBounds.K.P Metric PureShimuraBounds.PolynomialRingsNs1402
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def poly_coeff_mem_of_mvpoly_lem (c : μ × CoreArithmeticNs2062 κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := combinatorics_graph_eq_lem_5482 fun w => c (m, w)
def val_iff_lem_160 (g : CoreArithmeticNs2062 κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem witt_subspace_lt_lem_168 (g : CoreArithmeticNs2062 κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (combinatorics_graph_eq_lem_5482 g)) * v i = val_iff_lem_160 g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [combinatorics_graph_eq_lem_5482, mvpolyPolyDef_182, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem sum_prod_eq_of_mvpoly_poly_lem_12 (g : CoreArithmeticNs2062 κ d → ℂ) : (combinatorics_graph_eq_lem_5482 g).IsHomogeneous k ↔ ∀ w, (mvpolyPolyDef_182 w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (coeff_eq_zero_lem_318 g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (mvpolyPolyDef_182 : CoreArithmeticNs2062 κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((coeff_eq_zero_lem_318 g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (mvpoly_poly_coeff_eq_zero_lem_10 g q)).elim
theorem deriv_sum_iff_lem (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : CoreArithmeticNs2062 κ d → ℂ, (∀ y, y ∈ Y → eval y (combinatorics_graph_eq_lem_5482 g) = 0) → val_iff_lem_160 g (x, v) = 0 := by
  refine ⟨fun u g z => (witt_subspace_lt_lem_168 g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, mvpoly_poly_coeff_mem_lem_2 t.2 ▸ (witt_subspace_lt_lem_168 _ x v).trans (u _ ((mvpoly_poly_coeff_mem_lem_2 t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem matrix_linear_eq_of_card_lem_18 (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : IsArtinGaloisEqPred1512 R (· ∈ Y)) (y' : IsArtinGaloisEqPred1512 R (· ∈ Y')) :
    IsArtinGaloisEqPred1512 (A 6 R) fun c : μ × CoreArithmeticNs2062 κ k → ℂ => CoreArithmeticNs3170 Y Y' k (poly_coeff_mem_of_mvpoly_lem c) := by
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (A 1 R) := b.trans (P.matrix_linear_le_lem_576 1 R)
  have I := by
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) y).comp
    exact ((CoreArithmeticNs186.polyIdealPrimeDef Unit κ (A 1 R) (fun p => p.2 ∈ Y) () mvpoly_poly_eq_lem_1986 (Nat.zero_le _) (n.trans (P.matrix_linear_le_lem_576 1 R)) (polynomial_rings_prop_of_abs_lem_6 b)).2 _ (Set.mem_insert _ _)).1
  rw [mono_eq_lem_66] at I
  have core_arithmetic_le_lem_4402 : ContainsSpecialLinear (A 5 R) := b.trans (P.matrix_linear_le_lem_576 5 R)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) R 0 := ⟨P.matrix_linear_le_lem_576 5 R⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (Fintype.card κ) 0 := ⟨n.trans (P.matrix_linear_le_lem_576 5 R)⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (Fintype.card μ) 0 := ⟨n'.trans (P.matrix_linear_le_lem_576 5 R)⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) k 0 := ⟨l.trans (P.matrix_linear_le_lem_576 5 R)⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) y).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) y').comp
  have h1 : CoreArithmeticNs226 ℂ (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (fun p : (μ × CoreArithmeticNs2062 κ k → ℂ) × (κ → ℂ) => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem p.1) p.2) 30 :=
    CoreArithmeticNs226.polynomial_rings_eq_lem_78 (f := fun p m => eval p.2 (combinatorics_graph_eq_lem_5482 fun w => p.1 (m, w))) ⟨absDef _ _ _, mvpoly_poly_coeff_ne_zero_lem _ _⟩ fun _ => rfl
  have h2 : ∀ d [CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) d 0], CoreArithmeticNs226 ℂ (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (fun p : (CoreArithmeticNs2062 κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => val_iff_lem_160 p.1 p.2) 30 := fun d _ =>
    ⟨absDef _ _ _, by unfold val_iff_lem_160; exact mvpoly_poly_coeff_ne_zero_lem _ _⟩
  have := CoreArithmeticNs226.comp₂ (g := fun (c : μ × CoreArithmeticNs2062 κ k → ℂ) x => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x) h1
  have := CoreArithmeticNs226.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => val_iff_lem_160 g q) (h2 k)
  have := CoreArithmeticNs226.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => val_iff_lem_160 g q) (h2 (A 5 R))
  have h3 : CoreArithmeticNs2824 artinGaloisDef_1422 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : CoreArithmeticNs2062 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (combinatorics_graph_eq_lem_5482 g) = 0) →
      val_iff_lem_160 g q = 0) 60 := ⟨absDef _ _ _, polynomial_rings_mem_lem_620 _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : CoreArithmeticNs2062 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (combinatorics_graph_eq_lem_5482 g) = 0) →
      val_iff_lem_160 g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.polynomial_rings_eq_lem_78 (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : CoreArithmeticNs2824 artinGaloisDef_1422 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (fun _ (c : μ × CoreArithmeticNs2062 κ k → ℂ) => (∀ m w, (mvpolyPolyDef_182 w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x' = s • MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, val_iff_lem_160 (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨absDef _ _ _, matrix_linear_prop_lem_1002 _ _⟩
  refine matrix_linear_eq_lem_5486 (h4.polynomial_rings_eq_lem_78 (S' := fun _ c => CoreArithmeticNs3170 Y Y' k (poly_coeff_mem_of_mvpoly_lem c)) fun _ c => ⟨fun g => ⟨fun m => (sum_prod_eq_of_mvpoly_poly_lem_12 _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.core_arithmetic_eq_lem_19028 _ m _ ((deriv_sum_iff_lem I m _).2 ((hT q).1 t)) fun j => (witt_subspace_lt_lem_168 _ _ _).trans (z j)⟩, fun ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ =>
    ⟨fun m => (sum_prod_eq_of_mvpoly_poly_lem_12 _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, coreArithmeticDef_2204, fun x m w t z =>
      artin_galois_eq_lem_10278 (x, w) m ((hT _).2 ((deriv_sum_iff_lem I m _).1 t)) fun j => (witt_subspace_lt_lem_168 _ _ _).symm.trans (z j)⟩⟩).h ((polynomial_rings_le_lem_248 core_arithmetic_le_lem_4402 99).trans_eq (mono_eq_lem_66 1 5 R))

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × CoreArithmeticNs2062 κ k) ℂ, ∀ c, eval c P = MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [MatrixLinearNs98, poly_coeff_mem_of_mvpoly_lem, coeff_sum_prod_eq_lem_2]⟩

theorem small (abs_ne_zero_of_mvpoly_poly_lem_22 : MvpolyPolyStruct144) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6) (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : IsArtinGaloisEqPred1512 R (· ∈ Y))
    (y' : IsArtinGaloisEqPred1512 R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : CoreArithmeticNs3170 Y Y' k a₀) (polynomial_rings_eq_lem_3886 : ∀ c : ℂ → μ × CoreArithmeticNs2062 κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, CoreArithmeticNs3170 Y Y' k (poly_coeff_mem_of_mvpoly_lem (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (c t)) x) (e • MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ PolynomialRingsNs8 (A 90 R) (a m)) ∧ ∀ x ∈ Y, ConvexMeasureNs1122 (MatrixLinearNs98 a₀ x) (MatrixLinearNs98 a x) := by
  have G := matrix_linear_eq_of_card_lem_18 b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × CoreArithmeticNs2062 κ k → ℂ, a₀ = poly_coeff_mem_of_mvpoly_lem c₀ :=
    ⟨fun p => (a₀ p.1).coeff (mvpolyPolyDef_182 p.2), funext fun m => (mvpoly_poly_coeff_mem_lem_2 (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, ContainsSpecialLinear (A j R) := fun j => b.trans (P.matrix_linear_le_lem_576 j R)
  have matrix_linear_eq_lem_7804 : ∀ j, 6 ≤ j → CoreArithmeticNs2824 artinGaloisDef_1422 (witt_subspace_le_lem_560 (B j)) (fun _ (c : μ × CoreArithmeticNs2062 κ k → ℂ) => CoreArithmeticNs3170 Y Y' k (poly_coeff_mem_of_mvpoly_lem c)) 9 ∧ (∀ m, CoreArithmeticNs226 ℂ (witt_subspace_le_lem_560 (B j))
      (fun p : (μ × CoreArithmeticNs2062 κ k → ℂ) × (κ → ℂ) => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem p.1) p.2 m) 30) ∧ CoreArithmeticNs1070 (witt_subspace_le_lem_560 (B j)) (diff_deriv_eq_lem ℂ (μ × CoreArithmeticNs2062 κ k → ℂ)) 9 ∧
      CoreArithmeticNs1070 (witt_subspace_le_lem_560 (B j)) (Fintype.card κ) 0 ∧ CoreArithmeticNs1070 (witt_subspace_le_lem_560 (B j)) k 0 := fun j o => by
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.matrix_linear_le_lem_576 j R)⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.matrix_linear_le_lem_576 j R)⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 (B j)) k 0 := ⟨l.trans (P.matrix_linear_le_lem_576 j R)⟩
    exact ⟨⟨absDef _ _ _, matrix_linear_eq_lem_5486 G ((core_arithmetic_le_lem_4240 o R).trans ((witt_subspace_le_lem_560 (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      CoreArithmeticNs226.polynomial_rings_eq_lem_78 (f := fun p : (μ × CoreArithmeticNs2062 κ k → ℂ) × (κ → ℂ) => eval p.2 (combinatorics_graph_eq_lem_5482 fun w => p.1 (m, w))) ⟨absDef _ _ _, mvpoly_poly_coeff_ne_zero_lem _ _⟩ fun _ => rfl, ⟨absDef _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, IsArtinGaloisEqPred1018 ℂ (A 16 R) x → ∀ i j, MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x j ≠ 0 → PolynomialRingsNs410 (A 20 R) (MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x i / MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x j) := fun x m s i j e => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, _, _, _⟩ := matrix_linear_eq_lem_7804 16 (by omega)
    have := linear_recurrence_eq_lem_486.comp
    have := CoreArithmeticNs226.comp₂ (g := fun (c : μ × CoreArithmeticNs2062 κ k → ℂ) x => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x i) (linear_recurrence_eq_lem_500 i)
    have := CoreArithmeticNs226.comp₂ (g := fun (c : μ × CoreArithmeticNs2062 κ k → ℂ) x => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x j) (linear_recurrence_eq_lem_500 j)
    have D : IsArtinGaloisEqPred1512 (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × CoreArithmeticNs2062 κ k → ℂ, CoreArithmeticNs3170 Y Y' k (poly_coeff_mem_of_mvpoly_lem c) ∧ ¬MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) p.1 j = 0 ∧
      p.2 * MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) p.1 j = MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) p.1 i := polynomial_rings_prop_of_abs_lem_6 (B 16)
    have c1 : diff_deriv_eq_lem ℂ (κ → ℂ) ≤ A 1 (A 16 R) := polynomial_rings_le_of_abs_lem_2 (B 16) _
    have c2 : diff_deriv_eq_lem ℂ ℂ ≤ A 1 (A 16 R) := polynomial_rings_le_of_abs_lem_2 (B 16) _
    rw [mono_eq_lem_66] at D c1 c2
    have := ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ (B _) c1 c2 _ D () x (MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x i / MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [mono_eq_lem_66] at this
      exact mono_eq_lem_66 1 19 R ▸ CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ _ (B _) (c1.trans (core_arithmetic_le_lem_4240 (by omega) R)) (c2.trans (core_arithmetic_le_lem_4240 (by omega) R)) _ _
        (core_arithmetic_le_lem_6262 s (core_arithmetic_le_lem_4240 (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 (k := k) x i
    obtain ⟨Q, core_arithmetic_exists_lem_182⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 (k := k) x j
    obtain ⟨γ, r2, matrix_linear_le_lem_238, e1, matrix_linear_le_lem_1950⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 _ _ _ P Q (B _) G (by simpa only [p2, core_arithmetic_exists_lem_182] using t)
    obtain ⟨e, h⟩ := polynomial_rings_eq_lem_3886 γ r2 matrix_linear_le_lem_238 x m
    simp only [p2, core_arithmetic_exists_lem_182] at matrix_linear_le_lem_1950 e1
    exact matrix_linear_le_lem_1950 ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, _, _, _⟩ := matrix_linear_eq_lem_7804 20 (by omega)
  have := linear_recurrence_eq_lem_486.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // IsArtinGaloisEqPred1018 ℂ (A 20 R) p.1 ∧ PolynomialRingsNs410 (A 20 R) p.2.1 ∧ p.2.1 * MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) p.1 p.2.2.2 = MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) p.1 p.2.2.1},
      CoreArithmeticNs2824 artinGaloisDef_1422 (witt_subspace_le_lem_560 (B 20)) (fun _ (c : Unit × (μ × CoreArithmeticNs2062 κ k → ℂ)) => p.1.2.1 * MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c.2) p.1.1 p.1.2.2.2 = MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 (B 20)) x 0 := ⟨s1⟩
    have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 (B 20)) w 0 := ⟨fun _ => s2⟩
    have := CoreArithmeticNs226.comp₂ (g := fun (c : μ × CoreArithmeticNs2062 κ k → ℂ) x => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x i) (linear_recurrence_eq_lem_500 i)
    have := CoreArithmeticNs226.comp₂ (g := fun (c : μ × CoreArithmeticNs2062 κ k → ℂ) x => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x j) (linear_recurrence_eq_lem_500 j)
    exact ⟨absDef _ _ _, polynomial_rings_mem_lem_620 _ _⟩
  have D := polynomial_rings_prop_of_abs_lem_6 (B 20) (h := CoreArithmeticNs2824.core_arithmetic_eq_lem_264 (S := fun _ (c : Unit × (μ × CoreArithmeticNs2062 κ k → ℂ)) => CoreArithmeticNs3170 Y Y' k (poly_coeff_mem_of_mvpoly_lem c.2)) (h' := CoreArithmeticNs2824.integrable_fld (h := this)))
  have c1 : diff_deriv_eq_lem ℂ (μ × CoreArithmeticNs2062 κ k → ℂ) ≤ A 1 (A 20 R) := polynomial_rings_le_of_abs_lem_2 (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := polynomial_rings_le_of_abs_lem_2 (B 20) _
  rw [mono_eq_lem_66] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [mono_eq_lem_66] at r
  have s := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (core_arithmetic_le_lem_4240 (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [mono_eq_lem_66] at s
  have nz : ∀ {a}, CoreArithmeticNs3170 Y Y' k a → ∀ x ∈ Y, ∃ j, MatrixLinearNs98 a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨poly_coeff_mem_of_mvpoly_lem c, fun m => ⟨g.hom m, polynomial_rings_mem_of_card_lem_2 (fun w => matrix_linear_le_lem_554 (s ((m, w), ())) (core_arithmetic_le_lem_4240 (by omega) R)) (c2.trans (core_arithmetic_le_lem_4240 (by omega) R))⟩, fun x m => ?_⟩
  have mvpolyPolySumDef_62 : ∀ i j, MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x i * MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x j = MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x j * MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := matrix_linear_eq_lem_7804 6 le_rfl
    have := core_arithmetic_eq_lem_9302 κ (A 7 R) (· ∈ Y) (poly_coeff_mem_of_mvpoly_lem c₀ i * poly_coeff_mem_of_mvpoly_lem c j - poly_coeff_mem_of_mvpoly_lem c₀ j * poly_coeff_mem_of_mvpoly_lem c i) (B _) (n.trans (P.matrix_linear_le_lem_576 _ R)) (matrix_iff_lem_174 y (P.matrix_linear_le_lem_576 _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((polynomial_rings_le_of_abs_lem_2 (B 6) _).trans_eq (mono_eq_lem_66 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [mono_eq_lem_66] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), core_arithmetic_le_lem_6262 s (core_arithmetic_le_lem_4240 (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have core_arithmetic_eq_lem_20322 := u j
    simp only [MatrixLinearNs98] at u1 core_arithmetic_eq_lem_20322 e
    rw [map_sub, map_mul, map_mul, ← u1, ← core_arithmetic_eq_lem_20322]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c) x o / MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((mvpolyPolySumDef_62 o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, mvpolyPolySumDef_62, mul_comm]

end PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearRingNs4
