import Proofs.AbelianHeights.WittSubspaceNs1178MvpolyPolyMatrix
import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticEq
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrank
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K WittSubspaceNs1178 MatrixLinearNs122 MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → MatrixLinearNs1568 (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → MatrixLinearNs1568 (Fin g) N}

theorem witt_subspace_eq_lem_2262 (N₀ : N ≠ 0) (hN : Even N) : IsMatrixNeZeroPred2 g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : MatrixLinearNs1568 (Fin g) 2) : IsConvexMeasureExistsPred2 (s ∘ b.1, s ∘ b.2) = IsConvexMeasureExistsPred2 b := by ext <;> simp [IsConvexMeasureExistsPred2, s, mul_div_mul_right _ _ m₁]
  refine polynomial_rings_eq_lem_1196 g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, matrixDef_10, Matrix.of_apply, e])

variable (N Ω f) in
def MatrixLinearNs220 : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q = 0) → Q = 0

theorem witt_subspace_exists_lem_184 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, MatrixLinearNs220 N Ω f :=
  mvpoly_poly_eq_zero_lem_158 (p := core_arithmetic_nonempty_lem N Ω) (matrixDef_10 N Ω) (abelian_heights_eq_lem_124 h hN id) (fun n Q => witt_subspace_ne_zero_lem_184 g N n Ω Q h)
    fun a => ne_iff.1 (witt_subspace_eq_lem_2262 N₀ hN Ω h a)

variable (N Ω t k) in
def WittSubspaceNs412 : Prop := ∀ (Q : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (core_arithmetic_nonempty_lem N Ω (t l)) Q = 0) → ∀ a, eval (core_arithmetic_nonempty_lem N Ω a) Q = 0

theorem WittSubspaceNs412.MvpolyPolyMvpolyStruct20 (dense : WittSubspaceNs412 N k Ω t) (hk : wittSubspaceDef_174 g N ≤ k) (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : MatrixLinearNs220 N Ω f) (hx : ∀ l, PolynomialRingsRepresentsNs i (x l) (core_arithmetic_nonempty_lem N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : MatrixLinearNs1568 (Fin g) N → (Fin (wittSubspaceDef_174 g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ computableDef_38 g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (core_arithmetic_nonempty_lem N Ω a) (map i (mvpolyPolyDef_636 f b (ρ b))) = 0) ∧
          ∃ a, eval (core_arithmetic_nonempty_lem N Ω a) (pderiv b (map i (mvpolyPolyDef_636 f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : MatrixLinearNs1568 (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ core_arithmetic_eq_lem_15176 using fun b => sum_exists_lem_64 h hN N₀ (E b)
  rw [computableDef_38]
  generalize wittSubspaceDef_174 g N = d at *
  choose R hR hw hs using fun b =>
    mvpoly_poly_deriv_exists_lem_16 (abelian_heights_eq_lem_124 h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (core_arithmetic_eq_lem_15176 b)
  choose ρ h_step_hyp_18308 matrix_linear_eq_zero_lem_828 h_eq_hyp_936 h_le_hyp_5524 using fun b => witt_subspace_prop_of_mvpoly_poly_lem_250 i (q := fun a => core_arithmetic_nonempty_lem N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (sum_eq_lem_1462 (f := f) b u)
      simp only [mvpolyPolyDef_636, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((log_height_sum_le_lem_30 ρ h_eq_hyp_936).trans (Finset.sum_le_sum fun b _ => h_le_hyp_5524 b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (mvpolyPolyDef_636 f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [mvpolyPolyDef_636, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, deriv_eq_of_mvpoly_poly_lem_126 hb]
    exact ⟨h_step_hyp_18308 b, matrix_linear_eq_zero_lem_828 b⟩

theorem WittSubspaceNs412.artin_galois_exists_lem_8 (dense : WittSubspaceNs412 N k Ω t) (h : MatrixLinearNs1282 Ω) (hN : Even N) (free : MatrixLinearNs220 N Ω f)
    (hx : ∀ l, PolynomialRingsRepresentsNs i (x l) (core_arithmetic_nonempty_lem N Ω (t l))) {D : MvPolynomial (MatrixLinearNs1568 (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (core_arithmetic_nonempty_lem N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    WittSubspaceNs1178.ConvexMeasureNs58 r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine WittSubspaceNs94.witt_subspace_eq_zero_of_mvpoly_poly_lem_12 (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := witt_subspace_exists_of_mvpoly_poly_lem_12 h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).artin_galois_eq_zero_of_mvpoly_poly_lem_94 (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def wittSubspaceDef_612 (g N r : ℕ) : ℕ := core_arithmetic_eq_lem_288 (computableDef_38 g N) g N + r * N ^ (2 * g) + r + computableDef_38 g N + 1

def wittSubspaceDef_880 (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (wittSubspaceDef_612 g N r) + (N ^ (2 * g) + 1) * wittSubspaceDef_174 g N

def IsLogHeightNeZeroPred (g N : ℕ) : ℕ := (core_arithmetic_eq_lem_288 (computableDef_38 g N) g N + 1) * computableDef_38 g N + 1

theorem WittSubspaceNs412.log_height_finrank_le_lem_72 {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : WittSubspaceNs412 N (wittSubspaceDef_880 e g N r) Ω t)
    (matrix_linear_dvd_of_ideal_prime_lem : IsMvpolyPolyMatrixNeZeroPred4 F e s) (hτ : ∀ m < bound e (wittSubspaceDef_612 g N r), s m ≤ τ) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c) (h : MatrixLinearNs1282 Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, PolynomialRingsRepresentsNs i (x l) (core_arithmetic_nonempty_lem N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : MatrixLinearNs1568 (Fin g) N → F} (hy : PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ IsLogHeightNeZeroPred g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := witt_subspace_exists_lem_184 h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.MvpolyPolyMvpolyStruct20 (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : wittSubspaceDef_174 g N ≤ computableDef_38 g N := Nat.le_add_left _ _
  rw [wittSubspaceDef_880] at dense
  generalize wittSubspaceDef_174 g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have IsConvexMeasureExistsPred82 : Fintype.card (MatrixLinearNs1568 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ core_arithmetic_eq_lem_288 (computableDef_38 g N) g N := by
    rw [Fintype.card_prod, log_height_exp_card_exists_lem, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := sum_eq_lem_1462 (f := f) b (ρ b)
  have main := log_height_card_le_of_inj_lem_2 (n := wittSubspaceDef_612 g N r) (r := r) (R := mvpolyPolyDef_1390 d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) matrix_linear_dvd_of_ideal_prime_lem inj (by rw [log_height_exp_card_exists_lem, wittSubspaceDef_612]; omega) (by rw [wittSubspaceDef_612]; omega)
    (fun b _ => weighted_homog_sum_eq_lem (by rw [wittSubspaceDef_612]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).artin_galois_eq_zero_of_mvpoly_poly_lem_94 (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [witt_subspace_eq_lem_2758]
      refine ⟨witt_subspace_eq_of_deriv_lem z, low l, fun v core_arithmetic_eq_lem_15176 => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := det_eq_of_matrix_deriv_lem i hκ z core_arithmetic_eq_lem_15176 (matrixDef_10 N Ω (t l)) fun b hb j => by
        rw [← q, ← witt_subspace_eq_lem_32]
        exact witt_subspace_ne_zero_lem_184 g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := wittSubspaceDef_534 F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => witt_subspace_eq_lem_2262 N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.artin_galois_exists_lem_8 h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (mvpolyPolyDef_636 f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((abelian_heights_eq_lem_124 h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← log_height_exp_card_exists_lem]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 IsConvexMeasureExistsPred82) 1) hz (logHeight_nonneg _) (by positivity)
  rw [IsLogHeightNeZeroPred]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end CoreArithmeticNs2522
