import Proofs.CoreArithmetic.CoreArithmeticNs4000MatrixLt48
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def injDef_100 (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def artin_galois_le_of_submodule_sum_lem (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (injDef_100 K '' (U : Set (Matrix a b ℚ)))
def matrixMatrixDef_198 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem matrix_eq_lem_844 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : polynomialRingsDef_562 (matrixMatrixDef_198 Y) = Y := rfl
theorem matrix_eq_lem_2584 {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : polynomialRingsDef_562 (X - Y) = polynomialRingsDef_562 X - polynomialRingsDef_562 Y := rfl
theorem matrix_eq_lem_814 {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : polynomialRingsDef_562 (c • X) = c • polynomialRingsDef_562 X := rfl
theorem matrix_linear_eq_of_matrix_lem_1010 {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    injDef_100 K (X * Y) = injDef_100 K X * injDef_100 K Y := Matrix.map_mul (f := Rat.castHom K)
theorem inj_tot_deg_eq_lem {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : injDef_100 K X = injDef_100 K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem matrix_eq_lem_2228 {a b : Type} (X : Matrix a b ℤ) : injDef_100 ℂ (X.map Int.cast) = witt_subspace_eq_lem_2366 X := by ext; simp [witt_subspace_eq_lem_2366, injDef_100]
theorem matrix_linear_eq_of_matrix_lem_1440 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : AbelianHeightsNs314 fun _ => injDef_100 ℂ X := by
  obtain ⟨N, hN, m, h⟩ := prod_exists_lem_20 fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem AbelianHeightsNs314.linear_recurrence_le_lem {a b : Type} {X : ℕ → Matrix a b ℂ} (h : AbelianHeightsNs314 X) (K : ℕ) : ∃ Y, X K = injDef_100 ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [injDef_100, witt_subspace_eq_lem_2366]
def polynomial_rings_exists_lem (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * polynomialRingsDef_562 x = polynomialRingsDef_562 x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def sum_iff_lem {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem coeff_mem_of_mvpoly_poly_lem_30 {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : sum_iff_lem π q ∈ polynomial_rings_exists_lem π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem mvpoly_poly_eq_zero_of_submodule_lem {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ artin_galois_le_of_submodule_sum_lem K (polynomial_rings_exists_lem π) ↔ injDef_100 K π * polynomialRingsDef_562 X = polynomialRingsDef_562 X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (matrix_linear_eq_of_matrix_lem_1010 π (polynomialRingsDef_562 y)).symm.trans (congrArg (injDef_100 K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • injDef_100 K (sum_iff_lem π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, injDef_100, sum_iff_lem, polynomialRingsDef_562, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coeff_mem_of_mvpoly_poly_lem_30 h q, rfl⟩)
def abs_ne_zero_lem_124 (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem finrank_eq_of_matrix_lem_8 {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (polynomial_rings_exists_lem π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (polynomial_rings_exists_lem π) ((abs_ne_zero_lem_124 ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * polynomialRingsDef_562 x) = π * polynomialRingsDef_562 x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg matrixMatrixDef_198 hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem matrix_eq_zero_of_submodule_lem (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * IsMvpolyPolyCardExistsPred10 ρ O = IsMvpolyPolyCardExistsPred10 ρ O * π ∧ B = polynomial_rings_exists_lem π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have norm_le_lem_972 : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint norm_le_lem_972).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => norm_le_lem_972 _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have linear_recurrence_eq_lem_228 : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * polynomialRingsDef_562 x = polynomialRingsDef_562 (f x) :=
    ⟨LinearMap.toMatrix' ((abs_ne_zero_lem_124 ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((abs_ne_zero_lem_124 ι ρ).symm.conj f) ((abs_ne_zero_lem_124 ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (polynomialRingsDef_562 x)ᵀ * (X * polynomialRingsDef_562 y) = (polynomialRingsDef_562 x)ᵀ * (Y * polynomialRingsDef_562 y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, polynomialRingsDef_562, sum_iff_lem, one_apply] using congrFun (congrFun (h (sum_iff_lem 1 p) (sum_iff_lem 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (linear_recurrence_eq_lem_228 y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, matrix_eq_lem_242, matrix_eq_lem_242, matrix_eq_lem_986, matrix_eq_lem_986]
    have a : β _ _ = 0 := (linear_recurrence_eq_lem_228 y).2 _ (linear_recurrence_eq_lem_228 x).1
    have b : β _ _ = 0 := norm_le_lem_972 _ _ ((linear_recurrence_eq_lem_228 x).2 _ (linear_recurrence_eq_lem_228 y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg matrixMatrixDef_198 (h.symm.trans (hπ x))]; exact (linear_recurrence_eq_lem_228 x).1
theorem matrix_linear_prop_of_matrix_lem_36 {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, CoreArithmeticNs3798 fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : CoreArithmeticNs3798 X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem matrix_linear_eq_of_matrix_lem_1064 {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def PolynomialRingsNs606 (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : LinearRecurrenceNs110 ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem det_eq_lem_278 {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ} (D : SchemesCurvesNs262 Ω χ J Θ) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld)
    (F : PolynomialRingsNs2170 Ω Θ) (F' : PolynomialRingsNs2170 Ω witt_fld) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → LinearRecurrenceNs110 ι ρ ℤ}
    (M : CoreArithmeticNs3660 Ω σ Θ witt_fld (v.map ofReal) (v'.map ofReal) s s' U) (matrixLinearDef_1370 : s.IsSymm) (matrix_linear_eq_zero_lem_384 : s'.IsSymm) (pos : (-(artin_galois_iff_lem_86 Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (matrix_eq_zero_lem_168 : ∀ b ∈ B, J * injDef_100 ℝ b ∈ artin_galois_le_of_submodule_sum_lem ℝ B)
    (core_arithmetic_eq_lem_15176 : v ∈ artin_galois_le_of_submodule_sum_lem ℝ B) (hs : s ∈ artin_galois_le_of_submodule_sum_lem ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → LinearRecurrenceNs110 ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * injDef_100 ℝ X = injDef_100 ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + injDef_100 ℝ b₀ ∈ artin_galois_le_of_submodule_sum_lem ℝ B' ∧ s' + (injDef_100 ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * injDef_100 ℂ b₀ -
        (injDef_100 ℂ b₀)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * v'.map ofReal)) ∈ artin_galois_le_of_submodule_sum_lem ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (AbelianHeightsNs314 fun K => injDef_100 ℂ (b K)) ∧
      (AbelianHeightsNs314 fun K => injDef_100 ℂ (c K)) ∧
      (CoreArithmeticNs3798 fun K => ArtinGaloisNs2546 Ω 1 (injDef_100 ℂ b₀) (injDef_100 ℂ c₀) * polynomial_rings_eq_of_matrix_lem_166 (U K) - ArtinGaloisNs2546 Ω 1 (injDef_100 ℂ (b K)) (injDef_100 ℂ (c K)) * polynomial_rings_eq_of_matrix_lem_166 (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (AbelianHeightsNs314 fun K => injDef_100 ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁ * a - a' K * polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁) →
          CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (d K) * PolynomialRingsNs606 Ω t a (injDef_100 ℂ x) S - PolynomialRingsNs606 Ω t (a' K) (injDef_100 ℂ (x' K)) ((k K : ℂ) • S) * polynomial_rings_eq_of_matrix_lem_166 (d K) := by
  have val_exists_lem_44 : injDef_100 ℂ O = polynomial_rings_eq_of_matrix_lem_166 Ω := hO ▸ matrix_eq_lem_2228 Ω
  have h_eq_hyp_3834 : injDef_100 ℝ O = artin_galois_iff_lem_86 Ω := by rw [hO]; ext; simp [injDef_100, matrix_eq_lem_1920]
  have schemesCurvesDef_228 : (polynomial_rings_eq_of_matrix_lem_166 Ω)ᵀ = -polynomial_rings_eq_of_matrix_lem_166 Ω := by rw [← matrix_eq_lem_1354, D.form.mvpolyPolySumDef_28, map_neg]
  have coreArithmeticDef_1030 : IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = -1 := by rw [norm_le_lem_362, ← map_mul, D.form.sq, map_neg, map_one, matrix_sum_eq_lem_58]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * X = IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, coreArithmeticDef_1030] using congrArg (IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * ·) h
  have tensor_liouville_eq_lem_788 : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, injDef_100 ℝ π * polynomialRingsDef_562 X = polynomialRingsDef_562 X ↔
      injDef_100 ℂ π * polynomialRingsDef_562 (X.map ofReal) = polynomialRingsDef_562 (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, injDef_100, polynomialRingsDef_562, ← ofReal_inj]
  have matrixMatrixDef_250 : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ polynomial_rings_exists_lem π ↔
      injDef_100 ℂ π * polynomialRingsDef_562 (injDef_100 ℂ x) = polynomialRingsDef_562 (injDef_100 ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (matrix_linear_eq_of_matrix_lem_1010 π (polynomialRingsDef_562 x)).symm.trans (congrArg (injDef_100 ℂ) h), fun h => inj_tot_deg_eq_lem ((matrix_linear_eq_of_matrix_lem_1010 π (polynomialRingsDef_562 x)).trans h)⟩
  have artin_galois_exists_lem_488 : ∀ x y : Matrix ι ρ ℚ, injDef_100 ℂ (yᵀ * O * x - xᵀ * O * y) =
      (injDef_100 ℂ y)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * injDef_100 ℂ x - (injDef_100 ℂ x)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * injDef_100 ℂ y := fun x y => by rw [← val_exists_lem_44]; ext; simp [injDef_100, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := matrix_eq_zero_of_submodule_lem B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.mvpolyPolySumDef_28]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ artin_galois_le_of_submodule_sum_lem ℝ B, ((injDef_100 ℝ x)ᵀ * (artin_galois_iff_lem_86 Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← h_eq_hyp_3834, trace, mul_apply, injDef_100] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (injDef_100 ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (matrix_eq_zero_lem_168 x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (injDef_100 ℝ x).col j) fun e => h0 (by simpa [injDef_100] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, witt_subspace_eq_lem_336, -, rfl⟩ := matrix_eq_zero_of_submodule_lem L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have mvpoly_poly_eq_lem_1986 : ∀ {a : Type} [Fintype a] [DecidableEq a], AbelianHeightsNs314 fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using matrix_eq_lem_2286 fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, IsConvexMeasureExistsPred82⟩ := mvpoly_poly_eq_lem_1986.core_arithmetic_prop_lem_12 (matrix_linear_eq_of_matrix_lem_1440 p)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := IsConvexMeasureExistsPred82 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => sum_iff_lem Zᵀ q + (sum_iff_lem Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * witt_subspace_eq_lem_2366 (μ q)).trace = n * ((1 - injDef_100 ℂ p) * polynomialRingsDef_562 (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - injDef_100 ℂ p) = witt_subspace_eq_lem_2366 Z from IsConvexMeasureExistsPred82]
      simp only [μ, sum_iff_lem, witt_subspace_eq_lem_2366, polynomialRingsDef_562, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * witt_subspace_eq_lem_2366 (μ q)).trace = 0) ↔ injDef_100 ℂ p * polynomialRingsDef_562 X = polynomialRingsDef_562 X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show polynomialRingsDef_562 (X + X) = polynomialRingsDef_562 X + polynomialRingsDef_562 X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have artin_galois_le_lem_2234 : ∀ x y : Matrix ι ρ ℂ, (yᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * x - xᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * y).IsSymm := fun x y => by
    simp [IsSymm, schemesCurvesDef_228, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have derivDef_48 : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (polynomial_rings_eq_of_matrix_lem_166 Ω * (y * ν))).trace =
      ((polynomialRingsDef_562 x)ᵀ * (IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * (matrixMatrixDef_282 ι ν * polynomialRingsDef_562 y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← matrix_eq_lem_2220, matrix_eq_lem_242, matrix_eq_lem_986]; rfl
  have BinaryPolynomial : (injDef_100 ℂ π)ᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * injDef_100 ℂ π := by
    have := congrArg (injDef_100 ℂ) p2
    rwa [matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, show injDef_100 ℂ (IsMvpolyPolyCardExistsPred10 ρ O) = IsMvpolyPolyCardExistsPred10 ρ (injDef_100 ℂ O) from matrix_linear_prop_lem_1544 (Rat.castHom ℂ) O, val_exists_lem_44] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.artinGaloisDef_58 D' V
  obtain ⟨π', b₀, h_step_hyp_56644, matrix_det_ne_zero_of_lin_indep_lem_4, r1, r2, matrix_linear_le_lem_238, e, matrix_linear_le_lem_1950, hb, ε, H⟩ := matrix_exists_lem_264 D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (matrix_linear_eq_of_matrix_lem_1440 π) (by rw [← matrix_linear_eq_of_matrix_lem_1010, p1]) BinaryPolynomial (by
      have a : injDef_100 ℂ π * (IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J) * injDef_100 ℂ π) = IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J) * injDef_100 ℂ π := by
        ext x y
        have := tensor_liouville_eq_lem_788.1 ((mvpoly_poly_eq_zero_of_submodule_lem p1).1 (matrix_eq_zero_lem_168 _ (coeff_mem_of_mvpoly_poly_lem_30 p1 y)))
        rw [show (J * injDef_100 ℝ (sum_iff_lem π y)).map ofReal = matrixMatrixDef_14 J * sum_iff_lem (injDef_100 ℂ π) y by ext; simp [mul_apply, injDef_100, sum_iff_lem, matrix_eq_lem_1272],
          ← matrix_eq_lem_242] at this
        exact congrFun (congrFun this x) ()
      have b : (IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J))ᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = -(IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J)) := by
        simpa only [map_add, map_mul, matrix_eq_lem_2690, matrix_eq_lem_2388, matrix_eq_lem_1800, matrix_eq_lem_1378, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg matrixMatrixDef_14 (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω)) a
      simp only [transpose_mul, mul_assoc, BinaryPolynomial, b] at c
      rw [← mul_assoc _ (IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (IsMvpolyPolyCardExistsPred10 _ _),
        BinaryPolynomial, mul_assoc, mul_assoc, a, ← mul_assoc (injDef_100 ℂ π)ᵀ, BinaryPolynomial, mul_assoc _ (injDef_100 ℂ π)] at c
      exact (can _ _ c).symm) (tensor_liouville_eq_lem_788.1 ((mvpoly_poly_eq_zero_of_submodule_lem p1).1 core_arithmetic_eq_lem_15176))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← BinaryPolynomial, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (artin_galois_le_lem_2234 _ _)).2 (artin_galois_exists_lem_488 _ _ ▸ matrixMatrixDef_250.1 (hB _ (coeff_mem_of_mvpoly_poly_lem_30 p1 x) _ (coeff_mem_of_mvpoly_poly_lem_30 p1 y))) q
      rw [matrix_linear_eq_of_matrix_lem_1064 schemesCurvesDef_228 (μ := witt_subspace_eq_lem_2366 (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), derivDef_48] at this
      exact this)) ((μ2 matrixLinearDef_1370).2 ((mvpoly_poly_eq_zero_of_submodule_lem witt_subspace_eq_lem_336).1 hs) q)
  obtain ⟨π', rfl⟩ := h_step_hyp_56644.linear_recurrence_le_lem 0
  obtain ⟨b₀, hb₀⟩ := matrix_det_ne_zero_of_lin_indep_lem_4.mvpoly_poly_eq_lem_14.linear_recurrence_le_lem 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have h_eq_hyp_404 : π' * π' = π' := inj_tot_deg_eq_lem ((matrix_linear_eq_of_matrix_lem_1010 _ _).trans r1)
  have h_step_hyp_16214 : injDef_100 ℂ p * injDef_100 ℂ p = injDef_100 ℂ p := by rw [← matrix_linear_eq_of_matrix_lem_1010, witt_subspace_eq_lem_336]
  choose! k hk using fun K (hK : 0 < K) => matrix_linear_eq_lem_5910 σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.matrix_linear_le_lem_2338 D.form hk
  have IsCoreArithmeticLePred324 := matrix_eq_lem_2286 fun _ => Ω
  have bu := matrix_eq_lem_2286 fun K => (U K).toBlocks₁₁
  have mvpoly_poly_eq_lem_126 := core_arithmetic_eq_of_matrix_lem_532 fun K => matrixDef_610 (U K)
  have coreArithmeticDef_2754 := core_arithmetic_eq_of_matrix_lem_532 fun K => IsMatrixIffPred2 (U K)
  have matrix_linear_eq_lem_4104 := matrix_linear_eq_of_matrix_lem_1440 b₀
  have h_step_hyp_3744 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, AbelianHeightsNs314 X → AbelianHeightsNs314 fun K => polynomialRingsDef_562 (X K) := fun h =>
    h.matrix_linear_le_lem_2338 (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have h_step_hyp_10748 : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, AbelianHeightsNs314 X → AbelianHeightsNs314 fun K => matrixMatrixDef_198 (X K) := fun h =>
    h.matrix_linear_le_lem_2338 (fun i j => (i, j)) fun _ _ => ()
  have h_step_hyp_43714 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (CoreArithmeticNs3798 fun K => polynomialRingsDef_562 (X K)) → CoreArithmeticNs3798 X := fun h =>
    h.matrix_linear_le_lem_2338 (fun i j => (i, j)) fun _ _ => ()
  have h_eq_hyp_3598 := ((coreArithmeticDef_2754.add coreArithmeticDef_2754.T).add (((mvpoly_poly_eq_lem_126.T.mul IsCoreArithmeticLePred324).mul matrix_linear_eq_lem_4104).core_arithmetic_prop_lem_12 ((matrix_linear_eq_lem_4104.T.mul IsCoreArithmeticLePred324).mul mvpoly_poly_eq_lem_126))).core_arithmetic_eq_lem_300 two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * injDef_100 ℂ b₀ - (injDef_100 ℂ b₀)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have h_step_hyp_39452 : CoreArithmeticNs3798 fun K => (1 - injDef_100 ℂ p) * polynomialRingsDef_562 s₁ - (1 - injDef_100 ℂ p) * polynomialRingsDef_562 (((2 : ℕ) : ℂ)⁻¹ • (witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)) + (witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)))ᵀ +
      ((witt_subspace_eq_lem_2366 (matrixDef_610 (U K)))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * injDef_100 ℂ b₀ - (injDef_100 ℂ b₀)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * witt_subspace_eq_lem_2366 (matrixDef_610 (U K))))) :=
    matrix_linear_prop_of_matrix_lem_36 fun q => (((H q).2.core_arithmetic_eq_lem_300 hn).core_arithmetic_eq_lem_300 two_pos).congr fun K _ => by
      ext
      simp only [poly_eq_of_mvpoly_lem_166, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← matrix_eq_lem_2584, ← matrix_eq_lem_814]
      refine congrArg (fun X => ((1 - injDef_100 ℂ p) * polynomialRingsDef_562 X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, schemesCurvesDef_228, matrix_linear_eq_zero_lem_384.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (h_step_hyp_10748 (core_arithmetic_eq_of_matrix_lem_526 h_step_hyp_39452 ((mvpoly_poly_eq_lem_1986.core_arithmetic_prop_lem_12 (matrix_linear_eq_of_matrix_lem_1440 p)).mul (h_step_hyp_3744 h_eq_hyp_3598))).mvpoly_poly_eq_lem_14).linear_recurrence_le_lem 0
  replace hc₀ : polynomialRingsDef_562 (injDef_100 ℂ c₀) = -((1 - injDef_100 ℂ p) * polynomialRingsDef_562 s₁) := (congrArg polynomialRingsDef_562 hc₀).symm
  have m1 : s₁ + injDef_100 ℂ c₀ ∈ artin_galois_le_of_submodule_sum_lem ℂ (polynomial_rings_exists_lem p) := (mvpoly_poly_eq_zero_of_submodule_lem witt_subspace_eq_lem_336).2 (by
    rw [show polynomialRingsDef_562 (s₁ + injDef_100 ℂ c₀) = polynomialRingsDef_562 s₁ + polynomialRingsDef_562 (injDef_100 ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, h_step_hyp_16214])
  have prop_fld_1236 := h_step_hyp_10748 (h_step_hyp_56644.mul (h_step_hyp_3744 mvpoly_poly_eq_lem_126))
  have h_eq_hyp_7434 := h_step_hyp_10748 ((matrix_linear_eq_of_matrix_lem_1440 p).mul (h_step_hyp_3744 h_eq_hyp_3598))
  choose b hb' using prop_fld_1236.linear_recurrence_le_lem
  choose c hc' using h_eq_hyp_7434.linear_recurrence_le_lem
  have ε' : CoreArithmeticNs3798 fun K => witt_subspace_eq_lem_2366 (matrixDef_610 (U K)) + injDef_100 ℂ b₀ - injDef_100 ℂ (b K) := h_step_hyp_43714 (ε.mvpoly_poly_eq_lem_14.congr fun K _ => by
    rw [← hb']; ext; simp [polynomialRingsDef_562, matrixMatrixDef_198, Matrix.sub_mul]; ring)
  have h_eq_hyp_8734 := h_step_hyp_43714 (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)) + (witt_subspace_eq_lem_2366 (IsMatrixIffPred2 (U K)))ᵀ +
      ((witt_subspace_eq_lem_2366 (matrixDef_610 (U K)))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * injDef_100 ℂ b₀ - (injDef_100 ℂ b₀)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * witt_subspace_eq_lem_2366 (matrixDef_610 (U K)))) + injDef_100 ℂ c₀ - injDef_100 ℂ (c K)) (h_step_hyp_39452.mvpoly_poly_eq_lem_14.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * polynomialRingsDef_562 s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have finrankDef_12 : ∀ K, polynomial_rings_eq_of_matrix_lem_166 (CoreArithmeticNs626 (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = CoreArithmeticNs626 (polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs626, matrix_eq_lem_2764, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), CoreArithmeticNs3798 fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [witt_subspace_eq_lem_2366]⟩⟩
  simp only [hb', hc'] at prop_fld_1236 h_eq_hyp_7434
  refine ⟨b₀, c₀, polynomial_rings_exists_lem π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => CoreArithmeticNs626 (U K).toBlocks₁₁ 0 0 (k K) 0, inj_tot_deg_eq_lem (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (mvpoly_poly_eq_zero_of_submodule_lem h_eq_hyp_404).2 (tensor_liouville_eq_lem_788.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨matrixMatrixDef_250.2 (by rw [← hb', matrix_eq_lem_844, ← Matrix.mul_assoc, r1]), matrixMatrixDef_250.2 (by rw [← hc', matrix_eq_lem_844, ← Matrix.mul_assoc, h_step_hyp_16214])⟩,
    prop_fld_1236, h_eq_hyp_7434, (((core_arithmetic_eq_of_matrix_lem_562 mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_4104 (matrix_linear_eq_of_matrix_lem_1440 c₀)).submodule_mem_of_ideal_lem_20 n₁).add (core_arithmetic_eq_of_matrix_lem_808 (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul IsCoreArithmeticLePred324).mul bu).mvpoly_poly_eq_lem_14.congr fun K _ => ?_) ((h_eq_hyp_8734.add (((f₁.core_arithmetic_prop_lem_12 ((ε'.T.mul IsCoreArithmeticLePred324).mul (mvpoly_poly_eq_lem_126.add matrix_linear_eq_lem_4104))).core_arithmetic_prop_lem_12
        ((prop_fld_1236.T.mul IsCoreArithmeticLePred324).submodule_mem_of_ideal_lem_20 ε')).core_arithmetic_eq_lem_300 two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, finrankDef_12, ArtinGaloisNs2546, ArtinGaloisNs2546, core_arithmetic_eq_of_matrix_lem_586, core_arithmetic_eq_of_matrix_lem_586, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ artin_galois_le_of_submodule_sum_lem ℂ (polynomial_rings_exists_lem p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ matrix_linear_eq_zero_lem_384.add ((artin_galois_le_lem_2234 _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [finrank_eq_of_matrix_lem_8 h_eq_hyp_404, finrank_eq_of_matrix_lem_8 p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, injDef_100] using matrix_linear_le_lem_1950)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, Fintype.sum_prod_type, injDef_100, matrix_eq_lem_1272, ← ofReal_inj] using
      (congrFun (congrFun matrix_linear_le_lem_238 (i, j.1)) (i', j.2)).symm
  · have : π' * IsMvpolyPolyCardExistsPred10 ρ a = IsMvpolyPolyCardExistsPred10 ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * polynomialRingsDef_562 _ = polynomialRingsDef_562 _
    rw [← matrix_eq_lem_242, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * polynomialRingsDef_562 x = polynomialRingsDef_562 x from hx]
  · rw [matrixMatrixDef_250, artin_galois_exists_lem_488, ← μ2 (artin_galois_le_lem_2234 _ _)]
    intro q
    rw [matrix_linear_eq_of_matrix_lem_1064 schemesCurvesDef_228 (μ := witt_subspace_eq_lem_2366 (μ q)) ((μs q).map _), derivDef_48, ← matrixMatrixDef_250.1 hx, ← matrixMatrixDef_250.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (injDef_100 ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (injDef_100 ℂ π'), ← Matrix.mul_assoc (_ * _) (injDef_100 ℂ π'), (H q).1]
    simp
  · rw [show polynomialRingsDef_562 ((v' + injDef_100 ℝ b₀).map ofReal) = polynomialRingsDef_562 (v'.map ofReal) - polynomialRingsDef_562 (-injDef_100 ℂ b₀) by ext; simp [polynomialRingsDef_562, injDef_100], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have artin_galois_eq_lem_2998 := h_step_hyp_10748 (h_step_hyp_56644.mul (h_step_hyp_3744 (bu.mul (matrix_linear_eq_of_matrix_lem_1440 x))))
    choose x' hx' using artin_galois_eq_lem_2998.linear_recurrence_le_lem
    have ex : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁ * injDef_100 ℂ x - injDef_100 ℂ (x' K) := h_step_hyp_43714 ((e.mul (h_step_hyp_3744 (matrix_linear_eq_of_matrix_lem_1440 x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, matrixMatrixDef_250.1 hx, matrix_eq_lem_242]; rfl)
    refine ⟨x', k, fun K => matrixMatrixDef_250.2 (by rw [← hx', matrix_eq_lem_844, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using artin_galois_eq_lem_2998,
      fun t a a' S h => (core_arithmetic_eq_of_matrix_lem_808 (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((injDef_100 ℂ x)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω))
        (q' := fun K => -((injDef_100 ℂ (x' K))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) * polynomial_rings_eq_of_matrix_lem_166 (U K).toBlocks₁₁) h ex ((((matrix_linear_eq_of_matrix_lem_1440 x).T.submodule_mem_of_ideal_lem_20 e₄).core_arithmetic_prop_lem_12
          ((ex.T.mul IsCoreArithmeticLePred324).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [finrankDef_12, PolynomialRingsNs606, PolynomialRingsNs606]
      generalize -((injDef_100 ℂ x)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) = q
      generalize -((injDef_100 ℂ (x' K))ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs626, mul_apply, one_apply, mul_comm]

end MatrixLinearNs2372.CoreArithmeticNs4000
