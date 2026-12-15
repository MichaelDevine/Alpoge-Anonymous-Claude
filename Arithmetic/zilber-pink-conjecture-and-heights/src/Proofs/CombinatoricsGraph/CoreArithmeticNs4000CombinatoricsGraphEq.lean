import Proofs.CoreArithmetic.CoreArithmeticNs4000CoreArithmeticNs3798
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem combinatorics_graph_eq_zero_of_matrix_lem_2 (D : SchemesCurvesNs262 Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) ((2 : ℂ)⁻¹ • submoduleDef_248 e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.TensorLiouvilleStruct26 m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.TensorLiouvilleStruct26]), mulVec_zero]
  rw [← matrix_eq_lem_1022, ← mulVec_smul, D.form.det_sum_exists_lem]
  refine polynomial_rings_eq_lem_2414 (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω (matrix_mem_lem_242 x) (matrix_mem_lem_242 z)
    have h1 := D.complex_analytic_eq_lem_464 (γ *ᵥ x) (γ *ᵥ z)
    rw [← matrix_eq_lem_1022, ← matrix_eq_lem_1022, matrix_exists_lem_178, ← matrix_eq_lem_1354, ← map_mul, ← map_mul, hγ, ← artinGaloisDef_26, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.complex_analytic_eq_lem_464 x z, mul_mul_mul_comm, ← artin_galois_eq_lem_10166, add_halves, hn, artin_galois_ne_zero_lem_124, one_mul]
  · simp only [a, Pi.smul_apply, complex_analytic_eq_lem_268]
    split_ifs with h
    · simp [h, torus_fourier_ne_zero_lem, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.TensorLiouvilleStruct26, D.TensorLiouvilleStruct26, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem combinatorics_graph_ne_zero_of_matrix_lem (D : SchemesCurvesNs262 Ω χ J Θ) (D' : SchemesCurvesNs262 Ω χ J' witt_fld) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 γ * J = J' * artin_galois_iff_lem_86 γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (polynomial_rings_eq_of_matrix_lem_166 γ)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 γ = polynomial_rings_eq_of_matrix_lem_166 Ω := by rw [← matrix_eq_lem_1354, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (submoduleDef_248 m) (fun y => witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y) := fun m =>
    funext fun y => by rw [complex_analytic_eq_of_matrix_lem_14 ha, matrix_eq_lem_1022, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (complex_analytic_mem_of_matrix_lem_6 F (complex_analytic_mem_of_matrix_lem_4 ha (by rw [← matrix_eq_lem_2388, ← map_mul, ← map_mul, matrix_eq_zero_lem_168]) D'.artin_galois_prop_lem_1672) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.TensorLiouvilleStruct26 (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.TensorLiouvilleStruct26 m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, complex_analytic_eq_of_matrix_lem_22 F, complex_analytic_eq_of_matrix_lem_22 F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.TensorLiouvilleStruct26, one_mul]
    rw [mul_comm (χ m), hx, ← artin_galois_eq_lem_10166, ← neg_one_smul ℂ x, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10]
    congr 2; linear_combination (1 / 2) * F.matrix_linear_mem_lem_14 x (submoduleDef_248 m)
  have e := congrArg (L Ω x) hc
  rw [complex_analytic_eq_of_matrix_lem_22 F, add_neg_cancel, matrix_eq_lem_1284, ← neg_one_smul ℂ x, complex_analytic_eq_zero_lem_10, F.self, mul_zero, zero_div, torus_fourier_ne_zero_lem, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (matrix_norm_le_lem F ha).2, -mul_neg] using congrFun e ((-(polynomial_rings_eq_of_matrix_lem_166 Ω * (polynomial_rings_eq_of_matrix_lem_166 γ)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem CombinatoricsGraphNs392.pull {ρ' : Type} [Fintype ρ'] (l : CombinatoricsGraphNs392 Ω σ Θ witt_fld u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    CombinatoricsGraphNs392 Ω σ Θ witt_fld u κ (v * witt_subspace_eq_lem_2366 μ) (v' * witt_subspace_eq_lem_2366 μ) ((witt_subspace_eq_lem_2366 μ)ᵀ * s * witt_subspace_eq_lem_2366 μ) ((witt_subspace_eq_lem_2366 μ)ᵀ * s' * witt_subspace_eq_lem_2366 μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((witt_subspace_eq_lem_2366 μ)ᵀ * X * witt_subspace_eq_lem_2366 μ) *ᵥ m = (witt_subspace_eq_lem_2366 μ *ᵥ m) ⬝ᵥ X *ᵥ witt_subspace_eq_lem_2366 μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [matrix_mem_lem_22, core_arithmetic_lt_of_matrix_lem_4, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (core_arithmetic_mem_of_matrix_lem_18 μ hm)

def core_arithmetic_eq_lem_154 {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def IsCoreArithmeticEqPred {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def IsMvpolyPolyCardExistsPred10 {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def tensorPower {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (core_arithmetic_eq_lem_154 y j)
omit [DecidableEq ι] in
theorem matrix_eq_lem_2790 {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : core_arithmetic_eq_lem_154 (IsMvpolyPolyCardExistsPred10 ρ X *ᵥ y) j = X *ᵥ core_arithmetic_eq_lem_154 y j := by
  ext i; simp [core_arithmetic_eq_lem_154, IsMvpolyPolyCardExistsPred10, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem matrix_linear_prop_lem_1544 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (IsMvpolyPolyCardExistsPred10 ρ X).map f = IsMvpolyPolyCardExistsPred10 ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem matrix_eq_lem_1378 (X : Matrix ι ι ℤ) : polynomial_rings_eq_of_matrix_lem_166 (IsMvpolyPolyCardExistsPred10 ρ X) = IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 X) := matrix_linear_prop_lem_1544 (Int.castRingHom ℂ) X
theorem matrix_eq_lem_1870 (X : Matrix ι ι ℤ) : artin_galois_iff_lem_86 (IsMvpolyPolyCardExistsPred10 ρ X) = IsMvpolyPolyCardExistsPred10 ρ (artin_galois_iff_lem_86 X) := matrix_linear_prop_lem_1544 (Int.castRingHom ℝ) X
theorem matrix_eq_lem_1800 (X : Matrix ι ι ℝ) : matrixMatrixDef_14 (IsMvpolyPolyCardExistsPred10 ρ X) = IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 X) := matrix_linear_prop_lem_1544 ofRealHom X
omit [DecidableEq ι] in
theorem norm_le_lem_362 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : IsMvpolyPolyCardExistsPred10 ρ X * IsMvpolyPolyCardExistsPred10 ρ Y = IsMvpolyPolyCardExistsPred10 ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem abelian_heights_eq_lem_142 {R : Type} [CommRing R] (X : Matrix ι ι R) : (IsMvpolyPolyCardExistsPred10 ρ X)ᵀ = IsMvpolyPolyCardExistsPred10 ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem matrix_sum_eq_lem_58 {R : Type} [CommRing R] : IsMvpolyPolyCardExistsPred10 ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem sum_eq_of_matrix_lem_228 (x y : ι × ρ → ℂ) : artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 ρ Ω) x y = ∑ j, artinGaloisDef_26 Ω (core_arithmetic_eq_lem_154 x j) (core_arithmetic_eq_lem_154 y j) := by
  simp only [artinGaloisDef_26, matrix_eq_lem_1378, ← matrix_eq_lem_2790]
  simp [dotProduct, Fintype.sum_prod_type_right, core_arithmetic_eq_lem_154]
theorem matrix_sum_prod_eq_lem {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem prod_eq_lem_490 (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (IsMvpolyPolyCardExistsPred10 ρ Ω) x (tensorPower ρ f) y = ∏ j, L Ω (core_arithmetic_eq_lem_154 x j) f (core_arithmetic_eq_lem_154 y j) := by
  simp only [complex_analytic_eq_of_matrix_lem, Finset.prod_mul_distrib, ← matrix_sum_prod_eq_lem, sum_eq_of_matrix_lem_228, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem combinatorics_graph_lt_lem_746 {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : core_arithmetic_eq_lem_154 (IsCoreArithmeticEqPred j x) j' = if j' = j then x else 0 := by
  ext i; simp only [core_arithmetic_eq_lem_154, IsCoreArithmeticEqPred]; split_ifs <;> rfl
theorem combinatorics_graph_iff_lem_50 (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 ρ Ω) (IsCoreArithmeticEqPred j x) y = artinGaloisDef_26 Ω x (core_arithmetic_eq_lem_154 y j) := by
  rw [sum_eq_of_matrix_lem_228, Finset.sum_eq_single j (fun b _ h => by rw [combinatorics_graph_lt_lem_746, if_neg h, complex_analytic_eq_zero_lem_70]) (by simp), combinatorics_graph_lt_lem_746, if_pos rfl]
theorem prod_iff_lem_16 {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ complexAnalyticDef_22 (ι × ρ) ↔ ∀ j, c • core_arithmetic_eq_lem_154 y j ∈ complexAnalyticDef_22 ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨core_arithmetic_eq_lem_154 m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem SchemesCurvesNs262.pow (D : SchemesCurvesNs262 Ω χ J Θ) : SchemesCurvesNs262 (IsMvpolyPolyCardExistsPred10 ρ Ω) (fun m => ∏ j, χ (core_arithmetic_eq_lem_154 m j)) (IsMvpolyPolyCardExistsPred10 ρ J) (tensorPower ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [abelian_heights_eq_lem_142, D.form.mvpolyPolySumDef_28]; exact blockDiagonal_neg _
  · rw [norm_le_lem_362, D.form.sq, matrix_sum_eq_lem_58]
  · rw [norm_le_lem_362, D.sq, matrix_sum_eq_lem_58]
  · rw [matrix_eq_lem_1870, abelian_heights_eq_lem_142, norm_le_lem_362, norm_le_lem_362, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.TensorLiouvilleStruct26, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, ComplexAnalyticNs196 fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (core_arithmetic_eq_lem_154 y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using complex_analytic_eq_lem_110 1
      | insert j t h ih =>
        have := (D.artin_galois_prop_lem_1672.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [sum_eq_of_matrix_lem_228, ← Finset.sum_neg_distrib, Finset.sum_div, matrix_sum_prod_eq_lem, tensorPower, tensorPower, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.artin_galois_prop_lem_1672.2 (core_arithmetic_eq_lem_154 v j) (by rw [← matrix_eq_lem_2790, ← matrix_eq_lem_1800, core_arithmetic_eq_lem_15176]; rfl) _
  · rw [prod_eq_lem_490, Pi.smul_apply, tensorPower, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (core_arithmetic_eq_lem_154 m j)) _
  · have matrix_linear_eq_lem_13958 : ∀ (j : ρ) (x z : ι → ℂ), IsCoreArithmeticEqPred j (x + z) = IsCoreArithmeticEqPred j x + IsCoreArithmeticEqPred j z := fun j x z => by
      ext p; simp only [IsCoreArithmeticEqPred, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), core_arithmetic_eq_lem_154 w j = 0 → ∃ c : ℂ, (fun z => f (IsCoreArithmeticEqPred j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, core_arithmetic_eq_lem_154 (IsCoreArithmeticEqPred j z + w) j = z := fun z => by
        ext i; simpa [core_arithmetic_eq_lem_154, IsCoreArithmeticEqPred] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨IsCoreArithmeticEqPred j, matrix_linear_eq_lem_13958 j⟩, fun c x => by ext p; simp [IsCoreArithmeticEqPred]⟩ w, fun v core_arithmetic_eq_lem_15176 z => ?_⟩
        fun m => complex_analytic_iff_lem_46.2 fun z => ?_
      · have := hf.2 (IsCoreArithmeticEqPred j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : core_arithmetic_eq_lem_154 (matrixMatrixDef_14 (IsMvpolyPolyCardExistsPred10 ρ J) *ᵥ IsCoreArithmeticEqPred j v) j' = I • core_arithmetic_eq_lem_154 (IsCoreArithmeticEqPred j v) j') i
          rw [matrix_eq_lem_1800, matrix_eq_lem_2790, combinatorics_graph_lt_lem_746]; split_ifs <;> simp [core_arithmetic_eq_lem_15176]) (IsCoreArithmeticEqPred j z + w)
        rwa [combinatorics_graph_iff_lem_50, e, add_right_comm, ← matrix_linear_eq_lem_13958] at this
      · have := complex_analytic_iff_lem_46.1 (hl (IsCoreArithmeticEqPred j m)) (IsCoreArithmeticEqPred j z + w)
        rwa [show submoduleDef_248 (IsCoreArithmeticEqPred j m) = IsCoreArithmeticEqPred j (submoduleDef_248 m) by ext p; simp [IsCoreArithmeticEqPred, complex_analytic_eq_lem_268], combinatorics_graph_iff_lem_50, e, add_right_comm, ← matrix_linear_eq_lem_13958,
          Finset.prod_eq_single j (fun b _ h => by rw [combinatorics_graph_lt_lem_746, if_neg h, D.complex_analytic_eq_lem_942]) (by simp), combinatorics_graph_lt_lem_746, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (core_arithmetic_eq_lem_154 y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [core_arithmetic_eq_lem_154])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (core_arithmetic_eq_lem_154 y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [IsCoreArithmeticEqPred, core_arithmetic_eq_lem_154, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [IsCoreArithmeticEqPred, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [tensorPower] using h2 y Finset.univ
theorem card_eq_of_matrix_lem_8 {N : ℕ} {X Y : Matrix ι ι ℤ} (h : MatrixLinearNs774 N X Y) : MatrixLinearNs774 N (IsMvpolyPolyCardExistsPred10 ρ X) (IsMvpolyPolyCardExistsPred10 ρ Y) :=
  matrix_zmod_iff_lem_18.2 (by rw [artin_galois_eq_lem_2758, artin_galois_eq_lem_2758, matrix_linear_prop_lem_1544, matrix_linear_prop_lem_1544, ideal_matrix_prime_iff_lem_2.1 h])
theorem Val.pow (h : Val σ Θ witt_fld u κ) : Val σ (tensorPower ρ Θ) (tensorPower ρ witt_fld) (fun N => IsMvpolyPolyCardExistsPred10 ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [tensorPower, map_prod, h.2 N K a b _ (prod_iff_lem_16.1 hy _), Finset.prod_mul_distrib, matrix_eq_lem_1378, matrix_eq_lem_2790, Finset.prod_const,
      Finset.card_univ]⟩
theorem MatrixLinearNs1674.pow (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) : MatrixLinearNs1674 (IsMvpolyPolyCardExistsPred10 ρ Ω) σ (tensorPower ρ Θ) (tensorPower ρ witt_fld) fun N => IsMvpolyPolyCardExistsPred10 ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => card_eq_of_matrix_lem_8 (h.core_arithmetic_ne_zero_lem_468 N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [abelian_heights_eq_lem_142, norm_le_lem_362, norm_le_lem_362, show k • IsMvpolyPolyCardExistsPred10 ρ Ω = IsMvpolyPolyCardExistsPred10 ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact card_eq_of_matrix_lem_8 a.2
theorem core_arithmetic_eq_lem_24132 {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, PolynomialRingsRingNs Ω σ Θ witt_fld u N (core_arithmetic_eq_lem_154 y j) (core_arithmetic_eq_lem_154 y' j) (c j)) :
    PolynomialRingsRingNs (IsMvpolyPolyCardExistsPred10 ρ Ω) σ (tensorPower ρ Θ) (tensorPower ρ witt_fld) (fun N => IsMvpolyPolyCardExistsPred10 ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [prod_eq_lem_490, map_prod, h _ _ (prod_iff_lem_16.1 hx _), Finset.prod_mul_distrib, matrix_eq_lem_1378, matrix_eq_lem_2790]
theorem CoreArithmeticNs1928.combinatorics_graph_eq_lem_6014 (S : CoreArithmeticNs1928 Ω σ Θ witt_fld u κ) : TensorLiouvilleNs176 (IsMvpolyPolyCardExistsPred10 ρ Ω) σ (tensorPower ρ Θ) (tensorPower ρ witt_fld) fun N => IsMvpolyPolyCardExistsPred10 ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.matrix_linear_ne_zero_of_matrix_lem_2 N (y := core_arithmetic_eq_lem_154 y j) fun i => hy (i, j)
  have col : ∀ {p a}, PolynomialRingsRingNs (IsMvpolyPolyCardExistsPred10 ρ Ω) σ (tensorPower ρ Θ) (tensorPower ρ witt_fld) (fun N => IsMvpolyPolyCardExistsPred10 ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) (core_arithmetic_eq_lem_154 y j) (core_arithmetic_eq_lem_154 p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * (2 * N) ^ 2)) *ᵥ x l) witt_fld (core_arithmetic_eq_lem_154 p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (core_arithmetic_eq_lem_154 y l)), fun z hz => ?_⟩
    have e : ∀ l, core_arithmetic_eq_lem_154 (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (prod_iff_lem_16.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [prod_eq_lem_490, map_prod, matrix_eq_lem_1378, matrix_eq_lem_2790, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have combinatorics_graph_eq_lem_5482 : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [combinatorics_graph_eq_lem_5482 fun l w => σ (L Ω w Θ (core_arithmetic_eq_lem_154 y l)), combinatorics_graph_eq_lem_5482 fun l w => L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * (2 * N) ^ 2)) *ᵥ w) witt_fld (core_arithmetic_eq_lem_154 p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.matrix_linear_eq_of_mvpoly_poly_lem_8 hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have core_arithmetic_eq_lem_15176 : (fun r : ι × ρ => w r.2 r.1) ∈ complexAnalyticDef_22 (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact prod_iff_lem_16.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, core_arithmetic_eq_lem_15176, rfl, (h2.const (h1.shift D'.pow core_arithmetic_eq_lem_15176) ⟨fun r => x r.2 r.1, prod_iff_lem_16.2 hx, by
    rw [prod_eq_lem_490]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def polynomialRingsDef_562 {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def poly_eq_of_mvpoly_lem_166 {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem CombinatoricsGraphNs392.pow (l : CombinatoricsGraphNs392 Ω σ Θ witt_fld u κ v v' s s' B C) : CombinatoricsGraphNs392 (IsMvpolyPolyCardExistsPred10 ρ Ω) σ (tensorPower ρ Θ) (tensorPower ρ witt_fld) (fun N => IsMvpolyPolyCardExistsPred10 ρ (u N))
    (κ ^ Fintype.card ρ) (polynomialRingsDef_562 v) (polynomialRingsDef_562 v') (poly_eq_of_mvpoly_lem_166 s) (poly_eq_of_mvpoly_lem_166 s') (fun K => polynomialRingsDef_562 (B K)) fun K => poly_eq_of_mvpoly_lem_166 (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, core_arithmetic_eq_lem_154 (polynomialRingsDef_562 X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [core_arithmetic_eq_lem_154, polynomialRingsDef_562, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ poly_eq_of_mvpoly_lem_166 X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [poly_eq_of_mvpoly_lem_166, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have matrix_linear_eq_lem_9940 : poly_eq_of_mvpoly_lem_166 s' - witt_subspace_eq_lem_2366 (poly_eq_of_mvpoly_lem_166 (C K)) = poly_eq_of_mvpoly_lem_166 (s' - witt_subspace_eq_lem_2366 (C K)) := by ext; simp [poly_eq_of_mvpoly_lem_166, witt_subspace_eq_lem_2366, trace]
  obtain ⟨n, hn⟩ := hm
  convert core_arithmetic_eq_lem_24132 (y := polynomialRingsDef_562 v *ᵥ m) (y' := polynomialRingsDef_562 (v' - witt_subspace_eq_lem_2366 (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [complex_analytic_eq_lem_268, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [matrix_linear_eq_lem_9940, e2, e2, sum_eq_of_matrix_lem_228, show witt_subspace_eq_lem_2366 (polynomialRingsDef_562 (B K)) = polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← matrix_sum_prod_eq_lem, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end MatrixLinearNs2372.CoreArithmeticNs4000
