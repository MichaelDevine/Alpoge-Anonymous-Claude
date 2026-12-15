import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves74

namespace CoreArithmeticNs2522

open Matrix SchemesCurvesGaloisNs4 CoreArithmeticNs1650.CoreArithmeticNs2796 CategoryTheory

variable {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g g' : ℕ}

abbrev IsInjEqPred4 (φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B) : Prop := SchemesCurvesNs36.SchemesCurvesNs918 (A := IsNormLePred22 A) (B := IsNormLePred22 B) φ

private theorem matrix_linear_eq_lem_104 : Function.Injective (ArtinGaloisNs1088.map A e rfl : CoreArithmeticNs1034 A →+ _) := SchemesCurvesNs36.inj_prop_lem_106 (IsNormLePred22 A) e rfl

namespace SchemesCurvesNs684

private theorem matrix_exists_lem_84 (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g') {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B}
    (h : IsInjEqPred4 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, ArtinGaloisNs1088.map A e rfl P = F.exp z →
      ArtinGaloisNs1088.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := schemes_curves_prop_lem_74 (A := IsNormLePred22 A) (B := IsNormLePred22 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
    ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  exact ⟨T, fun P z p => (SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_18 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem convex_measure_eq_lem_2872 [NumberField K] (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B, IsInjEqPred4 φ ∧
      ∀ P z, ArtinGaloisNs1088.map A e rfl P = F.exp z → ArtinGaloisNs1088.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact schemes_curves_eq_of_matrix_lem_20 (A := IsNormLePred22 A) (B := IsNormLePred22 B) (u := F.exp) (u' := F'.exp)
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩ k

variable (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g) {a a' : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} {φ φ' : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B}

def IsMatrixMatrixEqPred8 (φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B) (a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem core_arithmetic_prop_of_matrix_lem_14 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, ArtinGaloisNs1088.map A e rfl P = F.exp z → ArtinGaloisNs1088.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : IsMatrixMatrixEqPred8 F F' φ a :=
  fun q => matrix_linear_eq_lem_104 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem core_arithmetic_exists_lem_774 [NumberField K] (h : CombinatoricsGraphNs14 F.complex F'.complex a) :
    ∃ φ, IsInjEqPred4 φ ∧ IsMatrixMatrixEqPred8 F F' φ a := by
  obtain ⟨T, hT⟩ := (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).1 h
  obtain ⟨φ, p, k⟩ := convex_measure_eq_lem_2872 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, core_arithmetic_prop_of_matrix_lem_14 F F' hT k⟩

theorem core_arithmetic_exists_lem_346 (h : IsInjEqPred4 φ) : ∃ a, CombinatoricsGraphNs14 F.complex F'.complex a ∧ IsMatrixMatrixEqPred8 F F' φ a := by
  obtain ⟨T, k⟩ := matrix_exists_lem_84 F F' h
  choose c hc using fun l : ConvexMeasureNs60 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).2 ⟨T, hT⟩, core_arithmetic_prop_of_matrix_lem_14 F F' hT k⟩

theorem core_arithmetic_exists_lem_590 {P : CoreArithmeticNs1034 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.val_fld_6328.surj (ArtinGaloisNs1088.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, matrix_linear_eq_lem_104 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem core_arithmetic_iff_lem_1014 (h : IsMatrixMatrixEqPred8 F F' φ a) (h' : IsMatrixMatrixEqPred8 F F' φ' a') (s : CoreArithmeticNs92 K) :
    MatrixLinearNs944 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (N : ℚ) (m : ConvexMeasureNs60 g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → MatrixLinearNs726)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) MatrixLinearNs726), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → MatrixLinearNs726)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → MatrixLinearNs726) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.prop_fld_370 s N m n).2 (funext hn).symm, h, h', div, div, F'.prop_fld_370, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem core_arithmetic_eq_of_matrix_lem_6 {b : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} {ψ : CoreArithmeticNs1034 B →+ CoreArithmeticNs1034 A} (p : IsInjEqPred4 φ)
    (q : IsInjEqPred4 ψ) (h : IsMatrixMatrixEqPred8 F F' φ a) (k : IsMatrixMatrixEqPred8 F' F ψ b) (one : b * a = 1) (P : CoreArithmeticNs1034 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (schemes_curves_eq_lem_598 (q.comp p) (SchemesCurvesNs36.schemes_curves_eq_lem_3966 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.core_arithmetic_exists_lem_590 t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end SchemesCurvesNs684

open SchemesCurvesNs684 in
theorem core_arithmetic_eq_lem_21912 : SchemesCurvesNs18 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.core_arithmetic_exists_lem_774 F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.core_arithmetic_exists_lem_346 F' (SchemesCurvesNs36.SchemesCurvesNs582.schemes_curves_prop_lem_1668 p s)
    exact ⟨a', l', (core_arithmetic_iff_lem_1014 h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.core_arithmetic_exists_lem_774 F (a := b) (by
    rw [CombinatoricsGraphNs14, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : CoreArithmeticNs92 K) P, φ (s • P) = s • φ P := fun s P => by
    have := schemes_curves_eq_lem_598 (SchemesCurvesNs36.SchemesCurvesNs582.schemes_curves_prop_lem_1668 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.core_arithmetic_exists_lem_590 t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (core_arithmetic_iff_lem_1014 h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := core_arithmetic_eq_of_matrix_lem_6 p q h k left
  have two := core_arithmetic_eq_of_matrix_lem_6 q p k h right
  have convex_measure_prop_lem_1232 : ∀ (s : CoreArithmeticNs92 K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := SchemesCurvesNs36.TensorLiouvilleNs146.schemes_curves_eq_lem_1538 (A := IsNormLePred22 A) (B := IsNormLePred22 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := SchemesCurvesNs36.TensorLiouvilleNs146.schemes_curves_eq_lem_1538 (A := IsNormLePred22 B) (B := IsNormLePred22 A) (φ := ψ) ⟨q, convex_measure_prop_lem_1232⟩
  refine ⟨⟨f, f', SchemesCurvesNs36.TensorLiouvilleNs146.inj_eq_of_mvpoly_poly_lem (A := IsNormLePred22 A) (B := IsNormLePred22 A) fun P => ?_,
    SchemesCurvesNs36.TensorLiouvilleNs146.inj_eq_of_mvpoly_poly_lem (A := IsNormLePred22 B) (B := IsNormLePred22 B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end CoreArithmeticNs2522
