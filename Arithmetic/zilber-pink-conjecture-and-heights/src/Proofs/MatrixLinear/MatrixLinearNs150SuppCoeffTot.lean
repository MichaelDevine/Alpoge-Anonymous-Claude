import Proofs.MatrixLinear.MatrixLinearNs150ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs150
open Matrix Finset PureShimura.L PureShimura.Top.U
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 submodule_matrix_mem_lem_6 matrix_linear_mem_lem_1180 matrix_linear_eq_lem_2360 matrix_linear_eq_lem_2242)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : CoreArithmeticNs1920 n F} {P : Matrix (Fin n) (Fin m) F}
abbrev IsSuppCoeffTotDegExistsPred (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem matrix_eq_lem_54 {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (IsSuppCoeffTotDegExistsPred F) = (f • B).map (IsSuppCoeffTotDegExistsPred F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def PolynomialRingsNs756 : Subalgebra ℚ (CoreArithmeticNs1920 n F × CoreArithmeticNs1920 m ℚ) := ((absDef_436 P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (coeff_sum_mem_lem_80 F))
theorem matrix_linear_iff_lem_120 {A B} : (A, B) ∈ PolynomialRingsNs756 P ↔ P * mvpolyPolyMvpolyDef_106 F B = A * P := .rfl
theorem matrix_eq_lem_184 (τ : F →+* ℝ) {A B} (h : (A, B) ∈ PolynomialRingsNs756 P) : P.map τ * artin_galois_iff_lem_86 B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← matrix_linear_iff_lem_120.1 h, Matrix.map_mul, matrix_mem_lem_174]; rfl
variable (P) in
def polynomial_rings_iff_lem_218 (ψ : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 m ℚ := (Pᵀ * mvpolyPolyMvpolyDef_106 F ψ * P).map (IsSuppCoeffTotDegExistsPred F)
theorem matrix_linear_eventually_lem_2 {ψ : CoreArithmeticNs1920 n ℚ} {A B A' B'} (h : (A, B) ∈ PolynomialRingsNs756 P) (h' : (A', B') ∈ PolynomialRingsNs756 P) (e : Aᵀ * mvpolyPolyMvpolyDef_106 F ψ = mvpolyPolyMvpolyDef_106 F ψ * A') :
    Bᵀ * polynomial_rings_iff_lem_218 P ψ = polynomial_rings_iff_lem_218 P ψ * B' := by
  rw [polynomial_rings_iff_lem_218, ← matrix_eq_lem_902, ← matrix_eq_lem_2338, Matrix.mul_assoc _ P, matrix_linear_iff_lem_120.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← matrix_linear_iff_lem_120.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem sum_eq_lem_494 {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (IsSuppCoeffTotDegExistsPred F x : ℝ) = ∑ i, τ i x) (ψ : CoreArithmeticNs1920 n ℚ) :
    artin_galois_iff_lem_86 (polynomial_rings_iff_lem_218 P ψ) = ∑ i, (P.map (τ i))ᵀ * artin_galois_iff_lem_86 ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show artin_galois_iff_lem_86 ψ = _ from (matrix_mem_lem_174 (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure MatrixLinearNs2718 : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ polynomialRingsDef_1212 F x = 0 → x = 0
  combinatorics_graph_eq_lem_462 : ∀ w, ∃ x, P *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w
namespace MatrixLinearNs2718
variable (h : MatrixLinearNs2718 ε P)
include h
theorem matrix_eq_lem_410 {x y : IsPolynomialRingsEqPred490 m ℚ} (e : P *ᵥ polynomialRingsDef_1212 F x = P *ᵥ polynomialRingsDef_1212 F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [matrix_linear_eq_lem_2242, mulVec_sub, e, sub_self]))
theorem matrix_exists_lem_128 {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * mvpolyPolyMvpolyDef_106 F A = P * mvpolyPolyMvpolyDef_106 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.matrix_eq_lem_410 (by rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, mulVec_mulVec, e])
theorem matrix_eq_lem_888 (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * mvpolyPolyMvpolyDef_106 F B = ε * A := by
  choose x hx using fun j => h.combinatorics_graph_eq_lem_462 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem matrix_linear_eq_lem_3186 {A B : CoreArithmeticNs1920 n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.matrix_eq_lem_888 (1 : CoreArithmeticNs1920 n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem polynomial_rings_eq_lem_6 : ε * ε = ε := (h.matrix_linear_eq_lem_3186 (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : CoreArithmeticNs1920 n F} (c : Commute A ε) : ∃ B, (A, B) ∈ PolynomialRingsNs756 P :=
  (h.matrix_eq_lem_888 (A * P)).imp fun _ e => matrix_linear_iff_lem_120.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : CoreArithmeticNs1920 n F} {B B' : CoreArithmeticNs1920 m ℚ}
theorem cont_eq_zero_lem (a : (A, B) ∈ PolynomialRingsNs756 P) (b : (A', B') ∈ PolynomialRingsNs756 P) (e : A = A') : B = B' := h.matrix_exists_lem_128 ((matrix_linear_iff_lem_120.1 a).trans (e ▸ (matrix_linear_iff_lem_120.1 b).symm))
theorem polynomialRingsDef_124 (a : (A, B) ∈ PolynomialRingsNs756 P) (b : (A', B') ∈ PolynomialRingsNs756 P) (e : Commute A A') : B * B' = B' * B := h.cont_eq_zero_lem (artin_galois_le_lem_212 a b) (artin_galois_le_lem_212 b a) e
theorem matrix_linear_eq_lem_1240 (a : (A, B) ∈ PolynomialRingsNs756 P) (b : (A', B') ∈ PolynomialRingsNs756 P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.matrix_linear_eq_lem_3186 ((matrix_linear_iff_lem_120.1 (artin_galois_le_lem_212 a b :)).symm.trans ((congrArg (P * mvpolyPolyMvpolyDef_106 F ·) e).trans (matrix_linear_iff_lem_120.1 (artin_galois_le_lem_212 b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem mvpoly_poly_eq_lem_4 (e : (A, B) ∈ PolynomialRingsNs756 P) : B.trace = IsSuppCoeffTotDegExistsPred F (A * ε).trace := by
  let T : IsPolynomialRingsEqPred490 m ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ polynomialRingsDef_1212 F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ polynomialRingsDef_1212 F x)
    rw [mulVec_mulVec _ A, ← matrix_linear_iff_lem_120.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, matrix_linear_eq_of_matrix_lem_294, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.MatrixLinearNs1048.sum_eq_lem_1622]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ polynomialRingsDef_1212 F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.combinatorics_graph_eq_lem_462 w
  rw [← hx, s, hx, mulVec_mulVec]
theorem det_sum_exists_lem {ψ : CoreArithmeticNs1920 n ℚ} (s : εᵀ * mvpolyPolyMvpolyDef_106 F ψ = mvpolyPolyMvpolyDef_106 F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * mvpolyPolyMvpolyDef_106 F C = f • ε) :
    (f • (mvpolyPolyMvpolyDef_106 F ψ * P)).map (IsSuppCoeffTotDegExistsPred F) = Cᵀ * polynomial_rings_iff_lem_218 P ψ := by
  rw [polynomial_rings_iff_lem_218, ← matrix_eq_lem_902, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show mvpolyPolyMvpolyDef_106 F Cᵀ = (mvpolyPolyMvpolyDef_106 F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : CoreArithmeticNs1920 n ℚ} (s : εᵀ * mvpolyPolyMvpolyDef_106 F ψ = mvpolyPolyMvpolyDef_106 F ψ * ε) (d : ψ.det ≠ 0) : (polynomial_rings_iff_lem_218 P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : mvpolyPolyMvpolyDef_106 F ψ * P * mvpolyPolyMvpolyDef_106 F (replicateCol (Fin 1) x) = 0 := matrix_eq_lem_54 fun f => by
    obtain ⟨C, c⟩ := h.matrix_eq_lem_888 (f • 1 : CoreArithmeticNs1920 n F)
    rw [← Matrix.smul_mul, matrix_eq_lem_2338, h.det_sum_exists_lem s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (coeff_sum_mem_lem_80 F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem ideal_prime_eq_zero_lem {c : CoreArithmeticNs1920 m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ PolynomialRingsNs756 P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ PolynomialRingsNs756 P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.matrix_eq_lem_888 (1 : CoreArithmeticNs1920 n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w ∧ (P * mvpolyPolyMvpolyDef_106 F (c * C)) *ᵥ w = P *ᵥ polynomialRingsDef_1212 F (c *ᵥ x) := fun w => artin_galois_exists_lem_598 (W :=
    { carrier := {w | ∃ x, P *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w ∧ (P * mvpolyPolyMvpolyDef_106 F (c * C)) *ᵥ w = P *ᵥ polynomialRingsDef_1212 F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : IsPolynomialRingsEqPred490 m ℚ, polynomialRingsDef_1212 F (x + y) = polynomialRingsDef_1212 F x + polynomialRingsDef_1212 F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show polynomialRingsDef_1212 F (0 : IsPolynomialRingsEqPred490 m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← matrix_linear_eq_of_matrix_lem_294 Ω, ← matrix_linear_eq_of_matrix_lem_294 Ω, mulVec_mulVec, mulVec_mulVec,
          matrix_linear_iff_lem_120.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec]; rfl⟩
  have k : P * mvpolyPolyMvpolyDef_106 F c = P * mvpolyPolyMvpolyDef_106 F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ polynomialRingsDef_1212 F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.matrix_eq_lem_410 a, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, mulVec_mulVec, E.MatrixLinearNs1048.matrix_linear_lt_lem_236, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, matrix_linear_iff_lem_120.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, matrix_eq_lem_2100, Matrix.mul_assoc]⟩
end MatrixLinearNs2718
structure MatrixLinearNs556 (D₀ D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* CoreArithmeticNs1920 D.n ℚ) (ε : CoreArithmeticNs1920 D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  cen : ∀ c, c ∈ IsMvpolyPolyExistsPred54 D ↔ ∃ x, ω x = c
  g : MatrixLinearNs2718 ε G
  c : ε ∈ coeff_eq_lem_6 D₀.L F
  i : G * mvpolyPolyMvpolyDef_106 F ι = ε
  o : ∀ f, G * mvpolyPolyMvpolyDef_106 F (ω f) = f • G
  l : MatrixLinearNs2806 D.L D₀.L G
variable {D₀ D : PolynomialRingsNs280} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* CoreArithmeticNs1920 D.n ℚ}
theorem matrix_linear_exists_lem_138 (s₀ : IsPolynomialRingsNeZeroPred D₀) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) (h : ∀ c, c ∈ IsMvpolyPolyExistsPred54 D ↔ ∃ x, ω x = c) : ∃ ε G, MatrixLinearNs556 D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ IsMvpolyPolyExistsPred54 D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (det_ne_zero_lem_14 (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, matrix_linear_mem_lem_2370 D₀.L ℚ * M = ιᵀ * matrix_linear_mem_lem_2370 D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (IsSuppCoeffTotDegExistsPred F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (IsSuppCoeffTotDegExistsPred F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * mvpolyPolyMvpolyDef_106 F (ω f) = f • H := fun f => matrix_eq_lem_54 fun g => by
    rw [← Matrix.smul_mul, matrix_eq_lem_2338, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have absDef_436 : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * matrix_linear_mem_lem_2370 D₀.L ℚ = matrix_linear_mem_lem_2370 D₀.L ℚ * A₀ → A'ᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * mvpolyPolyMvpolyDef_106 F A = mvpolyPolyMvpolyDef_106 F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => matrix_eq_lem_54 fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, matrix_eq_lem_2338, matrix_eq_lem_902, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * mvpolyPolyMvpolyDef_106 F (ad D.L ℚ (ι *ᵥ x)) = mvpolyPolyMvpolyDef_106 F (ad D₀.L ℚ x) * H := fun x => absDef_436 _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, matrix_linear_eq_lem_290, neg_neg])
    (by rw [transpose_neg, neg_mul, matrix_linear_eq_lem_290, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ polynomialRingsDef_1212 F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun v =>
    MatrixLinearNs2072.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, polynomialRingsDef_1212, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => IsSuppCoeffTotDegExistsPred F (f * v i)) e
      refine (dotProduct_comm (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (MatrixLinearNs2072.combinatoricsGraphDef_12 m).matrix_linear_mem_lem_2370, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * mvpolyPolyMvpolyDef_106 F ι ≠ 0 := fun e => (MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ coeff_eq_lem_6 D₀.L ℚ, ∃ f : F, mvpolyPolyMvpolyDef_106 F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := MatrixLinearNs2072.matrix_linear_exists_lem_1260 s₀ b (mvpoly_poly_eq_lem_914.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (absDef_436 _ _ _ _ e (MatrixLinearNs2072.combinatoricsGraphDef_12 (mvpoly_poly_eq_lem_914.1 m)).matrix_linear_mem_lem_2370 (MatrixLinearNs2072.combinatoricsGraphDef_12 m').matrix_linear_mem_lem_2370 fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := E.MatrixLinearNs1048.finrank_submodule_matrix_exists_lem s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [matrix_eq_lem_1778])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [matrix_eq_lem_484, map_add, Matrix.add_mul, ← matrix_eq_lem_484, ← matrix_eq_lem_484, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [matrix_eq_lem_2100, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := matrix_linear_mem_of_submodule_matrix_lem_34 (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := mvpoly_poly_eq_lem_914.2 (matrix_linear_mem_lem_2380 φ e1); ⟨_, hj _ this, matrix_linear_eq_lem_662 _ this⟩
    rw [a, smul_left_injective F matrix_linear_eq_lem_9940 (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * mvpolyPolyMvpolyDef_106 F ι ∈ coeff_eq_lem_6 D₀.L F := E.MatrixLinearNs1048.matrix_linear_mem_lem_206 fun x => by
    rw [Matrix.mul_assoc, ← matrix_eq_lem_2100, b.2.2.1, matrix_eq_lem_2100, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := matrix_linear_eq_lem_8308 _ c1
  rw [matrix_linear_eq_lem_2360 D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * mvpolyPolyMvpolyDef_106 F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * mvpolyPolyMvpolyDef_106 F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have coreArithmeticDef_2204 : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have artin_galois_eq_lem_10278 : ∀ x, t⁻¹ • H * mvpolyPolyMvpolyDef_106 F (ad D.L ℚ (ι *ᵥ x)) = mvpolyPolyMvpolyDef_106 F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have artin_galois_eq_lem_1364 : ∀ x, (t⁻¹ • H) *ᵥ polynomialRingsDef_1212 F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
  let W : Submodule F (IsPolynomialRingsEqPred490 D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ matrixDef_478 D.L F)
    ((mulLinearMap F).flip G ∘ₗ matrixDef_478 D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨coreArithmeticDef_2204, artin_galois_eq_lem_1364, fun w => artin_galois_exists_lem_598 (W :=
    { carrier := {w | ∃ x, G *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show polynomialRingsDef_1212 F (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => artin_galois_exists_lem_598 (W := W) fun φ => MatrixLinearNs2072.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (polynomialRingsDef_1212 F _) = ad D₀.L F (G *ᵥ polynomialRingsDef_1212 F _) * G
  rw [matrix_eq_lem_2538, (MatrixLinearNs2072.combinatoricsGraphDef_12 m).ad, matrix_eq_lem_2100, ← Matrix.mul_assoc, g2, Matrix.smul_mul, artin_galois_eq_lem_10278, ← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, matrix_linear_eq_zero_lem_1314, submodule_matrix_mem_lem_6 e1, mvpoly_poly_eq_lem_914.1 e1, Matrix.smul_mul, Matrix.mul_assoc, coreArithmeticDef_2204, matrix_eq_lem_2538]
variable {ε : CoreArithmeticNs1920 D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : MatrixLinearNs556 D₀ D ι ω ε G)
include g
theorem MatrixLinearNs556.polynomial_rings_exists_lem (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem MatrixLinearNs556.artinGaloisDef_26 (f) : (f • 1, ω f) ∈ PolynomialRingsNs756 G := matrix_linear_iff_lem_120.2 ((g.o f).trans (by simp))
theorem MatrixLinearNs556.matrix_linear_mem_lem_2370 : matrix_linear_mem_lem_2370 D.L ℚ = polynomial_rings_iff_lem_218 G (matrix_linear_mem_lem_2370 D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (matrix_linear_iff_lem_120 (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← matrix_eq_lem_2538, E.MatrixLinearNs1048.matrix_linear_lt_lem_236])
  have := g.g.mvpoly_poly_eq_lem_4 (artin_galois_le_lem_212 (k i) (k j))
  rw [← matrix_linear_eq_lem_12614, mul_assoc, ← mvpoly_poly_eq_lem_914.1 g.c, ← submodule_matrix_mem_lem_6 g.c, g.polynomial_rings_exists_lem, ← matrix_linear_eq_lem_12614, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [polynomial_rings_iff_lem_218, show mvpolyPolyMvpolyDef_106 F (PureShimura.matrix_linear_mem_lem_2370 D₀.L ℚ) = PureShimura.matrix_linear_mem_lem_2370 D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X)
include b
theorem MatrixLinearNs556.absDef_436 {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ IsMvpolyPolyExistsPred54 D, w * t = t * w) (c₀ : ∀ w ∈ IsMvpolyPolyExistsPred54 D₀, w * t₀ = t₀ * w) :
    (mvpolyPolyMvpolyDef_106 F t₀, t) ∈ PolynomialRingsNs756 G ∧ Commute (mvpolyPolyMvpolyDef_106 F t₀) ε := by
  have k : Commute (mvpolyPolyMvpolyDef_106 F t₀) ε := matrix_linear_mem_of_submodule_matrix_lem_34 (LinearMap.eqLocus (.mulLeft F (mvpolyPolyMvpolyDef_106 F t₀)) (.mulRight F (mvpolyPolyMvpolyDef_106 F t₀))) fun φ =>
    Commute.map (c₀ _ (matrix_linear_mem_lem_2380 φ g.c)).symm (coeff_sum_mem_lem_80 F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨MatrixLinearNs2072.matrix_linear_eq_of_mvpoly_poly_lem_8 b (fun w m => ?_) c (g.g.matrix_exists_lem_128 ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.cen w).1 m
    exact g.g.polynomialRingsDef_124 (g.artinGaloisDef_26 f) h ((Commute.one_left _).smul_left f)
  · rw [e, matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_iff_lem_120.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : IsPolynomialRingsNeZeroPred D₀)
include s₀
theorem MatrixLinearNs556.coreArithmeticDef_96 {c} (m : c ∈ IsMvpolyPolyExistsPred54 D₀) : ∃ f, ι * c = ω f * ι ∧ ε * mvpolyPolyMvpolyDef_106 F c = f • ε := by
  obtain ⟨w, m', e⟩ := MatrixLinearNs2072.matrix_linear_exists_lem_1260 s₀ b m
  obtain ⟨f, rfl⟩ := (g.cen w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← matrix_eq_lem_2100, e, matrix_eq_lem_2100, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem MatrixLinearNs556.submoduleMvpolyPolyDef (s : IsPolynomialRingsNeZeroPred D) : (D₀.n : ℚ) • ε.map (IsSuppCoeffTotDegExistsPred F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.MatrixLinearNs1048.polynomial_rings_dvd_of_mvpoly_poly_lem s₀ (sub_mem
    (Subalgebra.smul_mem _ (mvpoly_poly_eq_lem_914.2 (matrix_linear_mem_lem_2380 _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.coreArithmeticDef_96 b s₀ (mvpoly_poly_eq_lem_914.1 m)
  have t := MatrixLinearNs2072.matrix_sum_eq_zero_lem s₀ s b (A₀ := submoduleMatrixMatrixDef_2 c) (A := submoduleMatrixMatrixDef_2 (ω f)) (by rw [← matrix_eq_lem_2850, ← e, matrix_eq_lem_2850]) fun P p => p.matrix_linear_mem_lem_14 (MatrixLinearNs2072.matrix_linear_eq_lem_3490 ((g.cen _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : CoreArithmeticNs1920 n ℚ), (submoduleMatrixMatrixDef_2 A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.mvpoly_poly_eq_lem_4 (g.artinGaloisDef_26 f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (IsSuppCoeffTotDegExistsPred F), matrix_eq_lem_2338] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end PureShimura.MatrixLinearNs1676.MatrixLinearNs150
