import Proofs.ComplexAnalytic.AAbsSumNe
import Proofs.MatrixLinear.ComplexAnalyticNs6MatrixLinearIff
import Proofs.CoreArithmetic.ComplexAnalyticNs6CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.MatrixLinearNs812NormExists136
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix PureShimura PureShimura.L
open MatrixLinearNs2372 (artinGaloisDef_1040)
open MatrixLinearNs2372.MatrixLinearNs1428 (IsSubmoduleMatrixMemPred IsAbelianHeightsExistsPred94)
open OptimalSubvarieties.MatrixLinearNs1428 (card_iff_lem_18)
open PureShimura.ComplexAnalyticNs6 (WittSubspaceNs134 AnalyticMvpolyPolyStruct complexAnalyticDef_136)
open PureShimura.ComplexAnalyticNs6.CoreArithmeticNs2580 (combinatorics_graph_eq_lem_1122 injDef_100 matrix_linear_eq_lem_502 matrix_eq_lem_370)

section
variable {p : Type} [Fintype p] [DecidableEq p]
theorem matrix_sum_eq_lem_134 {R : Type} [CommRing R] (A b A' : Matrix p p R) (i k : p) : (A * b * A') i k = ∑ l, ∑ m, b l m * (A i l * A' m k) := by
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem matrix_sum_eq_lem_152 {R : Type} [CommRing R] (A A' : Matrix p p R) (i l m k : p) : (A * single l m (1 : R) * A') i k = A i l * A' m k := by
  simp [matrix_sum_eq_lem_134, single_apply, ite_and]
theorem matrix_sum_eq_lem_120 {ι : Type} [Fintype ι] (c : ι → ℂ) (A A' : ι → Matrix p p ℂ) (b : Matrix p p ℂ) (i k : p) :
    (∑ t, c t • (A t * b * A' t - b)) i k =
      ∑ l, ∑ m, b l m * ∑ t, c t * (A t i l * A' t m k - (1 : Matrix p p ℂ) i l * (1 : Matrix p p ℂ) m k) := by
  have e := matrix_sum_eq_lem_134 1 b 1 i k
  rw [mul_one, one_mul] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, matrix_sum_eq_lem_134, smul_eq_mul]
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
def matrixMatrixDef_106 (A : Matrix p p ℤ) : Matrix p p ℚ := A.map Int.cast

theorem matrix_linear_prop_of_matrix_lem (E : PolynomialRingsNs280) {ι : Type} [Group ι] (Γ : Subgroup ι) (ρ : ι →* Matrix p p ℤ) (r : IsPolynomialRingsEqPred490 E.n ℚ →ₗ[ℚ] Matrix p p ℚ)
    (K : IsPolynomialRingsEqPred490 E.n ℝ → Matrix p p ℝ) (abelianHeightsDef_526 : Function.Injective r) (r1 : ∀ x y, r (ad E.L ℚ x *ᵥ y) = r x * r y - r y * r x)
    (r2 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y, f.mapMatrix (K y) = r (f ∘ y)) {B : Set (IsPolynomialRingsEqPred490 E.n ℝ)} (h1 : B ⊆ E.X)
    (h2 : ∀ γ ∈ Γ, ∀ y ∈ B, ∃ y' ∈ B, K y' = card_iff_lem_18 (ρ γ) * K y * card_iff_lem_18 (ρ γ⁻¹))
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, i ∈ Γ) ∧ ∀ b,
      (K y - K y') * b - b * (K y - K y') = ∑ i ∈ s, c i • (card_iff_lem_18 (ρ i) * b * card_iff_lem_18 (ρ i⁻¹) - b)) :
    ∃ U, (∀ y ∈ B, E.ArtinGaloisNs1668 U y ∧ B ⊆ E.submoduleAbsDef U y) ∧ ∀ x ∈ U, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → ι), (∀ i, γ i ∈ Γ) ∧ ∀ i l m k,
      ∑ t, c t * (ρ (γ t) i l * ρ (γ t)⁻¹ m k - ρ 1 i l * ρ 1 m k) = r x i l * ρ 1 m k - ρ 1 i l * r x m k := by
  let val_lt_lem_128 : ι → Module.End ℚ (Matrix p p ℚ) := fun γ => LinearMap.mulLeftRight ℚ (matrixMatrixDef_106 (ρ γ), matrixMatrixDef_106 (ρ γ⁻¹))
  let T : IsPolynomialRingsEqPred490 E.n ℚ →ₗ[ℚ] Module.End ℚ (Matrix p p ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ r
  have hT : ∀ x b, T x b = r x * b - b * r x := fun _ _ => rfl
  have hc : ∀ γ b, (val_lt_lem_128 γ - 1) b = matrixMatrixDef_106 (ρ γ) * b * matrixMatrixDef_106 (ρ γ⁻¹) - b := fun _ _ => rfl
  have mu : ∀ A A' : Matrix p p ℤ, matrixMatrixDef_106 (A * A') = matrixMatrixDef_106 A * matrixMatrixDef_106 A' := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have c1 : ∀ γ δ, val_lt_lem_128 (γ * δ) = val_lt_lem_128 γ * val_lt_lem_128 δ := fun γ δ => LinearMap.ext fun b => by
    show matrixMatrixDef_106 (ρ (γ * δ)) * b * matrixMatrixDef_106 (ρ (γ * δ)⁻¹) = matrixMatrixDef_106 (ρ γ) * (matrixMatrixDef_106 (ρ δ) * b * matrixMatrixDef_106 (ρ δ⁻¹)) * matrixMatrixDef_106 (ρ γ⁻¹)
    simp only [_root_.mul_inv_rev, map_mul, mu, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => val_lt_lem_128 γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, val_lt_lem_128 γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ (mul_mem hγ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show val_lt_lem_128 γ * val_lt_lem_128 δ - 1 - (val_lt_lem_128 γ - 1) - (val_lt_lem_128 δ - 1) = (val_lt_lem_128 γ - 1) * (val_lt_lem_128 δ - 1) by noncomm_ring] at this
    exact this
  let q : Matrix p p ℚ →+* Matrix p p ℝ := (Rat.castHom ℝ).mapMatrix
  have q0 : ∀ A, card_iff_lem_18 A = q (matrixMatrixDef_106 A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  have witt_subspace_eq_lem_336 : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (q A * M) = A * f.mapMatrix M := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => combinatorics_graph_eq_lem_1122 f (M j k) (A i j))
  have core_arithmetic_exists_lem_182 : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (M * q A) = f.mapMatrix M * A := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => (congrArg f (mul_comm _ _)).trans
      ((combinatorics_graph_eq_lem_1122 f (M i j) (A j k)).trans (mul_comm _ _)))
  have matrix_linear_ne_zero_lem_334 : ∀ (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) A, f.mapMatrix (t • q A) = f t • A := fun f t A =>
    Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((combinatorics_graph_eq_lem_1122 f t _).trans (mul_comm _ _))
  have core_arithmetic_exists_lem_1208 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y y', r (f ∘ (y - y')) = r (f ∘ y) - r (f ∘ y') := fun f y y' =>
    (congrArg r (funext fun i => map_sub f _ _)).trans (map_sub r _ _)
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ (y - y') ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h3 y hy y' hy'
    have : T (f ∘ (y - y')) = ∑ i ∈ s, f (c i) • (val_lt_lem_128 i - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (polynomial_rings_eq_lem_4406 (q b))
      simp only [q0, ← map_mul, ← map_sub q, map_sub f.mapMatrix, map_sum, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, r2] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, core_arithmetic_exists_lem_1208, e]
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (mvpoly_poly_eq_lem_1986 i hi))
  refine ⟨𝒜.comap T, fun y hy => ⟨⟨h1 hy, fun x hx x' hx' => ?_, fun x hx => matrix_linear_iff_lem_1258.2 fun f => ?_⟩,
    fun y' h => ⟨h1 h, matrix_linear_iff_lem_1258.2 (v1 _ h _ hy)⟩⟩, fun x hx => ?_⟩
  · rw [Submodule.mem_comap, show T (ad E.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, r1]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx))
  · rw [submodule_mem_lem_92, matrix_eq_lem_1910]
    obtain ⟨w, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨y', c2, matrix_linear_eq_lem_12938⟩ := h2 γ hγ y hy
      refine ⟨_, v1 _ c2 y hy f, ?_⟩
      rw [core_arithmetic_exists_lem_1208, ← r2 f y', matrix_linear_eq_lem_12938, q0, q0, core_arithmetic_exists_lem_182, witt_subspace_eq_lem_336, r2]
      rfl)) : 𝒜 ≤ ((𝒜.comap T).map r).comap (LinearMap.applyₗ (r (f ∘ y)))) hx
    exact neg_mem (abelianHeightsDef_526 (polynomial_rings_eq_lem_4406.trans ((hT x _).trans (r1 x _).symm)) ▸ mvpoly_poly_eq_lem_1986)
  · obtain ⟨n, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le hx)
    choose γ g1 g2 using fun i => (t i).2
    refine ⟨n, fun i => c i, γ, g1, fun i l m k => ?_⟩
    have o : matrixMatrixDef_106 (ρ 1) = 1 := (congrArg matrixMatrixDef_106 (map_one ρ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one)
    have e : ∑ t, c t • (matrixMatrixDef_106 (ρ (γ t)) * single l m 1 * matrixMatrixDef_106 (ρ (γ t)⁻¹) - matrixMatrixDef_106 (ρ 1) * single l m 1 * matrixMatrixDef_106 (ρ 1)) =
        r x * single l m 1 * matrixMatrixDef_106 (ρ 1) - matrixMatrixDef_106 (ρ 1) * single l m 1 * r x := by
      rw [o, mul_one, mul_one, one_mul, ← hT, ← ht, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl
    have e' := congrArg (fun M => ((M i k : ℚ) : ℂ)) e
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, matrix_sum_eq_lem_152, smul_eq_mul, matrixMatrixDef_106, map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast] using e'
end

theorem log_card_sum_le_lem {D : PolynomialRingsNs280} {k : MatrixLinearNs1520 D.n} (e : D.deriv_sum_eq_of_coeff_lem k = k) (H : ℕ → Submodule ℂ (CoreArithmeticNs1920 D.n ℂ))
    (h : ∀ a ∈ k, ∀ s, ∀ b ∈ H s, injDef_100 ℂ (ad D.L ℚ a) * b - b * injDef_100 ℂ (ad D.L ℚ a) ∈ H (s + 1)) (m : ℕ) :
    ∀ a ∈ k, ∀ s, ∀ b ∈ H s, injDef_100 ℂ (ad D.L ℚ a) * b - b * injDef_100 ℂ (ad D.L ℚ a) ∈ H (s + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a ha s b hb
    induction e.ge ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h1, a', h2, rfl⟩ := hx
      have := sub_mem (h a h1 _ _ (ih a' h2 s b hb)) (Nat.add_right_comm _ 1 m ▸ ih a' h2 _ _ (h a h1 s b hb))
      rw [matrix_linear_eq_lem_4996, map_sub, map_mul, map_mul]
      convert this using 1
      noncomm_ring
    | zero => rw [sum_eq_zero_lem_176, map_zero, zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y hx hy a a' => rw [matrix_linear_eq_lem_7480, map_add, add_mul, mul_add, add_sub_add_comm]; exact add_mem (a (e.le hx)) (a' (e.le hy))
    | smul t x hx a => rw [matrix_linear_eq_zero_lem_1314, matrix_eq_lem_370, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (a (e.le hx))

variable {g r : ℕ}
def wt : artinGaloisDef_1040 (g + r) → ℕ := Sum.elim (Fin.addCases (fun _ => 1) fun _ => 0) (Fin.addCases (fun _ => 1) fun _ => 2)
theorem abs_eq_zero_lem_396 (i : artinGaloisDef_1040 (g + r)) : (∃ i', i = Sum.map (Fin.castAdd r) (Fin.castAdd r) i' ∧ wt i = 1) ∨
    (wt i = 0 ∧ ∀ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r), OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ l, γ.1 l i = (1 : MatrixLinearNs2372.AbelianHeightsNs14 _ ℤ) l i) ∨
      wt i = 2 ∧ ∀ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r), OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ l, γ.1 i l = (1 : MatrixLinearNs2372.AbelianHeightsNs14 _ ℤ) i l := by
  rcases i with i | i <;> induction i using Fin.addCases with
  | left i => first | exact .inl ⟨.inl i, rfl, by simp [wt]⟩ | exact .inl ⟨.inr i, rfl, by simp [wt]⟩
  | right i => first
    | exact .inr (.inl ⟨by simp [wt], fun γ h l => by simpa [OptimalSubvarieties.low, one_apply, Pi.single_apply] using congrFun (h i) l⟩)
    | refine .inr (.inr ⟨by simp [wt], fun γ h l => ?_⟩)
      have := congrArg (OptimalSubvarieties.low ℤ g i ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
      have e : OptimalSubvarieties.low ℤ g i ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g i)) 1 := by
        ext (k | k) <;> simp [OptimalSubvarieties.low, J, one_apply, Pi.single_apply, eq_comm]
      simp only [← vecMul_vecMul, vecMul_transpose, h i, e, neg_vecMul, neg_inj] at this
      simpa [one_apply, Pi.single_apply, eq_comm] using congrFun this l
theorem matrix_linear_eq_of_matrix_lem_1266 (n : Type) {i l : artinGaloisDef_1040 (g + r)} (h : wt l ≤ wt i) : ∃ (e : ℤ) (P Q : (artinGaloisDef_1040 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧
    (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧ ∀ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r), OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ δ,
      γ.1 i l = e * fromBlocks (fromBlocks (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1) 0 0 δ) 0 0 1 P Q := by
  have k : (∀ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r), OptimalSubvarieties.MatrixLinearNs1276 γ → γ.1 i l = (1 : MatrixLinearNs2372.AbelianHeightsNs14 _ ℤ) i l) → _ := fun k => (⟨(1 : MatrixLinearNs2372.AbelianHeightsNs14 _ ℤ) i l, .inr (), .inr (),
    fun h => one_apply_ne fun e => h.ne' (congrArg wt e), fun _ => rfl, fun γ a _ => (k γ a).trans (mul_one _).symm⟩ :
    ∃ (e : ℤ) (P Q : (artinGaloisDef_1040 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧ (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧
      ∀ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r), OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ δ, γ.1 i l = e * fromBlocks (fromBlocks (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1) 0 0 δ) 0 0 1 P Q)
  rcases abs_eq_zero_lem_396 i with ⟨i, rfl, a⟩ | a | a
  · rcases abs_eq_zero_lem_396 l with ⟨l, rfl, b⟩ | b | b
    exacts [⟨1, .inl (.inl i), .inl (.inl l), by omega, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩, k (b.2 · · _), by omega]
  · rcases abs_eq_zero_lem_396 l with ⟨l, rfl, b⟩ | b | b
    exacts [by omega, k (b.2 · · _), by omega]
  · exact k (a.2 · · _)

def low {n : Type} (𝔥 : Submodule ℂ (Matrix (artinGaloisDef_1040 (g + r) ⊕ n) (artinGaloisDef_1040 (g + r) ⊕ n) ℂ)) (s : ℕ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {b | ∃ b₁, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) ∧ fromBlocks b₁ 0 0 b ∈ 𝔥}
  zero_mem' := ⟨0, fun _ _ _ => rfl, by rw [fromBlocks_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', m'⟩ => ⟨a + b, fun i k e => by rw [Matrix.add_apply, h i k e, h' i k e, add_zero],
    by simpa only [fromBlocks_add, add_zero] using add_mem m m'⟩
  smul_mem' := fun t _ ⟨a, h, m⟩ => ⟨t • a, fun i k e => by rw [Matrix.smul_apply, h i k e, smul_zero],
    by simpa only [fromBlocks_smul, smul_zero] using 𝔥.smul_mem t m⟩
theorem core_arithmetic_le_lem_4040 (i : artinGaloisDef_1040 (g + r)) : wt i ≤ 2 := by rcases abs_eq_zero_lem_396 i with ⟨_, -, a⟩ | a | a <;> omega
variable {B : CoreArithmeticNs3622 g}
def prod_eq_lem_152 (b : Fin B.CoreArithmeticNs3580.n → MatrixLinearNs2372.AbelianHeightsNs14 g ℤ) (F : Type) [CommRing F] :
    IsPolynomialRingsEqPred490 B.E.n F →ₗ[F] Matrix ((artinGaloisDef_1040 g ⊕ Fin B.D.n) ⊕ Unit) ((artinGaloisDef_1040 g ⊕ Fin B.D.n) ⊕ Unit) F := Fintype.linearCombination F fun i =>
  (fromBlocks (Sum.elim (fun i => fromBlocks (b i) 0 0 0) (fun i => fromBlocks 0 0 0 (B.D.L.c i)) (B.e.symm i)) 0 0 0).map Int.cast
theorem matrix_linear_eq_lem_12296 (b : Fin B.CoreArithmeticNs3580.n → MatrixLinearNs2372.AbelianHeightsNs14 g ℤ) (F : Type) [CommRing F] (x x') :
    prod_eq_lem_152 b F (MatrixLinearNs806.card_abs_prod_le_lem B.e x x') = fromBlocks (fromBlocks (MatrixLinearNs806.MatrixLinearNs812.core_arithmetic_le_lem_14 F b x) 0 0 (ad B.D.L F x')) 0 0 0 := by
  rw [prod_eq_lem_152, Fintype.linearCombination_apply, ← B.e.sum_comp, MatrixLinearNs806.MatrixLinearNs812.witt_subspace_eq_lem_3044, ad]
  ext ((i | i) | i) ((k | k) | k) <;> simp [Matrix.sum_apply, MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_eq_lem_8066, MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_1056]

theorem matrix_linear_mem_of_mvpoly_poly_lem_126 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) {L M : ℕ} (G : PolynomialRingsNs1390 B r L M) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (WittSubspaceNs134 G.polynomial_rings_eq_lem_2166 d e)} {Γ} {𝔥 : Submodule ℂ (ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 ℂ)} (polynomial_rings_iff_lem_290 : AnalyticMvpolyPolyStruct h S Γ) (cn : IsConnected S) (lie : IsSubmoduleMatrixMemPred 𝔥)
    (polynomial_rings_eq_lem_5700 : ∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)) (core_arithmetic_eq_lem_17920 : ∀ b ∈ 𝔥, ∃ b₁ b₂, b = fromBlocks b₁ 0 0 b₂) :
    ∃ U : MatrixLinearNs1520 B.E.n, (∀ p ∈ S, B.E.ArtinGaloisNs1668 U (B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 p.2.1)) ∧ ∀ q ∈ S, B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 q.2.1) ∈ B.E.submoduleAbsDef U (B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 p.2.1))) ∧
      ∀ k : MatrixLinearNs1520 B.D.n, B.D.deriv_sum_eq_of_coeff_lem k = k → (∀ a ∈ k, MatrixLinearNs806.card_abs_prod_le_lem B.e 0 a ∈ U) → ∀ z ∈ matrixLinearDef_666 k, fromBlocks 0 0 0 (ad B.D.L ℂ (mvpoly_poly_eq_lem_10 z)) ∈ 𝔥 := by
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := complex_analytic_mem_lem_58 a x j G
  obtain ⟨b, -, finrankDef_12⟩ := MatrixLinearNs806.MatrixLinearNs812.matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  have core_arithmetic_eq_lem_17984 : ∀ p ∈ S, p.2.1 ∈ G.polynomial_rings_eq_lem_2166.X := fun p hp => (polynomial_rings_iff_lem_290.mem p hp).2 1 (one_mem _)
  have eK : ∀ p ∈ S, prod_eq_lem_152 b ℝ (B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 p.2.1)) = (2 : ℝ)⁻¹ • R.K p.2.1 := fun p hp => by
    rw [r2, CoreArithmeticNs3622.IsMatrixLinearLePred, matrix_linear_eq_lem_12296, finrankDef_12.artinGaloisDef_132 (OptimalSubvarieties.tau_2 (G.IsConvexMeasureExistsPred2 p.2.1).1) (core_arithmetic_eq_lem_17984 p hp).1.2]
    simp only [fromBlocks_smul, smul_zero, inv_smul_smul₀ (two_ne_zero' ℝ)]
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_prop_of_matrix_lem B.E Γ R.ρ (prod_eq_lem_152 b ℚ) (prod_eq_lem_152 b ℝ) (B := (fun p => B.IsMatrixLinearLePred (G.IsConvexMeasureExistsPred2 p.2.1)) '' S) (fun y y' e => by
      obtain ⟨y₁, y₂, rfl⟩ := MatrixLinearNs806.CoreArithmeticNs170.abs_exists_lem_418 B.e y
      obtain ⟨h_step_hyp_13088, y₂', rfl⟩ := MatrixLinearNs806.CoreArithmeticNs170.abs_exists_lem_418 B.e y'
      simp only [matrix_linear_eq_lem_12296, fromBlocks_inj] at e
      rw [finrankDef_12.lin_indep_inj_eq_lem_2 e.1.1, matrix_inj_exists_lem B.D.mem e.1.2.2.2]) (fun y y' => by
      obtain ⟨y₁, y₂, rfl⟩ := MatrixLinearNs806.CoreArithmeticNs170.abs_exists_lem_418 B.e y
      obtain ⟨h_step_hyp_13088, y₂', rfl⟩ := MatrixLinearNs806.CoreArithmeticNs170.abs_exists_lem_418 B.e y'
      simp only [B.card_prod_le_lem_40.1, MatrixLinearNs806.CoreArithmeticNs170.abs_eq_lem_874, matrix_linear_eq_lem_12296, sum_mem_lem_1478, finrankDef_12.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_4996, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
        add_zero, mul_zero])
    (fun f y => by
      have : ∀ (t : ℝ) (n : ℤ), f (t * n) = f t * n := fun t n => by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [prod_eq_lem_152, prod_eq_lem_152, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.ext fun l m => this _ _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (B.card_prod_le_lem_40.2.1 _ _).2 ⟨finrankDef_12.bij.1 (core_arithmetic_eq_lem_17984 p hp).1.2, (G.c.bij.1 _ (core_arithmetic_eq_lem_17984 p hp).2).1⟩)
    (fun γ hγ => Set.forall_mem_image.2 fun p hp => ⟨_, ⟨_, polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ hγ p hp, rfl⟩, by
      rw [eK _ (polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ hγ p hp), eK p hp, mul_smul_comm, smul_mul_assoc, ← matrix_linear_le_lem_238 γ _ (core_arithmetic_eq_lem_17984 p hp)]
      rfl⟩) (Set.forall_mem_image.2 fun p hp => Set.forall_mem_image.2 fun q hq => by
      obtain ⟨s, t, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ComplexAnalyticNs6.matrix_exists_lem_48 ComplexAnalyticNs6.core_arithmetic_eq_lem_1660 ComplexAnalyticNs6.core_arithmetic_eq_lem_21460 (ComplexAnalyticNs6.sum_eq_lem_20 ComplexAnalyticNs6.core_arithmetic_eq_lem_1660 ComplexAnalyticNs6.core_arithmetic_eq_lem_12006 ComplexAnalyticNs6.core_arithmetic_eq_lem_25622 ComplexAnalyticNs6.core_arithmetic_eq_lem_24260 ComplexAnalyticNs6.core_arithmetic_eq_lem_6552) _ d e h S Γ polynomial_rings_iff_lem_290 cn _ R p hp q hq
      refine ⟨s, fun i => 2⁻¹ * t i, mvpoly_poly_eq_lem_1986, fun b => ?_⟩
      simp only [eK p hp, eK q hq, ← smul_sub, smul_mul_assoc, mul_smul_comm, polynomial_rings_eq_lem_4406, Finset.smul_sum, smul_smul])
  refine ⟨U, fun p hp => ⟨(u1 _ ⟨p, hp, rfl⟩).1, fun q hq => (u1 _ ⟨p, hp, rfl⟩).2 ⟨q, hq, rfl⟩⟩, fun k pf hk => ?_⟩
  have step : ∀ y ∈ k, ∀ s b₁ b₂, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) →
      (∀ a ∈ 𝔥, a * fromBlocks b₁ 0 0 b₂ - fromBlocks b₁ 0 0 b₂ * a ∈ 𝔥) →
      injDef_100 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * injDef_100 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 (s + 1) := fun y hy s b₁ b₂ lo norm_sum_eq_lem_28 => by
    obtain ⟨n, c, γ, g1, g2⟩ := core_arithmetic_eq_lem_20322 _ (hk y hy)
    simp only [matrix_linear_eq_lem_12296, map_zero, r1] at g2
    refine ⟨∑ t, c t • (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ (γ t).1.1 * b₁ * MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ (γ t)⁻¹.1.1 - b₁), fun i k e => ?_, ?_⟩
    · rw [matrix_sum_eq_lem_120]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
      have n1 := mt (lo l m) n0
      have o : (1 : MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℂ) = MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ (1 : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166).1.1 := (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
      have P : ∀ δ : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166, OptimalSubvarieties.MatrixLinearNs1276 δ.1.1 := fun δ => OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l δ.1.2
      simp only [o, MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30, map_apply]
      by_cases c1 : wt l < wt i
      · obtain ⟨e, _, _, d1, -, d2⟩ := matrix_linear_eq_of_matrix_lem_1266 Unit c1.le
        simp only [d2 _ (P _) 0, d1 c1, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      by_cases c2 : wt k < wt m
      · obtain ⟨e, _, _, d1, -, d2⟩ := matrix_linear_eq_of_matrix_lem_1266 Unit c2.le
        simp only [d2 _ (P _) 0, d1 c2, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      obtain ⟨e₁, P₁, Q₁, -, d1, d2⟩ := matrix_linear_eq_of_matrix_lem_1266 (Fin B.D.n) (show wt l ≤ wt i by omega)
      obtain ⟨e₂, P₂, Q₂, -, d3, core_arithmetic_le_lem_3474⟩ := matrix_linear_eq_of_matrix_lem_1266 (Fin B.D.n) (show wt k ≤ wt m by omega)
      have := congrArg ((e₁ * e₂ : ℂ) * ·) (g2 P₁ Q₁ P₂ Q₂)
      simp only [d1, d3, Rat.cast_zero, zero_mul, mul_zero, sub_zero, Finset.mul_sum] at this
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [d2 _ (P _) (γ t).2.1.1, core_arithmetic_le_lem_3474 _ (P _) (γ t)⁻¹.2.1.1, d2 _ (P 1) (1 : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166).2.1.1, core_arithmetic_le_lem_3474 _ (P 1) (1 : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166).2.1.1]
      simp only [Int.cast_mul]
      ring
    · have : injDef_100 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * injDef_100 ℂ (ad B.D.L ℚ y) = ∑ t, c t • (artinGaloisDef_1108 ℂ (γ t).2.1 * b₂ * artinGaloisDef_1108 ℂ (γ t)⁻¹.2.1 - b₂) := by
        ext i k
        rw [matrix_sum_eq_lem_120, ← mul_one (_ * b₂), ← one_mul (b₂ * _), ← mul_assoc 1, Matrix.sub_apply, matrix_sum_eq_lem_134, matrix_sum_eq_lem_134, ← matrix_eq_lem_1670]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => congrArg _
          (g2 (.inl (.inr i)) (.inl (.inr l)) (.inl (.inr m)) (.inl (.inr k))).symm
      convert sum_mem fun t (_ : t ∈ Finset.univ) => 𝔥.smul_mem (c t) (polynomial_rings_eq_lem_5700 _ (g1 t) 𝔥 _ lie norm_sum_eq_lem_28)
      have s : ∀ δ : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166, complexAnalyticDef_136 ℂ δ (fromBlocks b₁ 0 0 b₂) = fromBlocks (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ δ.1.1 * b₁ * MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 ℂ δ⁻¹.1.1) 0 0
          (artinGaloisDef_1108 ℂ δ.2.1 * b₂ * artinGaloisDef_1108 ℂ δ⁻¹.2.1) := fun δ => by
        rw [complexAnalyticDef_136, polynomial_rings_eq_lem_5412, polynomial_rings_eq_lem_5412, sum_mem_lem_1478, sum_mem_lem_1478, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Int.cast_mul, ← Units.val_mul,
          ← map_mul, ← Prod.fst_mul, inv_mul_cancel, Prod.fst_one, map_one, Units.val_one, Int.cast_one, one_smul]
      simp only [this, s]
      ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
  have out : ∀ b ∈ low 𝔥 5, fromBlocks 0 0 0 b ∈ 𝔥 := fun b ⟨b₁, h1, h2⟩ =>
    (Matrix.ext fun i k => h1 i k (by have := core_arithmetic_le_lem_4040 k; omega) : b₁ = 0) ▸ h2
  have a2 : ∀ y ∈ B.D.deriv_sum_eq_of_coeff_lem k, injDef_100 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 5 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hy
      rw [matrix_linear_eq_lem_4996, map_sub, map_mul, map_mul]
      refine step y hy 4 0 _ (fun _ _ _ => rfl) fun t ht => ?_
      obtain ⟨t₁, t₂, rfl⟩ := core_arithmetic_eq_lem_17920 t ht
      have := out _ (neg_mem (log_card_sum_le_lem pf (low 𝔥) (fun y hy s b ⟨b₁, h1, h2⟩ => step y hy s b₁ b h1 fun t ht => lie t ht _ h2) 4 y' hy' 0 t₂
        ⟨t₁, fun i k e => by have := core_arithmetic_le_lem_4040 i; omega, ht⟩))
      rwa [sum_mem_lem_1478, sum_mem_lem_1478, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_zero, zero_mul, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, ← sub_eq_add_neg, ← neg_sub]
    | zero => rw [sum_eq_zero_lem_176, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [matrix_linear_eq_lem_7480, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [matrix_linear_eq_zero_lem_1314, matrix_eq_lem_370]; exact Submodule.smul_mem _ _ ha
  refine fun z hz => out _ ?_
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y) = fun i => (y i : ℂ) from funext fun _ => Complex.ofReal_ratCast _, ← matrix_linear_eq_lem_502]
    exact a2 y (pf.ge hy)
  | zero => rw [show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 B.D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, sum_eq_zero_lem_176]; exact zero_mem _
  | add a b _ _ ha hb => rw [show mvpoly_poly_eq_lem_10 (a + b) = mvpoly_poly_eq_lem_10 a + mvpoly_poly_eq_lem_10 b from funext fun _ => Complex.ofReal_add _ _, matrix_linear_eq_lem_7480]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show mvpoly_poly_eq_lem_10 (t • a) = (t : ℂ) • mvpoly_poly_eq_lem_10 a from funext fun _ => Complex.ofReal_mul _ _, matrix_linear_eq_zero_lem_1314]; exact Submodule.smul_mem _ _ ha
end MixedShimura.A
