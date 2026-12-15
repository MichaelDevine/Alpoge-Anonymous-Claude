module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open MvPolynomial Finset

namespace MatrixLinearFlowNs

section ArtinGaloisNs1996

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def mvpolyPolySuppDef_50 (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem coeff_eq_of_mvpoly_poly_lem_388 (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (mvpolyPolySuppDef_50 d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [mvpolyPolySuppDef_50, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem matrix_linear_eq_of_mvpoly_poly_lem_68 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    mvpolyPolySuppDef_50 d (p + q) = mvpolyPolySuppDef_50 d p + mvpolyPolySuppDef_50 d q := by
  ext γ; simp [coeff_eq_of_mvpoly_poly_lem_388]

theorem matrix_linear_eq_of_mvpoly_poly_lem_260 (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    mvpolyPolySuppDef_50 d (c • p) = c • mvpolyPolySuppDef_50 d p := by
  ext γ; simp [coeff_eq_of_mvpoly_poly_lem_388]

theorem mvpoly_poly_eq_lem_1578 (d : Derivation k L L) (c : L) :
    mvpolyPolySuppDef_50 d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [coeff_eq_of_mvpoly_poly_lem_388, coeff_C]; split_ifs <;> simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_534 (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    mvpolyPolySuppDef_50 d (C c * p) = C (d c) * p + C c * mvpolyPolySuppDef_50 d p := by
  ext γ; simp [coeff_eq_of_mvpoly_poly_lem_388, coeff_C_mul, Derivation.leibniz]; ring

theorem matrix_linear_eq_of_mvpoly_poly_lem_390 (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    mvpolyPolySuppDef_50 d (X i * p) = X i * mvpolyPolySuppDef_50 d p := by
  classical
  ext γ; simp only [coeff_eq_of_mvpoly_poly_lem_388, coeff_X_mul']; split_ifs <;> simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_116 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    mvpolyPolySuppDef_50 d (p * q) = p * mvpolyPolySuppDef_50 d q + q * mvpolyPolySuppDef_50 d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [matrix_linear_eq_of_mvpoly_poly_lem_534, mvpoly_poly_eq_lem_1578]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, matrix_linear_eq_of_mvpoly_poly_lem_68, matrix_linear_eq_of_mvpoly_poly_lem_68, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, matrix_linear_eq_of_mvpoly_poly_lem_390, h, mul_comm p (X i), matrix_linear_eq_of_mvpoly_poly_lem_390]
    ring

theorem mvpoly_poly_sum_eq_zero_lem_10 (d : Derivation k L L) : mvpolyPolySuppDef_50 d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, mvpoly_poly_eq_lem_1578, Derivation.map_one_eq_zero, C_0]

theorem sum_mem_lem_852 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem sum_mem_lem_10 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • (δ^[mvpolyPolyAbsDef_78.1] p * δ^[mvpolyPolyAbsDef_78.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def mvpolyPolyMvpolyDef_92 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem combinatorics_graph_eq_lem_1560 [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem sum_mem_of_mvpoly_poly_lem_20 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    mvpolyPolyMvpolyDef_92 δ n (p * q) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, mvpolyPolyMvpolyDef_92 δ mvpolyPolyAbsDef_78.1 p * mvpolyPolyMvpolyDef_92 δ mvpolyPolyAbsDef_78.2 q := by
  rw [mvpolyPolyMvpolyDef_92, sum_mem_lem_10, Finset.smul_sum]
  refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  rw [mvpolyPolyMvpolyDef_92, mvpolyPolyMvpolyDef_92, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    combinatorics_graph_eq_lem_1560 (mem_antidiagonal.1 hij)]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_56 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    mvpolyPolyMvpolyDef_92 δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [mvpolyPolyMvpolyDef_92]
  | succ n =>
    rw [mvpolyPolyMvpolyDef_92, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def coreArithmeticDef_2206 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => mvpolyPolyMvpolyDef_92 δ m (C f)
  map_one' := by ext m; simp [matrix_linear_eq_zero_of_mvpoly_poly_lem_56, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, sum_mem_of_mvpoly_poly_lem_20]
  map_zero' := by ext m; simp [mvpolyPolyMvpolyDef_92]
  map_add' f g := by ext m; simp [mvpolyPolyMvpolyDef_92, iterate_map_add]

theorem coeff_eq_of_mvpoly_poly_lem_44 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (coreArithmeticDef_2206 δ f) = mvpolyPolyMvpolyDef_92 δ m (C f) :=
  PowerSeries.coeff_mk m fun m => mvpolyPolyMvpolyDef_92 δ m (C f)

theorem matrix_linear_prop_of_mvpoly_poly_lem_422 (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (mvpolyPolySuppDef_50 d p).IsHomogeneous n := by
  intro γ hγ
  rw [coeff_eq_of_mvpoly_poly_lem_388] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem sum_eq_lem_702 (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem matrix_linear_prop_of_mvpoly_poly_lem_316 {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (matrixDetDef_28 c D).IsHomogeneous (D ^ 2) := by
  rw [matrixDetDef_28, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← sum_eq_lem_702 D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem witt_mem_lem (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem mvpoly_poly_mem_lem_92 {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    matrixDetDef_28 c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [matrixDetDef_28, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def sumDef_252 (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * mvpolyPolySuppDef_50 (d a) p
  map_add' p q := by simp only [matrix_linear_eq_of_mvpoly_poly_lem_68, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [matrix_linear_eq_of_mvpoly_poly_lem_260, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [mvpoly_poly_sum_eq_zero_lem_10]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, matrix_linear_eq_of_mvpoly_poly_lem_116, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem sum_eq_lem_136 (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    sumDef_252 d p = ∑ a, X a * mvpolyPolySuppDef_50 (d a) p := rfl

theorem sum_eq_lem_1540 (d : σ → Derivation k L L) (c : L) :
    sumDef_252 d (C c) = ∑ a, X a * C (d a c) := by
  simp only [sum_eq_lem_136, mvpoly_poly_eq_lem_1578]

theorem mvpoly_poly_eq_zero_lem_202 (d : σ → Derivation k L L) (i : σ) : sumDef_252 d (X i) = 0 := by
  rw [sum_eq_lem_136]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, matrix_linear_eq_of_mvpoly_poly_lem_390, mvpoly_poly_sum_eq_zero_lem_10, mul_zero,
    mul_zero]

theorem matrix_linear_eq_of_mvpoly_poly_lem_406 (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (sumDef_252 d)^[n] (X i * p) = X i * (sumDef_252 d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      mvpoly_poly_eq_zero_lem_202, smul_zero, add_zero, smul_eq_mul]


theorem deriv_prop_lem_30 [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (coreArithmeticDef_2206 (sumDef_252 d) f) =
      ∑ a, PowerSeries.C (X a) * coreArithmeticDef_2206 (sumDef_252 d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, coreArithmeticDef_2206, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [mvpolyPolyMvpolyDef_92, Function.iterate_succ_apply, sum_eq_lem_1540, sum_mem_lem_852]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_406, mvpolyPolyMvpolyDef_92, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem matrix_linear_prop_of_mvpoly_poly_lem_502 (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (sumDef_252 d p).IsHomogeneous (n + 1) := by
  rw [sum_eq_lem_136]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (matrix_linear_prop_of_mvpoly_poly_lem_422 _ hp)

theorem matrix_linear_prop_lem_1110 (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (mvpolyPolyMvpolyDef_92 (sumDef_252 d) n (C f)).IsHomogeneous n := by
  have h : ((sumDef_252 d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact matrix_linear_prop_of_mvpoly_poly_lem_502 d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem mvpoly_poly_mem_lem_300 (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    mvpolyPolyMvpolyDef_92 (sumDef_252 d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (sumDef_252 d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', sum_eq_lem_136]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [witt_mem_lem]
      intro γ
      rw [coeff_eq_of_mvpoly_poly_lem_388]
      exact hd a _ ((witt_mem_lem F _).1 ih γ)
  rw [mvpolyPolyMvpolyDef_92, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end ArtinGaloisNs1996


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι))

theorem matrix_linear_mem_lem_1230 (j : 𝓑.WittSubspaceNs16) (f : K) : P.x (.inl j) f ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem matrix_linear_mem_lem_1476 (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) : d y ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem matrix_linear_mem_lem_2504 (i : 𝓑.WittSubspaceNs16 ⊕ ι) {y : P.L} (hy : y ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) :
    P.pd i y ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) := by
  refine matrix_linear_mem_lem_1476 P _ (fun j f => ?_) hy
  rw [P.prop_fld_2364]
  split_ifs with h
  · subst h; exact matrix_linear_mem_lem_1230 P j _
  · exact zero_mem _

theorem matrix_mem_lem_32 (a j : 𝓑.WittSubspaceNs16) :
    (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) := by
  let M : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 (P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨suppCoeffDef P (.inl j) b, matrix_linear_mem_lem_1230 P j _⟩
  have hM : (Matrix.of fun j b => suppCoeffDef P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem matrix_linear_mem_lem_2822 (a : 𝓑.WittSubspaceNs16) {y : P.L} (hy : y ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) :
    cont_has_deriv_mem_of_compact_lem P a y ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) := by
  simp only [cont_has_deriv_mem_of_compact_lem, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (matrix_mem_lem_32 P a j) (matrix_linear_mem_lem_2504 P _ hy)

theorem matrix_linear_mem_lem_2140 (e : ℕ) : deriv_eq_lem_12 P e ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (matrix_linear_mem_lem_1230 P j _)

end Flow

end MatrixLinearFlowNs

open MatrixLinearFlowNs in
theorem matrix_linear_mem_lem_2068 : MatrixLinearFlowNs := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨coreArithmeticDef_2206 (sumDef_252 (cont_has_deriv_mem_of_compact_lem P)), fun f m => coeff_eq_of_mvpoly_poly_lem_44 _ f m,
    fun f => deriv_prop_lem_30 (cont_has_deriv_mem_of_compact_lem P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact matrix_linear_prop_of_mvpoly_poly_lem_316 (fun m => matrix_linear_prop_lem_1110 (cont_has_deriv_mem_of_compact_lem P) _ m) D
  · have hf : deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0 ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl) := div_mem (matrix_linear_mem_lem_2140 P e) (matrix_linear_mem_lem_2140 P 0)
    exact (witt_mem_lem _ _).1
      (mvpoly_poly_mem_lem_92 _ (fun m => mvpoly_poly_mem_lem_300 _ (cont_has_deriv_mem_of_compact_lem P) (fun a _ hy => matrix_linear_mem_lem_2822 P a hy) hf m) D) β

end Corollaries.Curves
