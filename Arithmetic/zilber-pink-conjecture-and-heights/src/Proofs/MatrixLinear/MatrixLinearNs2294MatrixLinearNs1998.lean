import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearExists
import Proofs.ArtinGalois.ALinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714 CoreArithmeticNs654)
variable {n N l l₀ : ℕ}

section
variable {L : MatrixMatrixSumStruct n} {π : CoreArithmeticNs1920 n ℂ} {x : IsPolynomialRingsEqPred490 n ℂ}
def MatrixLinearNs1998 (L : MatrixMatrixSumStruct n) (π : CoreArithmeticNs1920 n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def PolynomialRingsNs1070 (L : MatrixMatrixSumStruct n) (W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem MatrixLinearNs1998.r (h : MatrixLinearNs1998 L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem MatrixLinearNs1998.mvpoly_poly_le_of_submodule_lem (h : MatrixLinearNs1998 L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [det_sum_eq_of_matrix_lem x, mulVec_neg, h.r, ← det_sum_eq_of_matrix_lem]
variable (k : (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0)
include k
theorem surj_iff_lem_2 (h : ∀ z, z ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem tendsto_norm_eq_lem_4 (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := surj_iff_lem_2 k fun z => (matrix_linear_eq_lem_12614 _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem MatrixLinearNs1998.mvpoly_poly_eq_lem_20 (h : MatrixLinearNs1998 L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (tendsto_norm_eq_lem_4 k fun z y => by
  rw [← h.mvpoly_poly_le_of_submodule_lem x y, ← h.r, ← h.r, ← h.mvpoly_poly_le_of_submodule_lem, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem matrix_linear_iff_of_submodule_lem_24 {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (w : PolynomialRingsNs1070 L W) : ∃ π, MatrixLinearNs1998 L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (matrix_linear_mem_lem_2370 L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have polynomial_rings_le_lem_1078 : PolynomialRingsNs1070 L ((toBilin' (matrix_linear_mem_lem_2370 L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [artin_galois_eq_lem_5694, ← neg_eq_zero, ← matrix_eq_lem_1636]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (matrix_linear_mem_lem_2370 L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', matrix_linear_eq_lem_2948, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => tendsto_norm_eq_lem_4 k fun z y => surj_iff_lem_2 k fun v => by
      rw [det_sum_eq_of_matrix_lem x, mulVec_neg, dotProduct_neg, artin_galois_eq_lem_5694, ← matrix_eq_lem_1636, ← artin_galois_eq_lem_5694, det_sum_eq_of_matrix_lem _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (det_sum_eq_of_matrix_lem x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (matrix_linear_mem_lem_2370 L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : MatrixLinearNs1998 L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (polynomial_rings_le_lem_1078 _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => tendsto_norm_eq_lem_4 k fun z v => ?_⟩
  rw [← d.mvpoly_poly_le_of_submodule_lem, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : ArtinGaloisNs1828 N l} {H₀ : ArtinGaloisNs1828 n l₀} {x x' : IsPolynomialRingsEqPred490 N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev artin_galois_le_lem_2990 (i : Fin N) : IsPolynomialRingsEqPred490 N ℂ := Pi.single i 1
abbrev IsMatrixLinearExistsPred476 (H : ArtinGaloisNs1828 N l) := submoduleDef_222 H ℂ {0}
def polynomial_rings_exists_lem_10 (H : ArtinGaloisNs1828 N l) (i : Fin N) : IsPolynomialRingsEqPred490 N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (matrixDef_478 H.L ℂ)
def MatrixLinearNs44 (H : ArtinGaloisNs1828 N l) (ν : Fin l → ℤ) (h : IsPolynomialRingsEqPred490 N ℂ) : Prop := h ∈ IsMatrixLinearExistsPred476 H ∧ ∀ i, polynomial_rings_exists_lem_10 H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem mvpoly_poly_iff_lem_172 : polynomial_rings_exists_lem_10 H i x = ad H.L ℂ x i i := rfl
theorem matrix_linear_ne_zero_lem_258 : artin_galois_le_lem_2990 i ≠ 0 := fun e => by simpa using congrFun e i
theorem matrix_mem_lem_184 (h : x ∈ IsMatrixLinearExistsPred476 H) : ad H.L ℂ x = diagonal (polynomial_rings_exists_lem_10 H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, mvpoly_poly_iff_lem_172]
  · rw [diagonal_apply_ne _ e, matrix_sum_eq_zero_lem_14 h, diagonal_apply_ne _ e]
theorem matrix_linear_mem_lem_36 (h : x ∈ IsMatrixLinearExistsPred476 H) (v i) : B H.L x v i = polynomial_rings_exists_lem_10 H i x * v i := by rw [artin_galois_eq_lem_5694, matrix_mem_lem_184 h, mulVec_diagonal]
theorem matrix_eq_lem_1394 (h : x ∈ IsMatrixLinearExistsPred476 H) (i) : B H.L x (artin_galois_le_lem_2990 i) = polynomial_rings_exists_lem_10 H i x • artin_galois_le_lem_2990 i := by rw [artin_galois_eq_lem_5694, matrix_mem_lem_184 h, MatrixLinearNs2.matrix_linear_eq_lem_9580]
theorem matrix_linear_eq_of_matrix_lem_1292 {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : complex_analytic_eq_lem_4 (fun k => complex_analytic_eq_lem_4 u (V k)) w = complex_analytic_eq_lem_4 u (w ᵥ* V) := by
  simp only [complex_analytic_eq_lem_4, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => MatrixLinearNs2.sum_prod_mem_lem_58 (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem convexMeasureDef_464 : MatrixLinearNs2206 H ℂ ∧ CoreArithmeticNs654 H ℂ := let ⟨c, _, h⟩ := σ.submoduleZmodDef_2; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem det_le_lem_16 : (matrix_linear_mem_lem_2370 H.L ℂ).det ≠ 0 := (convexMeasureDef_464 σ).1.matrix_linear_mem_lem_2370.ne_zero
theorem tensor_liouville_eq_of_abs_lem_2 (h : x ∈ IsMatrixLinearExistsPred476 H) : ∃ t : Fin l → ℂ, ∀ i, polynomial_rings_exists_lem_10 H i x = ∑ k, H.wt i k * t k :=
  (σ.sum_exists_lem_214 h).imp fun t e i => by rw [mvpoly_poly_iff_lem_172, e, matrix_linear_le_lem_12, diagonal_apply_eq]; rfl
theorem matrix_linear_eq_zero_lem_1546 (h : x ∈ IsMatrixLinearExistsPred476 H) (e : H.wt i = 0) : polynomial_rings_exists_lem_10 H i x = 0 := by obtain ⟨t, u⟩ := tensor_liouville_eq_of_abs_lem_2 σ h; simp [u, e]
theorem matrix_linear_eq_zero_lem_194 (h : x ∈ IsMatrixLinearExistsPred476 H) (e : H.wt i = H.wt i') : polynomial_rings_exists_lem_10 H i x = polynomial_rings_exists_lem_10 H i' x := by obtain ⟨t, u⟩ := tensor_liouville_eq_of_abs_lem_2 σ h; simp [u, e]
theorem poly_nat_deg_eq_lem_26 (h : x ∈ IsMatrixLinearExistsPred476 H) (e : H.wt i + H.wt i' = 0) : polynomial_rings_exists_lem_10 H i' x = -polynomial_rings_exists_lem_10 H i x := by
  obtain ⟨t, u⟩ := tensor_liouville_eq_of_abs_lem_2 σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem matrix_linear_exists_lem_16 (ν) : ∃ h, MatrixLinearNs44 H ν h := by
  obtain ⟨y, e⟩ := (convexMeasureDef_464 σ).1.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (convexMeasureDef_464 σ).1.coreArithmeticDef_100 (e ▸ core_arithmetic_mem_lem_682 _), fun i => by simp [mvpoly_poly_iff_lem_172, ← e, matrix_linear_le_lem_12, dotProduct]⟩
theorem matrixDef_8 : ∃ h ∈ IsMatrixLinearExistsPred476 H, (∀ a, H.wt a ≠ 0 → polynomial_rings_exists_lem_10 H a h ≠ 0) ∧ ∀ a b, polynomial_rings_exists_lem_10 H a h = polynomial_rings_exists_lem_10 H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (convexMeasureDef_464 σ).1.matrixDef_8
  have : ∀ a, polynomial_rings_exists_lem_10 H a h = d a := fun a => by rw [mvpoly_poly_iff_lem_172, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem matrix_linear_eq_zero_lem_1126 (h : x ∈ IsMatrixLinearExistsPred476 H) (e : ∀ i k, H.wt i = Pi.single k 1 → polynomial_rings_exists_lem_10 H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := tensor_liouville_eq_of_abs_lem_2 σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (convexMeasureDef_464 σ).1.inj (by simp [matrix_mem_lem_184 h, u, this])
theorem matrix_linear_eq_zero_lem_94 (h : x ∈ IsMatrixLinearExistsPred476 H) (h' : x' ∈ IsMatrixLinearExistsPred476 H) : B H.L x x' = 0 := funext fun i => (matrix_linear_mem_lem_36 h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (matrix_linear_eq_zero_lem_1546 σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem matrix_linear_mem_lem_1746 (e : ∀ h ∈ IsMatrixLinearExistsPred476 H, B H.L h x = 0) : x ∈ IsMatrixLinearExistsPred476 H := fun i f => by
  obtain ⟨h, m, a, -⟩ := matrixDef_8 σ
  exact (mul_eq_zero.1 ((matrix_linear_mem_lem_36 m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem matrix_linear_exists_lem_1430 (h : x ∈ IsMatrixLinearExistsPred476 H) (e : ∀ i, ∃ z : ℤ, polynomial_rings_exists_lem_10 H i x = z) : ∃ ν, ∀ i, polynomial_rings_exists_lem_10 H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := tensor_liouville_eq_of_abs_lem_2 σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem matrix_linear_eq_lem_10322 {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem matrix_linear_mem_of_submodule_lem_70 {W : Submodule ℂ (IsPolynomialRingsEqPred490 N ℂ)} (w : ∀ h ∈ IsMatrixLinearExistsPred476 H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    artin_galois_le_lem_2990 i ∈ W := by
  obtain ⟨h, c, -, a⟩ := matrixDef_8 σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (polynomial_rings_exists_lem_10 H a h - polynomial_rings_exists_lem_10 H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (polynomial_rings_exists_lem_10 H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, matrix_linear_mem_lem_36 c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (polynomial_rings_exists_lem_10 H i h - polynomial_rings_exists_lem_10 H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => polynomial_rings_exists_lem_10 H b h - polynomial_rings_exists_lem_10 H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : CoreArithmeticNs1920 N ℂ}
theorem MatrixLinearNs1998.InjMvpolyPolyStruct (h : MatrixLinearNs1998 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ artin_galois_le_lem_2990 i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ artin_galois_le_lem_2990 b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ artin_galois_le_lem_2990 b ∈ IsMatrixLinearExistsPred476 H := matrix_linear_mem_lem_1746 σ fun y m => by rw [← h.r, matrix_linear_eq_zero_lem_94 σ m (matrix_linear_eq_zero_lem_206 (S := {0}) f), mulVec_zero]
    refine matrix_linear_eq_zero_lem_1126 σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (matrix_linear_ne_zero_lem_258 (i := i))
    rw [← matrix_eq_lem_1394 c, ← h.mvpoly_poly_le_of_submodule_lem, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem MatrixLinearNs1998.suppSumDef (h : MatrixLinearNs1998 H.L π) (e : H.wt i ≠ 0) : π *ᵥ artin_galois_le_lem_2990 i = π i i • artin_galois_le_lem_2990 i := MatrixLinearNs2.suppSumDef fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := matrixDef_8 σ
  have := congrFun₂ (h y).eq a i
  rw [matrix_mem_lem_184 m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem matrix_eq_lem_1752 {m ν} (c : MatrixLinearNs510 H i i' m ν) (a : MatrixLinearNs44 H ν x) : B H.L (artin_galois_le_lem_2990 i) (artin_galois_le_lem_2990 i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((convexMeasureDef_464 σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.matrix_linear_le_of_matrix_lem_2 b d)
    rw [matrix_linear_eq_lem_7996, artin_galois_eq_lem_5694, matrix_linear_eq_lem_4996, matrix_linear_eq_zero_lem_1314, matrix_mem_lem_184 a.1, deriv_coeff_nat_deg_eq_lem_10, deriv_coeff_nat_deg_eq_lem_10]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem matrix_linear_exists_lem_566 {d : Fin N → ℂ} (h : MatrixLinearNs2814 H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = artin_galois_eq_lem_1714 H u :=
  (MatrixLinearNs2.coeff_iff_lem_50.1 ((convexMeasureDef_464 σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (matrix_linear_mem_lem_910 (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure MatrixLinearNs492 (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  artin_galois_eq_of_matrix_lem : Function.Surjective Q.mulVec
  matrix_linear_le_lem_378 : ∀ x ∈ IsMatrixLinearExistsPred476 H₀, Q *ᵥ x ∈ IsMatrixLinearExistsPred476 H
variable (H H₀) in
def MatrixLinearNs2518 (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : IsPolynomialRingsEqPred490 n ℂ}
theorem MatrixLinearNs2518.sum_eq_lem_42 (w : MatrixLinearNs2518 H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem matrix_linear_eq_lem_10736 {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem matrix_linear_exists_of_surj_lem_10 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (artin_galois_eq_of_matrix_lem : Function.Surjective Q.mulVec) (m : y ∈ IsMatrixLinearExistsPred476 H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → polynomial_rings_exists_lem_10 H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ IsMatrixLinearExistsPred476 H) :
    ∃ y ∈ IsMatrixLinearExistsPred476 H₀, Q *ᵥ y = x := by
  have k := (matrix_linear_eq_lem_10736 (Q := Q) (d₀ := (polynomial_rings_exists_lem_10 H₀ · y)) (d := d)).1 (by rw [← e, ← matrix_mem_lem_184 m, hm])
  obtain ⟨v, rfl⟩ := artin_galois_eq_of_matrix_lem x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (matrix_linear_eq_zero_lem_1546 σ₀ m u)), mul_zero]
theorem matrix_eq_lem_62 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (artin_galois_eq_of_matrix_lem : Function.Surjective Q.mulVec) {g : CoreArithmeticNs1920 N ℂ} (a : Lie.MatrixLinearNs34 H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := artin_galois_eq_of_matrix_lem w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem MatrixLinearNs2518.artin_galois_eq_lem_1714 (w : MatrixLinearNs2518 H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * artin_galois_eq_lem_1714 H₀ u = artin_galois_eq_lem_1714 H (fun k => complex_analytic_eq_lem_4 u (V k)) * Q :=
  matrix_linear_eq_lem_10736.2 fun i j e => by rw [matrix_linear_eq_of_matrix_lem_1292, w i j e]
namespace MatrixLinearNs492
variable (q : MatrixLinearNs492 H H₀ Q)
include q
theorem matrix_linear_le_of_matrix_lem_2 (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem artinGaloisDef_934 (m : y ∈ IsMatrixLinearExistsPred476 H₀) (e : Q i j ≠ 0) : polynomial_rings_exists_lem_10 H₀ j y = polynomial_rings_exists_lem_10 H i (Q *ᵥ y) :=
  (matrix_linear_eq_lem_10736 (d₀ := (polynomial_rings_exists_lem_10 H₀ · y)) (d := (polynomial_rings_exists_lem_10 H · (Q *ᵥ y)))).1 (by rw [← matrix_mem_lem_184 m, ← matrix_mem_lem_184 (q.matrix_linear_le_lem_378 y m), q.hm]) i j e
theorem matrix_linear_exists_lem_550 (h : x ∈ IsMatrixLinearExistsPred476 H) : ∃ y ∈ IsMatrixLinearExistsPred476 H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := matrixDef_8 q.σ₀
  matrix_linear_exists_of_surj_lem_10 q.hm q.artin_galois_eq_of_matrix_lem m q.σ₀ r (matrix_mem_lem_184 (q.matrix_linear_le_lem_378 y m)) (fun _ => matrix_linear_eq_zero_lem_1546 q.σ (q.matrix_linear_le_lem_378 y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.artin_galois_eq_of_matrix_lem (artin_galois_le_lem_2990 i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem matrix_linear_eq_lem_4444 (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := matrixDef_8 q.σ
  obtain ⟨y, u, rfl⟩ := q.matrix_linear_exists_lem_550 m
  exact r _ _ (by rw [← q.artinGaloisDef_934 u e, ← q.artinGaloisDef_934 u e', matrix_linear_eq_zero_lem_194 q.σ₀ u f])
theorem sqrt_norm_le_lem_4 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.matrix_linear_le_lem_378 _ (matrix_linear_eq_zero_lem_206 (S := {0}) g) i f)
theorem matrix_linear_eq_lem_11990 {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    MatrixLinearNs2518 H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := matrix_linear_exists_lem_16 q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := tensor_liouville_eq_of_abs_lem_2 q.σ (q.matrix_linear_le_lem_378 y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.artinGaloisDef_934 m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.artinGaloisDef_934 m e)
theorem IsMvpolyPolyLtPred22 : ∃ V, MatrixLinearNs2518 H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.matrix_linear_eq_lem_11990 f fun k => g (s k)⟩
theorem matrix_linear_ne_zero_lem_306 (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.IsMvpolyPolyLtPred22; f (by rw [w i j e, g, zero_vecMul])
theorem suppSumDef (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ artin_galois_le_lem_2990 j = Q i j • artin_galois_le_lem_2990 i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.matrix_linear_eq_lem_4444 e u rfl) f).symm
theorem matrix_linear_eq_lem_3368 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.IsMvpolyPolyLtPred22
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (MatrixLinearNs2.matrix_linear_ne_zero_lem_768 b (q.sqrt_norm_le_lem_4 e f))]
theorem coreArithmeticDef_134 {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine MatrixLinearNs2.matrix_linear_prop_lem_938 (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (artin_galois_le_lem_2990 j) = 0 := by rw [q.hm, show Q *ᵥ artin_galois_le_lem_2990 j = 0 from funext fun i => by simp [e], sum_eq_zero_lem_176, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [MatrixLinearNs1452.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (artin_galois_le_lem_2990 j)
  rw [q.suppSumDef e (q.matrix_linear_ne_zero_lem_306 e a), matrix_linear_eq_zero_lem_1314, Matrix.smul_mul] at this
  refine ⟨_, matrix_linear_le_lem_2054 (q.matrix_linear_ne_zero_lem_306 e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [MatrixLinearNs1452.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem coeffSumDef_2 : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ MatrixLinearNs1998 H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := matrix_linear_iff_of_submodule_lem_24 (det_le_lem_16 q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.matrix_linear_le_of_matrix_lem_2, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.artin_galois_eq_of_matrix_lem
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : MatrixLinearNs2518 H H₀ Q V) (ν) : ∃ h_step_hyp_23374, V *ᵥ h_step_hyp_23374 = ν ∧ (∀ j, Q *ᵥ artin_galois_le_lem_2990 j = 0 → H₀.wt j ⬝ᵥ h_step_hyp_23374 = 0) ∧
    ∃ y, MatrixLinearNs44 H₀ h_step_hyp_23374 y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.coeffSumDef_2
  obtain ⟨h, m, u⟩ := matrix_linear_exists_lem_16 q.σ ν
  obtain ⟨y, m', rfl⟩ := q.matrix_linear_exists_lem_550 m
  have log_sum_prod_exists_lem : (S * Q) *ᵥ y ∈ IsMatrixLinearExistsPred476 H₀ := matrix_linear_mem_lem_1746 q.σ₀ fun z a => by rw [← c.r, matrix_linear_eq_zero_lem_94 q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.mvpoly_poly_le_of_submodule_lem, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have matrix_linear_mem_lem_1776 : ∀ j, Q *ᵥ artin_galois_le_lem_2990 j = 0 → polynomial_rings_exists_lem_10 H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((matrix_eq_lem_1394 log_sum_prod_exists_lem j).symm.trans (z _ a))).resolve_right matrix_linear_ne_zero_lem_258
  have matrix_linear_ne_zero_lem_38 : ∀ i j, Q i j ≠ 0 → polynomial_rings_exists_lem_10 H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.artinGaloisDef_934 log_sum_prod_exists_lem a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨h_step_hyp_23374, f⟩ := matrix_linear_exists_lem_1430 q.σ₀ log_sum_prod_exists_lem fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, matrix_linear_ne_zero_lem_38 i j a⟩) fun a =>
    ⟨0, (matrix_linear_mem_lem_1776 j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨h_step_hyp_23374, matrix_linear_eq_lem_10322 q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (matrix_linear_mem_lem_1776 j a)), _, ⟨log_sum_prod_exists_lem, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.sum_eq_lem_42 a _).symm.trans (Int.cast_injective ((f j).symm.trans (matrix_linear_ne_zero_lem_38 i j a)))
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (q' : MatrixLinearNs492 H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.matrix_linear_eq_lem_11990 f fun k => g k ▸ one_ne_zero
  have w' := q'.matrix_linear_eq_lem_11990 f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ IsMatrixLinearExistsPred476 H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (matrix_linear_eq_zero_lem_1126 q.σ (sub_mem (q.matrix_linear_le_lem_378 y m) (q'.matrix_linear_le_lem_378 y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.artinGaloisDef_934 m (g k ▸ one_ne_zero),
      ← q'.artinGaloisDef_934 m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.sqrt_norm_le_lem_4 (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (matrix_linear_eq_zero_lem_206 (S := {0}) b)) i
      · rw [not_not.1 fun z => q.matrix_linear_ne_zero_lem_306 z b a, not_not.1 fun z => q'.matrix_linear_ne_zero_lem_306 z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := matrix_linear_exists_lem_566 q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.artin_galois_eq_of_matrix_lem x
    obtain ⟨y, rfl⟩ := q.artin_galois_eq_of_matrix_lem y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← artin_galois_eq_lem_5694, ← artin_galois_eq_lem_5694, ← q.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.matrix_linear_le_of_matrix_lem_2]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, artin_galois_eq_lem_1714, diagonal_mul, g, g', mul_one, f, MatrixLinearNs2.matrix_linear_mem_lem_1168] at this)
  rw [← e, a, MatrixLinearNs2.matrix_linear_eq_lem_3598, Matrix.one_mul]
theorem mul {g : CoreArithmeticNs1920 N ℂ} (a : Lie.MatrixLinearNs34 H.L g) (b : g ∈ CoreArithmeticNs2718 H ℂ {0}) : MatrixLinearNs492 H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (matrix_eq_lem_62 q.hm q.artin_galois_eq_of_matrix_lem a).1, (matrix_eq_lem_62 q.hm q.artin_galois_eq_of_matrix_lem a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.matrix_linear_le_lem_378 x m)⟩
theorem diff_deriv_sum_eq_lem_2 {m m₀ ν h_step_hyp_23374 h h₀} (e : Q i j ≠ 0) (c : MatrixLinearNs510 H i i' m ν) (c₀ : MatrixLinearNs510 H₀ j j' m₀ h_step_hyp_23374) (a : MatrixLinearNs44 H ν h) (a₀ : MatrixLinearNs44 H₀ h_step_hyp_23374 h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.matrix_linear_le_of_matrix_lem_2 (artin_galois_le_lem_2990 j) (artin_galois_le_lem_2990 j')
  rw [q.suppSumDef e c.polynomial_rings_prop_lem_12, q.suppSumDef (q.matrix_linear_eq_lem_3368 e c.polynomial_rings_prop_lem_12 c.matrix_linear_eq_lem_3368 c₀.matrix_linear_eq_lem_3368) c.matrix_linear_ne_zero_lem_6, matrix_eq_lem_1752 q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, matrix_eq_lem_1752 q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have linear_recurrence_eq_lem_500 := congrArg (polynomial_rings_exists_lem_10 H i) k
  rw [map_smul, map_smul, ← q.artinGaloisDef_934 a₀.1 e, a.2, a₀.2, c.two, c₀.two] at linear_recurrence_eq_lem_500
  rw [← smul_left_injective ℂ (by norm_num) linear_recurrence_eq_lem_500] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem polynomial_rings_iff_lem_290 {m m₀ ν h_step_hyp_23374} (w : MatrixLinearNs2518 H H₀ Q V) (e : Q i j ≠ 0) (c : MatrixLinearNs510 H i i' m ν) (c₀ : MatrixLinearNs510 H₀ j j' m₀ h_step_hyp_23374) : V *ᵥ h_step_hyp_23374 = ν :=
  matrix_linear_eq_lem_10322 q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := matrix_linear_exists_lem_16 q.σ ν
    obtain ⟨h₀, u₀⟩ := matrix_linear_exists_lem_16 q.σ₀ h_step_hyp_23374
    obtain ⟨b, f⟩ := q.row a
    rw [← w.sum_eq_lem_42 f, ← u₀.2, q.artinGaloisDef_934 u₀.1 f, q.diff_deriv_sum_eq_lem_2 e c c₀ u u₀, u.2])
end MatrixLinearNs492
theorem matrix_linear_exists_of_surj_lem_8 (nil : IsMatrixLinearExistsPred628) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (artin_galois_eq_of_matrix_lem : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), MatrixLinearNs492 H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := matrix_linear_exists_lem_16 σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := artin_galois_eq_of_matrix_lem v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← artin_galois_eq_lem_5694, map_smul, matrix_eq_lem_1394 m, u, smul_comm, mulVec_smul])
  rw [matrix_linear_eq_lem_10742 (convexMeasureDef_464 σ).1.two] at a
  obtain ⟨h1, h2⟩ := matrix_eq_lem_62 hm artin_galois_eq_of_matrix_lem ((convexMeasureDef_464 σ).1.matrix_linear_prop_lem_1686 a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => matrix_linear_mem_lem_1746 σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := matrix_linear_exists_of_surj_lem_10 h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [artin_galois_eq_lem_5694, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← artin_galois_eq_lem_5694, matrix_linear_eq_zero_lem_94 σ₀ d b, mulVec_zero]

theorem matrix_linear_eq_lem_7068 (i) (a : ℂ) (v) : MatrixLinearNs1452.x H i a *ᵥ v = v + a • B H.L (artin_galois_le_lem_2990 i) v + (a ^ 2 / 2) • B H.L (artin_galois_le_lem_2990 i) (B H.L (artin_galois_le_lem_2990 i) v) := by
  simp [MatrixLinearNs1452.x, add_mulVec, smul_mulVec, artin_galois_eq_lem_5694, sq, div_eq_inv_mul]
variable (H) in
structure MatrixLinearNs2754 (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → IsPolynomialRingsEqPred490 N ℂ) : Prop where
  σ : Std H
  artin_galois_exists_lem_268 : ∀ o, H.wt o ≠ 0 → MatrixLinearNs510 H o (op o) (m o) (ν o)
  co : ∀ o, MatrixLinearNs44 H (ν o) (h o)
  IsMvpolyPolyCoeffNeZeroPred : ∀ o ∈ s, H.wt o ≠ 0
  matrix_linear_eq_lem_5210 : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (artin_galois_le_lem_2990 a) (B H.L (artin_galois_le_lem_2990 b) v) = 0
namespace MatrixLinearNs2754
variable {s op m ν h o o' a} (r : MatrixLinearNs2754 H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem matrix_abs_lt_lem_2 : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).ne) two_ne_zero
theorem coreArithmeticDef_570 : B H.L (artin_galois_le_lem_2990 o) (artin_galois_le_lem_2990 (op o)) = ((m o : ℂ) / 2) • h o := matrix_eq_lem_1752 r.σ (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)) (r.co o)
theorem artin_galois_eq_lem_8148 : B H.L (artin_galois_le_lem_2990 o) (h o) = -(2 : ℂ) • artin_galois_le_lem_2990 o := by rw [det_sum_eq_of_matrix_lem, matrix_eq_lem_1394 (r.co o).1, (r.co o).2, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).two]; simp
theorem sum_exists_lem_330 : B H.L (artin_galois_le_lem_2990 (op o)) (h o) = (2 : ℂ) • artin_galois_le_lem_2990 (op o) := by rw [det_sum_eq_of_matrix_lem, matrix_eq_lem_1394 (r.co o).1, (r.co o).2, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).core_arithmetic_eq_lem_9840]; simp
include u' d
theorem linear_recurrence_eq_lem_320 (e : a = o ∨ a = op o) : B H.L (artin_galois_le_lem_2990 a) (h o') = 0 ∧ B H.L (artin_galois_le_lem_2990 a) (artin_galois_le_lem_2990 o') = 0 ∧ B H.L (artin_galois_le_lem_2990 a) (artin_galois_le_lem_2990 (op o')) = 0 := by
  have h1 := r.matrix_linear_eq_lem_5210 o u o' u' d a _ (artin_galois_le_lem_2990 (op o')) e (.inl rfl)
  have h2 := r.matrix_linear_eq_lem_5210 o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.matrix_linear_eq_lem_5210 o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.coreArithmeticDef_570 u', map_smul] at h1
  rw [r.artin_galois_eq_lem_8148 u', map_smul] at h2
  rw [r.sum_exists_lem_330 u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.matrix_abs_lt_lem_2 u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem sum_eq_lem_42 : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.linear_recurrence_eq_lem_320 u u' d (.inl rfl)).1
  rw [det_sum_eq_of_matrix_lem, matrix_eq_lem_1394 (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right matrix_linear_ne_zero_lem_258)
theorem mvpoly_poly_eq_lem (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (artin_galois_le_lem_2990 a) (B H.L (B H.L (artin_galois_le_lem_2990 o') (artin_galois_le_lem_2990 (op o'))) (artin_galois_le_lem_2990 b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (IsDerivExistsPred14 _ _ _), map_sub, r.matrix_linear_eq_lem_5210 o u o' u' d a _ _ e (.inl rfl), r.matrix_linear_eq_lem_5210 o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := IsDerivExistsPred14 (L := H.L) (artin_galois_le_lem_2990 o) (artin_galois_le_lem_2990 (op o)) (B H.L (B H.L (artin_galois_le_lem_2990 o') (artin_galois_le_lem_2990 (op o'))) (artin_galois_le_lem_2990 b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.coreArithmeticDef_570 u, r.coreArithmeticDef_570 u'] at this
  simpa [matrix_eq_lem_1394 (r.co _).1, (r.co _).2, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).ne, (r.artin_galois_exists_lem_268 o' (r.IsMvpolyPolyCoeffNeZeroPred o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem IsAbsExistsPred256 {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ IsMatrixLinearExistsPred476 H,
      g *ᵥ v = v + ∑ o ∈ s, (polynomial_rings_exists_lem_10 H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • artin_galois_le_lem_2990 o + y (op o) • artin_galois_le_lem_2990 (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ IsMatrixLinearExistsPred476 H,
      g *ᵥ v = v + ∑ o ∈ t, (polynomial_rings_exists_lem_10 H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • artin_galois_le_lem_2990 o + y (op o) • artin_galois_le_lem_2990 (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, val_fld_5902⟩ := p o u
    have c := r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)
    have f : ∀ v, B H.L (artin_galois_le_lem_2990 o) v = 0 → B H.L (artin_galois_le_lem_2990 (op o)) v = 0 →
        MatrixLinearNs1452.x H (op o) (y (op o) / (z o + x o)) *ᵥ MatrixLinearNs1452.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [matrix_linear_eq_lem_7068, a, b]
    refine ⟨_, mul_mem (matrix_linear_ne_zero_lem_592 c.matrix_linear_ne_zero_lem_6 p2 val_fld_5902) (mul_mem (matrix_linear_ne_zero_lem_592 c.polynomial_rings_prop_lem_12 p1 matrix_linear_eq_lem_10522) g1), fun v w => ?_⟩
    have f1 := f (v - (polynomial_rings_exists_lem_10 H o v / 2) • h o) (by rw [map_sub, map_smul, r.artin_galois_eq_lem_8148 u, det_sum_eq_of_matrix_lem, matrix_eq_lem_1394 w]; module)
      (by rw [map_sub, map_smul, r.sum_exists_lem_330 u, det_sum_eq_of_matrix_lem, matrix_eq_lem_1394 w, poly_nat_deg_eq_lem_26 r.σ w c.matrix_linear_eq_lem_3368]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (artin_galois_le_lem_2990 a) (∑ o ∈ t, (polynomial_rings_exists_lem_10 H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • artin_galois_le_lem_2990 o + y (op o) • artin_galois_le_lem_2990 (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := r.linear_recurrence_eq_lem_320 u (le w) (fun q => b (q ▸ w)) e
        simp [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320]
    have linear_recurrence_eq_lem_228 : MatrixLinearNs1452.x H (op o) (y (op o) / (z o + x o)) *ᵥ MatrixLinearNs1452.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • artin_galois_le_lem_2990 o + y (op o) • artin_galois_le_lem_2990 (op o)) := by
      simp only [matrix_linear_eq_lem_7068, r.artin_galois_eq_lem_8148 u, r.sum_exists_lem_330 u, det_sum_eq_of_matrix_lem (artin_galois_le_lem_2990 (op o)) (artin_galois_le_lem_2990 o), r.coreArithmeticDef_570 u, map_add, map_smul, map_neg, deriv_mem_lem_10, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * core_arithmetic_iff_lem_736
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * core_arithmetic_iff_lem_736
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← linear_recurrence_eq_lem_228]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end MatrixLinearNs2754

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
