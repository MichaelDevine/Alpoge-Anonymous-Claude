import Proofs.ArtinGalois.OptimalSubvarietiesMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem log_card_sum_le_lem {κ : Type} [Fintype κ] {x : ℂ → κ → ℂ} {y : κ → ℂ} (h : ∀ k, HasDerivAt (x · k) (y k) 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (x t) P) (∑ k, eval (x 0) (pderiv k P) * y k) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    convert hp.fun_mul (h i) using 1
    · simp
    · simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite, Finset.sum_mul, add_comm, mul_comm,
        mul_left_comm, Finset.mul_sum, mul_add, mul_assoc]
theorem matrix_linear_eq_lem_7934 {V W W' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {f : V → W} (hf : IsLinearMap ℂ f) (ψ : W →ₗ[ℂ] W') (hψ : Function.Injective ψ) (H : ι → V) :
    (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))).map ψ = Submodule.span ℂ (Set.range fun k => ψ (f (H k))) ∧
      Module.finrank ℂ (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))) = (Set.range fun k => ψ (f (H k))).finrank ℂ := by
  refine (and_iff_left_of_imp fun e => ?_).2 ?_
  · rw [Set.finrank, ← e]
    exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq
  · rw [show f = hf.mk' f from rfl, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
def matrix_linear_eq_lem_14106 {n : ℕ} {K : Type} (d : K × artinGaloisDef_1040 n × artinGaloisDef_1040 n → ℂ) : Submodule ℂ (AbelianHeightsNs14 n ℂ) :=
  Submodule.span ℂ (Set.range fun k => Matrix.of fun i j => d (k, i, j))
theorem matrixLinearDef_14 (k : CoreArithmeticStruct312) (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type) (_ : Fintype L)
    (R : L → MvPolynomial ((K × artinGaloisDef_1040 n × artinGaloisDef_1040 n) ⊕ EuclideanPlaneR2 n) ℂ), ∀ d T,
    ((∀ l, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) (R l) = 0) ↔ finrankSubmoduleDef_2 (matrix_linear_eq_lem_14106 d) T ≤ μ ∧ finrankSubmoduleDef_8 (matrix_linear_eq_lem_14106 d) T ≤ μ') ∧ (finrankSubmoduleDef_2 (matrix_linear_eq_lem_14106 d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (matrix_linear_eq_lem_166 (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ matrix_linear_eq_lem_14106 d, matrixDef_792 T * Y * matrixDef_106 T = 0 →
        (matrixDef_792 Δ - matrixDef_792 0) * Y * matrixDef_106 T + matrixDef_792 T * Y * (matrixDef_106 Δ - matrixDef_106 0) ∈
          Submodule.span ℂ ((fun A : AbelianHeightsNs14 n ℂ => matrixDef_792 T * A * matrixDef_106 T) '' matrix_linear_eq_lem_14106 d)) := by
  obtain ⟨n₀, P₀, h₀⟩ := k.val_fld_5986 K (EuclideanPlaneR2 n) μ
  obtain ⟨n₁, P₁, h₁⟩ := k.val_fld_5986 K (Fin n × artinGaloisDef_1040 n ⊕ artinGaloisDef_1040 n × Fin n) μ'
  obtain ⟨L', R', H', e⟩ : ∃ (L' : Matrix (Fin n) (artinGaloisDef_1040 n) _) (R' : Matrix (artinGaloisDef_1040 n) (Fin n) _) (H' : K → AbelianHeightsNs14 n _), ∀ d T,
      L'.map (eval (Sum.elim d (matrix_linear_eq_lem_166 T))) = matrixDef_792 T ∧ R'.map (eval (Sum.elim d (matrix_linear_eq_lem_166 T))) = matrixDef_106 T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (matrix_linear_eq_lem_166 T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), fun d T => ⟨by
        ext i (j | j) <;> simp [matrixDef_792, matrix_linear_eq_lem_166, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [matrixDef_106, matrix_linear_eq_lem_166, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let h_eq_hyp_6376 : ArtinGaloisNs1088 n →ₗ[ℂ] EuclideanPlaneR2 n → ℂ := ⟨⟨matrix_linear_eq_lem_166, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (artinGaloisDef_1040 n) ℂ × Matrix (artinGaloisDef_1040 n) (Fin n) ℂ →ₗ[ℂ] Fin n × artinGaloisDef_1040 n ⊕ artinGaloisDef_1040 n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective h_eq_hyp_6376 := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => h_eq_hyp_6376 (matrixDef_792 T * (Matrix.of fun i j => d (p.1, i, j)) * matrixDef_106 T) p.2) (P₀ l) := fun d T l => by
    rw [matrix_linear_eq_lem_13820]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, inferInstance, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := matrix_linear_eq_lem_7934 (f := fun A : AbelianHeightsNs14 n ℂ => matrixDef_792 T * A * matrixDef_106 T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ h_eq_hyp_6376 i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, matrix_linear_le_lem_238⟩ := matrix_linear_eq_lem_7934 (f := fun A : AbelianHeightsNs14 n ℂ => (matrixDef_792 T * A, A * matrixDef_106 T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [finrankSubmoduleDef_2, finrankSubmoduleDef_8, matrix_linear_eq_lem_14106, r2, matrix_linear_le_lem_238, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, matrix_linear_eq_lem_13820]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have matrix_linear_le_lem_2040 : ∀ t : ℂ, matrixDef_792 (T + t • Δ) = matrixDef_792 T + t • (matrixDef_792 Δ - matrixDef_792 0) := fun t => by ext i (j | j) <;> simp [matrixDef_792, add_comm]
  have polynomial_rings_le_lem_1078 : ∀ t : ℂ, matrixDef_106 (T + t • Δ) = matrixDef_106 T + t • (matrixDef_106 Δ - matrixDef_106 0) := fun t => by ext (i | i) j <;> simp [matrixDef_106]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078] at h'
  generalize matrixDef_792 Δ - matrixDef_792 0 = A, matrixDef_106 Δ - matrixDef_106 0 = B, matrixDef_792 T = A₀, matrixDef_106 T = B₀ at *
  have val_iff_lem_160 : ∀ (H : AbelianHeightsNs14 n ℂ) p, HasDerivAt (fun t : ℂ => h_eq_hyp_6376 ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (h_eq_hyp_6376 (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (h_eq_hyp_6376 (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (h_eq_hyp_6376 (A * H * B) p))).const_add (h_eq_hyp_6376 (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => h_eq_hyp_6376 (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (log_card_sum_le_lem (fun p : K × EuclideanPlaneR2 n => val_iff_lem_160 _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg h_eq_hyp_6376 h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]
end N
end OptimalSubvarieties
