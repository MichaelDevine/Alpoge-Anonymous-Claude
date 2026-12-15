module
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564CoreArithmeticHom

@[expose] public section

noncomputable section

namespace Corollaries.CoreArithmeticNs3564

namespace MatrixLinearNs168

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def coeffDef_38 (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | AbelianHeightsNs520 Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu core_arithmetic_eq_lem_15176 => ⟨hu.1.add core_arithmetic_eq_lem_15176.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, core_arithmetic_eq_lem_15176.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def IsAbsProdExistsPred4 (N : ℕ) : coeffDef_38 Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem inj_prop_lem_70 (hz : IsCardEqZeroPred) {θ : ℂ → ℂ} (hθ : CoreArithmeticNs218 Λ η θ) (N : ℕ) :
    Function.Injective (IsAbsProdExistsPred4 Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem matrix_linear_le_lem_2388 (hz : IsCardEqZeroPred) {θ : ℂ → ℂ} (hθ : CoreArithmeticNs218 Λ η θ) (N : ℕ) :
    Module.rank ℂ (coeffDef_38 Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (IsAbsProdExistsPred4 Λ η N).rank_le_of_injective (inj_prop_lem_70 Λ η hz hθ N)


def sum_prod_mem_of_mvpoly_poly_lem (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem matrix_linear_mem_of_diff_lem_2 {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (core_arithmetic_eq_lem_15176 : Differentiable ℂ v) :
    sum_prod_mem_of_mvpoly_poly_lem u v ∈ poly_nat_deg_le_of_diff_norm_lem := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (core_arithmetic_eq_lem_15176.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem artin_galois_prop_lem_1826 {N N' : ℕ} {u v : ℂ → ℂ} (hu : AbelianHeightsNs520 Λ η N u) (core_arithmetic_eq_lem_15176 : AbelianHeightsNs520 Λ η N' v) :
    AbelianHeightsNs520 Λ η (N + N') (u * v) := ⟨hu.1.mul core_arithmetic_eq_lem_15176.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, core_arithmetic_eq_lem_15176.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_486 {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ submoduleDef_2 Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : AbelianHeightsNs520 Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ coeffDef_38 Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, rfl⟩ := hf
    fin_cases i
    · convert (coeffDef_38 Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (coeffDef_38 Λ η N).smul_mem (u (z 0)) core_arithmetic_eq_lem_15176 using 1
      ext t
      simp
  | zero => exact (coeffDef_38 Λ η N).zero_mem
  | add f g _ _ hf hg => exact (coeffDef_38 Λ η N).add_mem hf hg
  | smul c f _ hf => exact (coeffDef_38 Λ η N).smul_mem c hf

theorem submodule_le_lem_60 (N : ℕ) : submoduleDef_2 Λ η N ≤ Subalgebra.toSubmodule poly_nat_deg_le_of_diff_norm_lem := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, core_arithmetic_eq_lem_15176, rfl⟩
  exact matrix_linear_mem_of_diff_lem_2 hu.1 core_arithmetic_eq_lem_15176.1

theorem submodule_le_lem_36 (N N' : ℕ) : submoduleDef_2 Λ η N * submoduleDef_2 Λ η N' ≤ submoduleDef_2 Λ η (N + N') := by
  rw [submoduleDef_2, submoduleDef_2, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, core_arithmetic_eq_lem_15176, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', artin_galois_prop_lem_1826 Λ η hu hu', artin_galois_prop_lem_1826 Λ η core_arithmetic_eq_lem_15176 hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def artinGaloisDef_6 (N : ℕ) : coeffDef_38 Λ η N →ₗ[ℂ] coeffDef_38 Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => sum_prod_mem_of_mvpoly_poly_lem u v) (fun u u' v => by ext z; simp [sum_prod_mem_of_mvpoly_poly_lem, add_mul])
    (fun c u v => by ext z; simp [sum_prod_mem_of_mvpoly_poly_lem, mul_assoc]) (fun u v v' => by ext z; simp [sum_prod_mem_of_mvpoly_poly_lem, mul_add])
    (fun c u v => by ext z; simp [sum_prod_mem_of_mvpoly_poly_lem]; ring)

theorem matrix_linear_le_lem_2454 (N : ℕ) :
    submoduleDef_2 Λ η N ≤ LinearMap.range (TensorProduct.lift (artinGaloisDef_6 Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, core_arithmetic_eq_lem_15176, rfl⟩
  exact ⟨(⟨u, hu⟩ : coeffDef_38 Λ η N) ⊗ₜ (⟨v, core_arithmetic_eq_lem_15176⟩ : coeffDef_38 Λ η N), by simp [artinGaloisDef_6]; rfl⟩

theorem matrix_linear_le_lem_1184 (hz : IsCardEqZeroPred) {θ : ℂ → ℂ} (hθ : CoreArithmeticNs218 Λ η θ) (N : ℕ) :
    Module.rank ℂ (submoduleDef_2 Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := matrix_linear_le_lem_2388 Λ η hz hθ N
  calc Module.rank ℂ (submoduleDef_2 Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (artinGaloisDef_6 Λ η N))) :=
        Submodule.rank_mono (matrix_linear_le_lem_2454 Λ η N)
    _ ≤ Module.rank ℂ (coeffDef_38 Λ η N ⊗[ℂ] coeffDef_38 Λ η N) := rank_range_le _
    _ = Module.rank ℂ (coeffDef_38 Λ η N) * Module.rank ℂ (coeffDef_38 Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end MatrixLinearNs168

theorem matrix_linear_eq_lem_910 : MatrixLinearNs168 := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨MatrixLinearNs168.submodule_le_lem_60 Λ η N hf, MatrixLinearNs168.witt_subspace_eq_of_mvpoly_poly_lem_486 Λ η hf⟩,
    MatrixLinearNs168.submodule_le_lem_36 Λ η N, MatrixLinearNs168.matrix_linear_le_lem_1184 Λ η hz hθ N⟩

end Corollaries.CoreArithmeticNs3564
