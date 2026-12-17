module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule45

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6114

namespace AuxNs544

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def auxDef_4203 (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | AuxNs6166 Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu aux_sym_6589 => ⟨hu.1.add aux_sym_6589.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, aux_sym_6589.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def aux_sym_4798 (N : ℕ) : auxDef_4203 Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem injective_of_complex_lem_5 (hz : complexDerivCardDef) {θ : ℂ → ℂ} (hθ : AuxNs431 Λ η θ) (N : ℕ) :
    Function.Injective (aux_sym_4798 Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem complex_le_lem_58 (hz : complexDerivCardDef) {θ : ℂ → ℂ} (hθ : AuxNs431 Λ η θ) (N : ℕ) :
    Module.rank ℂ (auxDef_4203 Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (aux_sym_4798 Λ η N).rank_le_of_injective (injective_of_complex_lem_5 Λ η hz hθ N)


def aux_decl_100 (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem mem_of_complex_deriv_lem_4 {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (aux_sym_6589 : Differentiable ℂ v) :
    aux_decl_100 u v ∈ aux_sym_1562 := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (aux_sym_6589.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem aux_lem_19442 {N N' : ℕ} {u v : ℂ → ℂ} (hu : AuxNs6166 Λ η N u) (aux_sym_6589 : AuxNs6166 Λ η N' v) :
    AuxNs6166 Λ η (N + N') (u * v) := ⟨hu.1.mul aux_sym_6589.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, aux_sym_6589.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem of_complex_lem_951 {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ aux_decl_58 Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : AuxNs6166 Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ auxDef_4203 Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, aux_sym_6589, rfl⟩ := hf
    fin_cases i
    · convert (auxDef_4203 Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (auxDef_4203 Λ η N).smul_mem (u (z 0)) aux_sym_6589 using 1
      ext t
      simp
  | zero => exact (auxDef_4203 Λ η N).zero_mem
  | add f g _ _ hf hg => exact (auxDef_4203 Λ η N).add_mem hf hg
  | smul c f _ hf => exact (auxDef_4203 Λ η N).smul_mem c hf

theorem subalgebra_le_lem (N : ℕ) : aux_decl_58 Λ η N ≤ Subalgebra.toSubmodule aux_sym_1562 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, aux_sym_6589, rfl⟩
  exact mem_of_complex_deriv_lem_4 hu.1 aux_sym_6589.1

theorem aux_le_lem_1396 (N N' : ℕ) : aux_decl_58 Λ η N * aux_decl_58 Λ η N' ≤ aux_decl_58 Λ η (N + N') := by
  rw [aux_decl_58, aux_decl_58, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, aux_sym_6589, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', aux_lem_19442 Λ η hu hu', aux_lem_19442 Λ η aux_sym_6589 hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def auxDef_21 (N : ℕ) : auxDef_4203 Λ η N →ₗ[ℂ] auxDef_4203 Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => aux_decl_100 u v) (fun u u' v => by ext z; simp [aux_decl_100, add_mul])
    (fun c u v => by ext z; simp [aux_decl_100, mul_assoc]) (fun u v v' => by ext z; simp [aux_decl_100, mul_add])
    (fun c u v => by ext z; simp [aux_decl_100]; ring)

theorem linear_map_le_lem_9 (N : ℕ) :
    aux_decl_58 Λ η N ≤ LinearMap.range (TensorProduct.lift (auxDef_21 Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, aux_sym_6589, rfl⟩
  exact ⟨(⟨u, hu⟩ : auxDef_4203 Λ η N) ⊗ₜ (⟨v, aux_sym_6589⟩ : auxDef_4203 Λ η N), by simp [auxDef_21]; rfl⟩

theorem complex_le_lem_27 (hz : complexDerivCardDef) {θ : ℂ → ℂ} (hθ : AuxNs431 Λ η θ) (N : ℕ) :
    Module.rank ℂ (aux_decl_58 Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := complex_le_lem_58 Λ η hz hθ N
  calc Module.rank ℂ (aux_decl_58 Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (auxDef_21 Λ η N))) :=
        Submodule.rank_mono (linear_map_le_lem_9 Λ η N)
    _ ≤ Module.rank ℂ (auxDef_4203 Λ η N ⊗[ℂ] auxDef_4203 Λ η N) := rank_range_le _
    _ = Module.rank ℂ (auxDef_4203 Λ η N) * Module.rank ℂ (auxDef_4203 Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end AuxNs544

theorem aux_lem_2200 : AuxNs544 := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨AuxNs544.subalgebra_le_lem Λ η N hf, AuxNs544.of_complex_lem_951 Λ η hf⟩,
    AuxNs544.aux_le_lem_1396 Λ η N, AuxNs544.complex_le_lem_27 Λ η hz hθ N⟩

end AuxNs3019.AuxNs6114
