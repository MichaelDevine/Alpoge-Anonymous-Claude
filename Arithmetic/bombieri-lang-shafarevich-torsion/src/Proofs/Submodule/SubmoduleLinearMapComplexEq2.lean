import Mathlib
set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.aux_sym_8701.AuxNs4929

theorem aux_eq_lem_16258 {A B H : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup H] [Module ℂ H] (V : A → B → Prop) (f : B → H) {b₀ : B}
    (z : V 0 b₀) (lin : ∀ (a : ℂ) ξ μ aux_sym_444 μ', V ξ μ → V aux_sym_444 μ' → ∃ ν, V (a • ξ + aux_sym_444) ν ∧ f ν = a • f μ + f μ')
    (un : ∀ μ μ', V 0 μ → V 0 μ' → f μ = f μ') : ∃ θ : A →ₗ[ℂ] H, ∀ ξ μ, V ξ μ → θ ξ = f μ := by
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := lin (-1) _ _ _ _ z z
  rw [neg_one_smul, neg_add_cancel] at aux_sym_9003 aux_sym_6212
  let Γ : Submodule ℂ (A × H) :=
    { carrier := {p | ∃ μ, V p.1 μ ∧ f μ = p.2}
      zero_mem' := ⟨o, aux_sym_9003, aux_sym_6212⟩
      add_mem' := fun ⟨μ, h, e⟩ ⟨μ', h', e'⟩ => by simpa [e, e'] using lin 1 _ _ _ _ h h'
      smul_mem' := fun a p ⟨μ, h, e⟩ => by simpa [e, aux_sym_6212] using lin a _ _ _ _ h aux_sym_9003 }
  obtain ⟨L, hL⟩ := (LinearMap.fst ℂ A H ∘ₗ Γ.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun ⟨p, μ, h, e⟩ q => Subtype.ext (Prod.ext q (e.symm.trans ((un _ _ ((show p.1 = 0 from q) ▸ h) aux_sym_9003).trans aux_sym_6212))))
  exact ⟨LinearMap.snd ℂ A H ∘ₗ Γ.subtype ∘ₗ L, fun ξ μ h =>
    congrArg (fun p : Γ => p.1.2) (LinearMap.congr_fun hL ⟨(ξ, f μ), μ, h, rfl⟩)⟩

theorem aux_sym_369 (ι : Type) [Fintype ι] : Nonempty (EuclideanSpace ℂ ι →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have h := (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)).orthonormal.comp e he
  generalize _ ∘ e = w at h
  let v := EuclideanSpace.basisFun ι ℂ
  exact ⟨(v.toBasis.constr ℂ w).isometryOfOrthonormal (v := v.toBasis) v.orthonormal
    (by rwa [show v.toBasis.constr ℂ w ∘ v.toBasis = w from funext fun i => v.toBasis.constr_basis ℂ w i])⟩

end aux_sym_7646.aux_sym_8701.AuxNs4929
