import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix57

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 h_step_46924 : Set (aux_sym_8101 r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (aux_sym_8101 r)} (a : 𝓜 ⊆ h_step_46924) (b : ∀ μ ∈ h_step_46924, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : aux_sym_8101 r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ h_step_46924, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem aux_sym_9729.pm (t : aux_sym_9729 A 𝓜 I I' β) : aux_sym_9729 A h_step_46924 I I' β := ⟨t.sub, fun v m => (t.aux_sym_7321 v m).imp_right (And.imp_left fun h =>
  aux_sym_5183.pm b h (by simp)), fun i v => aux_sym_5183.pm b (t.aux_sym_5807 i v) (by simp), fun v => aux_sym_5183.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem aux_sym_2427.pm (t : aux_sym_2427 A 𝓜) : aux_sym_2427 A h_step_46924 :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.aux_sym_1771.pm a b, aux_sym_5183.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.aux_sym_9570 i
      ⟨n, g, β', c.pm a b, d.aux_sym_1814, d.ex, d.sep, aux_sym_5183.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end aux_sym_6671.aux_sym_5183
