import Proofs.MatrixLinear.MatrixLinearNs1342MvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 h_step_hyp_53002 : Set (IsMvpolyPolyEqPred104 r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (IsMvpolyPolyEqPred104 r)} (a : 𝓜 ⊆ h_step_hyp_53002) (b : ∀ μ ∈ h_step_hyp_53002, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : IsMvpolyPolyEqPred104 r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ h_step_hyp_53002, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem CoreArithmeticNs3552.pm (t : CoreArithmeticNs3552 A 𝓜 I I' β) : CoreArithmeticNs3552 A h_step_hyp_53002 I I' β := ⟨t.sub, fun v m => (t.IsAbsExistsPred256 v m).imp_right (And.imp_left fun h =>
  MatrixLinearNs1342.pm b h (by simp)), fun i v => MatrixLinearNs1342.pm b (t.core_arithmetic_eq_of_matrix_lem_476 i v) (by simp), fun v => MatrixLinearNs1342.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem AbelianHeightsNs136.pm (t : AbelianHeightsNs136 A 𝓜) : AbelianHeightsNs136 A h_step_hyp_53002 :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.matrix_linear_le_lem_368.pm a b, MatrixLinearNs1342.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.sum_eq_lem_2258 i
      ⟨n, g, β', c.pm a b, d.matrix_linear_le_lem_378, d.ex, d.sep, MatrixLinearNs1342.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end PureShimura.MatrixLinearNs1342
