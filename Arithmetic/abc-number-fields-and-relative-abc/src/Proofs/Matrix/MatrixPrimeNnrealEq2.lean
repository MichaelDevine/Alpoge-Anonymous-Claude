import Proofs.WittVector.MeasureWittZmod

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem eval_eq_lem_32 {α L : Type} [Lattice L] [AuxStruct315 L] {f g : α → L}
    (h : ∀ x : aux_sym_7815 α, AuxStruct315.val (x.eval f) = AuxStruct315.val (x.eval g)) (x y : aux_sym_7815 α) :
    AuxStruct315.rel (x.eval f) (y.eval f) = AuxStruct315.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [aux_sym_7815.eval] at hxy
  simp only [AuxStruct315.rel, h x, hxy]

private theorem matrix_of_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    AuxNs564 (Matrix.of (aux_decl_863 dep p)) := by
  unfold AuxNs564
  have hrows : (fun α l => (Matrix.of (aux_decl_863 dep p) α l).coeff 0) =
      fun α => Pi.basisFun (aux_sym_7932 p) (G.AuxStruct196 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [aux_decl_863]
    · simp [aux_decl_863, hl]
  rw [hrows]
  exact (Pi.basisFun (aux_sym_7932 p) (G.AuxStruct196 dep)).linearIndependent

theorem aux_lem_31708 : auxDef_4871 := by
  intro hF hU ι _ _ dep n k hι h_step_32633 hk ε hε aux_sym_3785 h_step_40367 hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC aux_sym_5944 hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) aux_sym_5944 hw (fun i => i.elim)
  have hrel := eval_eq_lem_32 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (aux_decl_863 dep p) x hC aux_sym_5944 hw hE
    (matrix_of_prime_lem dep p))
  have hbase : evalDef_17 ξ Z w σ ⟨A, ε, hA, hε⟩ = evalDef_17 ξ E (aux_decl_863 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι h_step_32633 hk ε hε aux_sym_3785 h_step_40367 hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
