import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe
import Proofs.AbelianHeights.AllDegreesFormFinrankLe206

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem WittSubspaceNs84.mono {Λ Λ' : ℝ} (hG : WittSubspaceNs84 a N Λ G) (hΛ : Λ ≤ Λ') : WittSubspaceNs84 a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem prime_spectrum_log_le_lem_2 (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem core_arithmetic_le_lem_4040 (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem PolynomialRingsNs2298.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : PolynomialRingsNs2298 a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : PolynomialRingsNs2298 a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  witt_subspace_prop_of_exp_tot_deg_lem := hz.witt_subspace_prop_of_exp_tot_deg_lem.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (prime_spectrum_log_le_lem_2 a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem mvpoly_poly_eq_zero_lem_172 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittSubspaceNs46 p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (rho G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (rho (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (rho G m₀ q)
  rw [mvpoly_poly_eq_lem_1212, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem witt_subspace_prop_of_witt_mvpoly_lem_60 {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (WittSubspaceNs46 p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin 5 => n}
    (h₁ : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) (h₂ : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (threeSiteGhzOrWittVar p (fun _ : Fin 5 => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) * IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) :
    P ∈ submoduleMvpolyPolyDef_8 p n k ρ u g τ γ 1 := by
  simp only [submoduleMvpolyPolyDef_8, Arithmetic2.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem finrank_le_lem_330 (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [logNorm, div_le_iff₀ hd, mul_comm]
  exact finrank_le_lem_26 x

end Arithmetic2.AllDegreesForm
