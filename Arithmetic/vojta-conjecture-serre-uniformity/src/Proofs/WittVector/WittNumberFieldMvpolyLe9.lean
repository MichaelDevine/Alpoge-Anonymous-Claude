import Proofs.General.AuxLemmas1228
import Proofs.NumberField.NumberFieldPolyFinrankLe25

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349 aux_sym_4249.AuxNs4096.aux_sym_9450

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem AuxStruct30.mono {Λ Λ' : ℝ} (hG : AuxStruct30 a N Λ G) (hΛ : Λ ≤ Λ') : AuxStruct30 a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem aux_le_lem_7761 (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem aux_sym_6537 (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem AuxNs6790.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : AuxNs6790 a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : AuxNs6790 a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  aux_sym_4420 := hz.aux_sym_4420.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (aux_le_lem_7761 a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem mvpoly_eval_eq_zero_of_ring_hom_lem {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* AuxNs265 p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (aux_sym_7793 G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (aux_sym_7793 (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (aux_sym_7793 G m₀ q)
  rw [aux_lem_14912, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem mem_of_witt_mvpoly_lem_7 {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (AuxNs265 p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 5 => n}
    (h₁ : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k) (h₂ : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (aux_sym_3790 p (fun _ : Fin 5 => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) * submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k) :
    P ∈ wittMvpolySubmoduleDef_24 p n k ρ u g τ γ 1 := by
  simp only [wittMvpolySubmoduleDef_24, aux_sym_5167.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem aux_le_lem_10065 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [aux_sym_4393, div_le_iff₀ hd, mul_comm]
  exact finrank_norm_le_lem x

end aux_sym_5167.aux_sym_10058
