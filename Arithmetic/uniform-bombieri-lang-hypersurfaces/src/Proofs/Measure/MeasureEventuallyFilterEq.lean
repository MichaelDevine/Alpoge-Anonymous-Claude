module

public import Proofs.Measure.MeasureCoprimeTendstoLe
public import Proofs.Measure.MeasureEventuallyFilter18

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs5060

open AuxStruct239

variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → auxDef_6683} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem aux_eq_lem_11502 (aux_sym_5944 : AuxStruct302 R Z) (hF : AuxStruct302 R F) (w : σ × Fin R.n → ℝ≥0) : aux_sym_2804 (W.K F w) = aux_sym_2804 (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, W.toAuxStruct239.sum_lem_44 aux_sym_5944, W.toAuxStruct239.sum_lem_44 hF]

omit [DecidableEq σ] in
theorem dist_sum_le_of_nnreal_lem_5 (hn : 0 < R.n) (hF : ∀ δ, R.AuxNs131 (F δ) (f δ)) (hi : R.AuxNs1924 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.aux_decl_53 (f δ)) (hu : R.aux_sym_3254 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * aux_sym_127 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toAuxStruct239.aux_sym_619 * dist x (W.K F w) ≤ W.D x := by
  have aux_sym_425 : AuxStruct302 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.sum_le_lem_107 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have aux_sym_10973 := AuxNs4291.dist_le_lem_287 (W.toAuxStruct239.ζ 1 (F δ)) (W.K F w) x
  rw [W.toAuxStruct239.eq_of_nnreal_lem_450 (hF δ), NNReal.coe_one, one_mul, AuxNs4291.aux_sym_876, W.toAuxStruct239.aux_eq_lem_12457 aux_sym_425,
    AuxNs4291.aux_sym_876, dist_comm] at aux_sym_10973
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem aux_decl_276 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ aux_sym_10856, R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w = s) (hn : aux_sym_2804 s = aux_sym_2804 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (aux_sym_127 R.n W.κ (fun j => w (α, j)) - aux_sym_127 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toAuxStruct239.aux_eq_lem_4009 h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := aux_sym_2804 (W.K Z w) with hN
  have aux_sym_6804 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, aux_sym_3679, aux_sym_5421⟩ := W.aux_sym_3201 Z z α γ w 𝔭 aux_sym_8036 aux_sym_5944 hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have aux_sym_600 : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at aux_sym_3679
  have aux_sym_10973 := W.toAuxStruct239.dist_le_lem_236 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.dist_fld_11 𝔭 _ h, ← hN] at aux_sym_10973
  have h_step_39376 := mul_le_mul_of_nonneg_left (aux_sym_10973.trans (mul_le_mul_of_nonneg_right aux_sym_3679 aux_sym_6804)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left aux_sym_3679 hC]

theorem eq_of_eventually_filter_lem_14 (hn : 0 < R.n) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (aux_sym_5944 : R.AuxNs212 Z z)
    (aux_sym_8036 : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (aux_sym_2965 : R.aux_decl_53 (z α) = R.aux_decl_53 (z γ)) (hdt : 𝔭.depth R ≤ R.aux_decl_53 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) {aux_sym_10856 : ℕ → ℝ} (hL : R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856)
    (h_step_45742 : R.aux_decl_53 aux_sym_10856 = R.aux_decl_53 (z γ) + 𝔭.depth R) {Y : auxDef_6683} {y : ℕ → ℝ} (hY : R.AuxNs131 Y y) (hy : R.aux_decl_53 y = R.aux_decl_53 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.aux_sym_198 (Z α) (Z γ))) (hi : R.AuxNs1924 F)
    (hu : R.aux_sym_3254 F (Function.update (Function.update (fun δ => R.aux_decl_53 (z δ)) γ (R.aux_decl_53 (z γ) - 𝔭.depth R)) α
      (R.aux_decl_53 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.aux_decl_53 (z δ)) γ (R.aux_decl_53 (z γ) - 𝔭.depth R)) α
    (R.aux_decl_53 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α aux_sym_10856
  have data : ∀ δ, R.AuxNs131 (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.aux_decl_53 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, h_step_45742.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne aux_sym_8036.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨aux_sym_5944.aux_sym_10048 δ, (aux_sym_5944.2.1 δ).aux_le_lem_8118.1, le_rfl⟩
  have aux_sym_425 : AuxStruct302 R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toAuxStruct239.aux_sym_619 :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine aux_decl_276 W h hd aux_sym_5944 aux_sym_8036 hz hw ⟨_, hL⟩ hK (aux_eq_lem_11502 W (AuxStruct302.aux_lem_28384 aux_sym_5944) aux_sym_425 w) hC fun x => ?_
  have low := dist_sum_le_of_nnreal_lem_5 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_lem_213 aux_sym_8036 (fun δ => R.aux_decl_53 (z δ)) _ _ aux_sym_2965, ← W.sum_eq_of_nnreal_lem_15 hn aux_sym_5944, ← ht] at low

end aux_sym_4249.AuxNs1028.AuxNs5060
