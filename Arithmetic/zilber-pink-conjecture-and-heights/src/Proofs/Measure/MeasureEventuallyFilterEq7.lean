module
public import Proofs.Measure.MeasureCoprimeTendstoLe2
public import Proofs.Measure.MeasureEventuallyFilter36

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs5060

open AuxStruct239

variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → auxDef_6683} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem aux_eq_lem_11502 (aux_sym_5944 : AuxStruct302 R Z) (hF : AuxStruct302 R F) (w : σ × Fin R.n → ℝ≥0) : aux_sym_2804 (W.K F w) = aux_sym_2804 (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, AuxNs4291.aux_sym_9005, AuxNs4291.aux_sym_9005, W.toAuxStruct239.sum_lem_44 hF,
    W.toAuxStruct239.sum_lem_44 aux_sym_5944]

omit [DecidableEq σ] in
theorem dist_sum_le_of_nnreal_lem_5 (hn : 0 < R.n) (hF : ∀ δ, R.AuxNs131 (F δ) (f δ)) (hi : R.AuxNs1924 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.aux_decl_53 (f δ)) (hu : R.aux_sym_3254 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * aux_sym_127 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toAuxStruct239.aux_sym_619 * dist x (W.K F w) ≤ W.D x := by
  have aux_sym_9871 : AuxStruct302 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * aux_sym_127 R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.toAuxStruct239.aux_sym_619 * dist x (W.K F w)) ≤ t δ * aux_sym_6129 x (W.toAuxStruct239.ζ 1 (F δ)) := by
    intro δ
    have hm := W.toAuxStruct239.aux_eq_lem_12457 aux_sym_9871 w δ
    have hl := AuxNs4291.dist_le_lem_287 (W.toAuxStruct239.ζ 1 (F δ)) (W.K F w) x
    rw [W.toAuxStruct239.eq_of_nnreal_lem_450 (hF δ) 1, NNReal.coe_one, one_mul, AuxNs4291.aux_sym_876 _ (W.K F w), hm,
      AuxNs4291.aux_sym_876, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.toAuxStruct239.aux_sym_619 * dist x (W.K F w) =
      ∑ δ, t δ * (√W.toAuxStruct239.aux_sym_619 * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.sum_le_lem_107 hn hF ht hu x]

theorem aux_decl_276 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ aux_sym_10856, R.AuxNs131 (𝔭.aux_sym_198 (Z α) (Z γ)) aux_sym_10856)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.aux_sym_198 (Z α) (Z γ))) w = s) (hn : aux_sym_2804 s = aux_sym_2804 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (aux_sym_127 R.n W.κ (fun j => w (α, j)) - aux_sym_127 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := aux_sym_2804 (W.K Z w) with hN
  have aux_sym_6804 : 0 ≤ N := dist_nonneg
  have h_step_20257 : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.dist_fld_11 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.aux_sym_5047 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, aux_sym_5024⟩ := W.aux_sym_3201 Z z α γ w 𝔭 aux_sym_8036 aux_sym_5944 hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.aux_sym_2541 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.aux_sym_5405 𝔭 x h, W.aux_sym_5405 𝔭 s h, h_step_20257] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx aux_sym_6804) hd.le
    have aux_sym_10146 : 𝔭.depth R * (W.aux_sym_5047 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.aux_sym_5047 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.aux_sym_5047 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.dist_fld_8 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [h_step_20257, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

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
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α aux_sym_10856 with hf
  set t := Function.update (Function.update (fun δ => R.aux_decl_53 (z δ)) γ (R.aux_decl_53 (z γ) - d)) α (R.aux_decl_53 (z γ) + d)
    with htd
  have hFs : ∀ δ, R.AuxNs131 (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using aux_sym_5944.aux_sym_10048 δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.aux_decl_53 (f δ) := by
    intro δ
    have h0 := (aux_sym_5944.2.1 γ).aux_le_lem_8118.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, h_step_45742]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(aux_sym_5944.2.1 δ).aux_le_lem_8118.1, le_rfl⟩
  have aux_sym_9871 : AuxStruct302 R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine aux_decl_276 W h hd aux_sym_5944 aux_sym_8036 hz hw ⟨aux_sym_10856, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.toAuxStruct239.aux_sym_619)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact aux_eq_lem_11502 W (AuxStruct302.aux_lem_28384 aux_sym_5944) aux_sym_9871 w
  · have h_step_42453 := dist_sum_le_of_nnreal_lem_5 W hn hFs hi ht hu w x
    have hsum := sum_lem_213 aux_sym_8036 (fun δ => R.aux_decl_53 (z δ))
      (fun δ => aux_sym_127 R.n W.κ (fun j => w (δ, j))) d aux_sym_2965
    rw [← htd] at hsum
    have h_step_23481 := W.sum_eq_of_nnreal_lem_15 hn aux_sym_5944 w
    rw [hK]
    linarith

end aux_sym_4249.AuxNs1028.AuxNs5060
