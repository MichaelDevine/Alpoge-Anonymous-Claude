module

public import Proofs.Measure.MeasureEventuallyFilter20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs811
open AuxNs6363 AuxStruct239 AuxNs2210

variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ]

theorem card_le_of_nnreal_lem {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : aux_sym_2804 (W.K Z (nnrealDef_68 o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.aux_sym_619) := by
  rw [AuxNs4291.aux_sym_9005, W.sum_lem_44 h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (nnrealDef_68 o t (α, j) : ℝ) * nnrealDef_68 o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [nnrealDef_68, aux_sym_10420, apply_ite NNReal.toReal, sq]
  have hκ := W.fld_2002.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, aux_sym_619]
  gcongr
  exacts [ht α, (o α).2]

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → auxDef_6683}

theorem dist_le_of_eventually_filter_lem (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P) (hz : ∀ α, AuxStruct14 R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.AuxNs212 A z) {α : σ} {X : auxDef_6683} (h' : R.AuxNs212 (Function.update A α X) z)
    (hc : R.aux_decl_141 (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (aux_sym_6035 : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.aux_sym_619 ≤ δ ^ 2) (hN : aux_sym_2804 (W.K A (nnrealDef_68 o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (nnrealDef_68 o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (nnrealDef_68 o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.AuxNs131 X (z α) := by simpa only [Function.update_self] using h'.aux_sym_10048 α
  have h_step_21241 := (dist_le_of_eventually_filter_lem_9 W (o α) hP hg (hz α) (h.aux_sym_10048 α) hX (k α) hc).trans hδ
  refine (W.dist_le_of_nnreal_lem_84 (o := o α) (of_eventually_filter_lem_12 hP) hg.1 (fun β => aux_sym_714 (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq h_step_21241 aux_sym_6035)).trans ?_
  gcongr

theorem dist_card_le_of_nnreal_lem_4 {𝔭 : aux_sym_360} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ

theorem dist_card_le_of_eventually_lem (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P)
    (hz : ∀ α, AuxStruct14 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.AuxNs212 (s.piecewise C A) z)
    (hc : ∀ α, R.aux_decl_141 (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (aux_sym_6035 : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.aux_sym_619 ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.aux_sym_619)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (nnrealDef_68 o fun α => k α))) (W.ν (.fin P) (W.K C (nnrealDef_68 o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine dist_card_le_of_nnreal_lem_4 W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine dist_le_of_eventually_filter_lem W hP hg hz o k (h s) h' ?_ aux_sym_6035 (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (card_le_of_nnreal_lem W (.aux_lem_28384 (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := aux_le_lem_4448 W
    gcongr
    exact hk α

theorem eventually_filter_le_lem_20 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have aux_sym_517 : 0 < θ := by positivity
  have h_step_28617 : θ ≤ 1 := min_le_left _ _
  have h_step_52820 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring

end aux_sym_4249.AuxNs1028.AuxNs811
