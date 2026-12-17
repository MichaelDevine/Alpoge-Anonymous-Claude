module

public import Proofs.Measure.MeasureEventuallyFilterLe28

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1547
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : AuxNs6363} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → auxDef_6683} {z : ρ → ℕ → ℝ}

theorem of_eventually_filter_lem_39 (h : R.AuxNs212 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.AuxNs131 (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.AuxNs212 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (AuxNs6363.of_exp_lem_6 h α f hf ⟨1, AuxNs6363.AuxNs803.mono' hs.aux_sym_277 (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ aux_sym_5952, ← Real.exp_log aux_sym_5952, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem of_eventually_filter_lem_16 (h : R.AuxNs212 V z) {α γ : ρ} (aux_sym_8036 : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.AuxNs212 (update V α (V α + V γ)) z :=
  of_eventually_filter_lem_39 h α (fun _ x => x γ) (fun _ _ _ e => e γ aux_sym_8036.symm) (h.aux_sym_10048 γ) hle

theorem eq_of_nnreal_lem_330 (W : AuxStruct239 R) (h : AuxStruct239.AuxStruct302 R V) {α γ : ρ} (aux_sym_8036 : α ≠ γ)
    (hs : ∃ s, R.AuxNs131 (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, aux_sym_5807 (fun j => b (α, j)) l ≤ aux_sym_5807 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.aux_sym_10435 V α γ 1 1 b aux_sym_8036 h.1 h.2 (AuxNs6363.aux_lem_2524 1) (AuxNs6363.aux_lem_2524 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure AuxNs6858 (R : AuxNs6363) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  fld_1741 : α ≠ p
  fld_1082 : α ≠ q
  aux_sym_9315 : α ≠ γ
  aux_sym_9366 : p ≠ q
  aux_sym_576 : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem eventually_filter_le_lem_37 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1).mono fun _ aux_sym_5952 => Real.log_nonneg aux_sym_5952

theorem of_eventually_filter_lem_34 {x y w : ℕ → ℝ} (hy : R.AuxNs2477 y) (hw : R.AuxNs2477 w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.AuxNs2477 x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem AuxNs6858.aux_lem_23510 (s : AuxNs6858 R u z α p q γ) (h : R.AuxNs212 V z) : R.AuxNs2477 fun i => z p i + Real.log (u i) := by
  refine of_eventually_filter_lem_34 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, eventually_filter_le_lem_37] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem AuxNs6858.aux_sym_3399 (s : AuxNs6858 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, eventually_filter_le_lem_37] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem AuxNs6858.aux_sym_10048 (s : AuxNs6858 R u z α p q γ) (hu : (aux_sym_360.inf u).AuxNs149 R) (h : R.AuxNs212 V z) :
    R.AuxNs131 (aux_sym_2745 u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.aux_sym_9366, absurd e.symm s.aux_sym_9366, rfl]⟩
  have aux_sym_1882 : R.AuxNs1888 (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → auxDef_6683) (z p) (z q) Empty.elim u :=
    { aux_sym_662 := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      aux_sym_797 := s.pair.mono fun _ h => h.1
      aux_sym_7049 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      fld_1301 := h.2.1 q
      size := s.aux_lem_23510 h }
  exact aux_sym_1882.log_lem_7 ()

theorem AuxNs6858.aux_lem_32177 (s : AuxNs6858 R u z α p q γ) (hu : (aux_sym_360.inf u).AuxNs149 R) (h : R.AuxNs212 V z) :
    R.AuxNs212 (update V α (V α + (aux_sym_2745 u • V p + V q))) z :=
  of_eventually_filter_lem_39 h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.fld_1741.symm, e q s.fld_1082.symm])
    (s.aux_sym_10048 hu h) s.top

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem aux_eq_lem_8472 (hn : 0 < R.n) (hu : (aux_sym_360.inf u).AuxNs149 R) (s : AuxNs6858 R u z α p q γ) (h : R.AuxNs212 V z)
    (hpq : aux_sym_437 (fun j => w (p, j)) fun j => w (q, j)) (h_step_3941 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (aux_sym_2745 u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.aux_lem_32177 hu h
  have aux_sym_7863 := W.eq_of_eventually_filter_lem_23 hn hu (hu.2.2 u rfl) h s.aux_sym_9366 s.pair (s.aux_lem_23510 h) w hpq
  have back := W.eq_of_eventually_filter_lem_23 hn hu (hu.2.2 u rfl) h' s.aux_sym_9366 s.pair (s.aux_lem_23510 h) w hpq
  have aux_sym_425 : AuxStruct239.AuxStruct302 R (update V p (aux_sym_2745 u • V p + V q)) := by
    have := (AuxStruct239.AuxStruct302.aux_lem_28384 h).aux_sym_4519 s.aux_sym_9366 (β := aux_sym_2745 u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.aux_sym_10048 hu h⟩
    simpa only [one_smul] using this
  have flat := eq_of_nnreal_lem_330 W.toAuxStruct239 aux_sym_425 s.fld_1741 (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.fld_1741] using h'.aux_sym_10048 α⟩ fun l => by simp only [h_step_3941, le_refl]
  simp only [aux_sym_360.aux_sym_198, update_of_ne s.fld_1741.symm, update_of_ne s.fld_1082.symm] at aux_sym_7863 back
  rw [update_self, update_of_ne s.fld_1741, update_comm s.fld_1741.symm] at flat
  rw [← back, flat, aux_sym_7863]

theorem aux_eq_lem_5911 (hn : 0 < R.n) (hu : (aux_sym_360.inf u).AuxNs149 R) (s : AuxNs6858 R u z α p q γ) (h : R.AuxNs212 V z)
    (hpq : aux_sym_437 (fun j => w (p, j)) fun j => w (q, j)) (h_step_3941 : ∀ j, w (α, j) = w (p, j))
    (h_step_13220 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → auxDef_6683}, R.AuxNs212 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    eq_of_nnreal_lem_330 W.toAuxStruct239 (.aux_lem_28384 h') s.aux_sym_576
      ⟨_, by simpa only [update_self] using (of_eventually_filter_lem_16 h' s.aux_sym_576 s.low).aux_sym_10048 q⟩ fun l => by simp only [h_step_13220, le_refl]
  have h' := of_eventually_filter_lem_16 h s.aux_sym_9315 s.aux_sym_3399
  rw [← aux_eq_lem_8472 W hn hu s h' hpq h_step_3941, ← low (s.aux_lem_32177 hu h'), ← low h,
    ← aux_eq_lem_8472 W hn hu s (of_eventually_filter_lem_16 h s.aux_sym_576 s.low) hpq h_step_3941]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.fld_1741.symm, update_of_ne s.fld_1082.symm, update_of_ne s.aux_sym_9315.symm,
    update_of_ne s.fld_1082, update_of_ne s.aux_sym_9366, update_comm s.fld_1082]
  congr 1
  abel

end aux_sym_4249.AuxNs1028.AuxNs1547
