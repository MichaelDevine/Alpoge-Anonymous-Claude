module
public import Proofs.Measure.MeasureEventuallyFilterEq8

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1547
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : AuxNs6363} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → auxDef_6683} {z : ρ → ℕ → ℝ}

theorem of_eventually_filter_lem_39 (h : R.AuxNs212 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i,
    DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.AuxNs131 (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.AuxNs212 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (AuxNs6363.of_exp_lem_6 h α f hf ⟨1, AuxNs6363.AuxNs803.mono'
    (AuxNs6363.AuxNs131.aux_sym_277 hs) (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  have : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ aux_sym_5952, ← Real.exp_log aux_sym_5952, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun _ hω => lt_of_le_of_lt this hω

theorem of_eventually_filter_lem_16 (h : R.AuxNs212 V z) {α γ : ρ} (aux_sym_8036 : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.AuxNs212 (update V α (V α +
        V γ)) z :=
  of_eventually_filter_lem_39 h α (fun _ x => x γ) (fun _ _ _ hx => hx γ aux_sym_8036.symm) (AuxNs6363.AuxNs212.aux_sym_10048 h γ)
      hle

theorem eq_of_nnreal_lem_330 (W : AuxStruct239 R) (h : AuxStruct239.AuxStruct302 R V) {α γ : ρ} (aux_sym_8036 : α ≠ γ)
    (hs : ∃ s, R.AuxNs131 (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, aux_sym_5807 (fun j => b (α, j)) l ≤ aux_sym_5807 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  simpa only [one_smul] using W.aux_sym_10435 V α γ 1 1 b aux_sym_8036 h.1 h.2 (AuxNs6363.aux_lem_2524 1)
    (AuxNs6363.aux_lem_2524 1) (.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb

structure AuxNs6858 (R : AuxNs6363) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  fld_1741 : α ≠ p
  fld_1082 : α ≠ q
  aux_sym_9315 : α ≠ γ
  aux_sym_9366 : p ≠ q
  aux_sym_576 : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) +
      Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem eventually_filter_le_lem_37 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1).mono fun _ hi => Real.log_nonneg hi

theorem of_eventually_filter_lem_34 {x y w : ℕ → ℝ} (hy : R.AuxNs2477 y) (hw : R.AuxNs2477 w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.AuxNs2477 x := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hwc, h] with i h1 h2 using h2.2.trans h1

omit [DecidableEq ρ] in
theorem AuxNs6858.aux_lem_23510 (s : AuxNs6858 R u z α p q γ) (h : R.AuxNs212 V z) : R.AuxNs2477 fun i => z p i +
    Real.log (u i) := by
  refine of_eventually_filter_lem_34 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, eventually_filter_le_lem_37 (R := R)] with i h1 aux_sym_5952
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  constructor <;> linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem AuxNs6858.aux_sym_3399 (s : AuxNs6858 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤
    z α i := by
  filter_upwards [s.pair, s.top, s.low, eventually_filter_le_lem_37 (R := R)] with i h1 h2 h3 aux_sym_5952
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  linarith [h1.1]

omit [DecidableEq ρ] in
theorem AuxNs6858.aux_sym_10048 (s : AuxNs6858 R u z α p q γ) (hu : (aux_sym_360.inf u).AuxNs149 R) (h : R.AuxNs212 V z) :
    R.AuxNs131 (aux_sym_2745 u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ (Unit ⊕ Empty) ↪ ρ :=
    ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
      rintro (_ | _ | x) (_ | _ | y) hx <;>
        first | rfl | exact absurd hx s.aux_sym_9366 | exact absurd hx.symm s.aux_sym_9366 | exact x.elim | exact
            y.elim⟩
  have hc := h.comp e
  have hP : R.AuxNs1888 (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty →
      auxDef_6683) (z p) (z q) Empty.elim u :=
    { aux_sym_662 := by
        convert hc using 1 <;> funext x <;> rcases x with _ | _ | x <;> first | rfl | exact x.elim
      aux_sym_797 := s.pair.mono fun _ hi => hi.1
      aux_sym_7049 := by filter_upwards [hu.1, s.pair] with i h1 h2 using ⟨h1, h2.2⟩
      depth := hu.2.2 u rfl
      fld_1301 := h.2.1 q
      size := s.aux_lem_23510 h }
  exact hP.log_lem_7 ()

theorem AuxNs6858.aux_lem_32177 (s : AuxNs6858 R u z α p q γ) (hu : (aux_sym_360.inf u).AuxNs149 R) (h : R.AuxNs212 V z) :
    R.AuxNs212 (update V α (V α + (aux_sym_2745 u • V p + V q))) z :=
  of_eventually_filter_lem_39 h α (fun i x => (u i : ℤ) * x p + x q)
    (fun _ _ _ hx => by simp only [hx p s.fld_1741.symm, hx q s.fld_1082.symm]) (s.aux_sym_10048 hu h) s.top

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem aux_eq_lem_8472 (hn : 0 < R.n) (hu : (aux_sym_360.inf u).AuxNs149 R) (s : AuxNs6858 R u z α p q γ) (h : R.AuxNs212 V z)
    (hpq : aux_sym_437 (fun j => w (p, j)) fun j => w (q, j)) (h_step_3941 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (aux_sym_2745 u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have hV' := s.aux_lem_32177 hu h
  have e1 := AuxNs2914.eq_of_eventually_filter_lem_23 W hn hu (hu.2.2 u rfl) h s.aux_sym_9366 s.pair (s.aux_lem_23510 h) w hpq
  have e2 := AuxNs2914.eq_of_eventually_filter_lem_23 W hn hu (hu.2.2 u rfl) hV' s.aux_sym_9366 s.pair (s.aux_lem_23510 h) w hpq
  rw [update_of_ne s.fld_1741.symm, update_of_ne s.fld_1082.symm] at e2
  change W.ν _ (W.K (update V p (aux_sym_2745 u • V p + V q)) w) = _ at e1
  change W.ν _ (W.K (update _ p (aux_sym_2745 u • V p + V q)) w) = _ at e2
  have hG : AuxStruct239.AuxStruct302 R (update V p (aux_sym_2745 u • V p + V q)) := by
    simpa only [one_smul] using AuxStruct239.AuxStruct302.aux_sym_4519 (AuxStruct239.AuxStruct302.aux_lem_28384 h) s.aux_sym_9366 (β := aux_sym_2745 u) (χ :=
        1)
      hu.2.1 (hu.1.mono fun i (hi : 2 ≤ u i) => by simp only [aux_sym_2745]; omega) ⟨_,
          by rw [one_smul]; exact s.aux_sym_10048 hu h⟩
  have aux_sym_7858 := eq_of_nnreal_lem_330 W.toAuxStruct239 hG s.fld_1741 ⟨z α, by
    rw [update_of_ne s.fld_1741, update_self]
    simpa using AuxNs6363.AuxNs212.aux_sym_10048 hV' α⟩
    (b := w) (fun l => by simp only [h_step_3941, le_refl])
  rw [update_of_ne s.fld_1741, update_self, update_comm s.fld_1741.symm] at aux_sym_7858
  rw [← e2, aux_sym_7858, e1]

theorem aux_eq_lem_5911 (hn : 0 < R.n) (hu : (aux_sym_360.inf u).AuxNs149 R) (s : AuxNs6858 R u z α p q γ) (h : R.AuxNs212 V z)
    (hpq : aux_sym_437 (fun j => w (p, j)) fun j => w (q, j)) (h_step_3941 : ∀ j, w (α, j) = w (p, j))
    (h_step_13220 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have hA := of_eventually_filter_lem_16 h s.aux_sym_9315 s.aux_sym_3399
  have hV₁ := of_eventually_filter_lem_16 h s.aux_sym_576 s.low
  have hsq : R.AuxNs131 (V q + V γ) (z q) := by simpa using AuxNs6363.AuxNs212.aux_sym_10048 hV₁ q
  rw [← aux_eq_lem_8472 W hn hu s hA hpq h_step_3941,
    ← eq_of_nnreal_lem_330 W.toAuxStruct239 (AuxStruct239.AuxStruct302.aux_lem_28384 (s.aux_lem_32177 hu hA)) s.aux_sym_576
      ⟨z q, by simpa [update_of_ne s.fld_1082.symm, update_of_ne s.aux_sym_9315.symm] using hsq⟩ (fun l => by simp
          only [h_step_13220, le_refl]),
    ← eq_of_nnreal_lem_330 W.toAuxStruct239 (AuxStruct239.AuxStruct302.aux_lem_28384 h) s.aux_sym_576 ⟨z q, hsq⟩ (fun l => by simp only [h_step_13220,
        le_refl]),
    ← aux_eq_lem_8472 W hn hu s hV₁ hpq h_step_3941]
  congr 2
  funext δ i ω
  by_cases h_step_32480 : δ = α
  · subst h_step_32480
    simp [update_of_ne, s.fld_1082, s.aux_sym_9366, s.fld_1082.symm, s.fld_1741.symm]
    ring
  by_cases h_step_28904 : δ = q
  · subst h_step_28904
    simp [update_of_ne, s.fld_1082, s.fld_1082.symm, s.aux_sym_9315.symm]
  simp [update_of_ne, h_step_32480, h_step_28904]

end aux_sym_4249.AuxNs1028.AuxNs1547
