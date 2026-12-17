module
public import Proofs.Measure.MeasureEventuallyFilter31

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1547
open Function (update update_of_ne)

variable {R : AuxNs6363} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def aux_decl_2 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : AuxStruct239 R) {V : σ ⊕ Fin m × Fin 2 → auxDef_6683}

theorem eq_of_nnreal_lem_103 (h : AuxStruct239.AuxStruct302 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a := by
  rw [W.aux_sym_3356 V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])]
  rfl

theorem sum_eq_of_nnreal_lem_10 (h : AuxStruct239.AuxStruct302 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    aux_sym_6129 (W.K V (aux_decl_2 σ y l)) (W.K V (aux_decl_2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.sum_lem_44 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ aux_sym_8036 => by simp [aux_decl_2, aux_sym_8036]) (by simp)]
  split_ifs with hl <;> simp [aux_decl_2, hl]

theorem eq_of_nnreal_lem_463 [DecidableEq σ] {α : σ} {Z : auxDef_6683} (h : AuxStruct239.AuxStruct302 R V) (h' : AuxStruct239.AuxStruct302 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (aux_decl_2 σ y l) = W.K V (aux_decl_2 σ y l) :=
  W.aux_eq_lem_13452 h' h _ fun β hβ => by
    rcases β with β | k
    · simp [aux_decl_2] at hβ
    · exact update_of_ne (by simp) _ _

noncomputable def logDef_23 (R : AuxNs6363) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem of_eventually_filter_lem_40 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.AuxNs2477 (logDef_23 R w' b) := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨(hw'.1.and (eventually_filter_le_lem_37 (R := R))).mono fun i ⟨h, aux_sym_5952⟩ => ?_, c, hc,
    ((h2.and (eventually_filter_le_lem_37 (R := R))).and hwc).mono fun i ⟨⟨h, aux_sym_5952⟩, h'⟩ => ?_⟩
  · fin_cases b <;> simp [logDef_23] <;> linarith
  · have := Real.log_natCast_nonneg (u i)
    fin_cases b <;> simp [logDef_23] <;> linarith

omit [Fintype σ] in
theorem of_eventually_filter_lem_14 {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (aux_sym_8036 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    AuxNs6858 R u (Sum.elim z fun k : Fin m × Fin 2 => logDef_23 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) := by
  refine ⟨by simp, by simp, by simpa using aux_sym_8036, by simp, by simp, ?_, ?_, ?_⟩
  · filter_upwards [h1, eventually_filter_le_lem_37 (R := R)] with i h aux_sym_5952
    simp [logDef_23]
    constructor <;> linarith
  · filter_upwards [h2, eventually_filter_le_lem_37 (R := R)] with i h aux_sym_5952
    simp [logDef_23]
    linarith
  · exact Filter.Eventually.of_forall fun i => by simp [logDef_23]

end aux_sym_4249.AuxNs1028.AuxNs1547
