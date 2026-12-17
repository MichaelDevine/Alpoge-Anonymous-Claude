module

public import Proofs.Measure.MeasureEventuallyFilter3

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

theorem eq_of_nnreal_lem_103 (h : AuxStruct239.AuxStruct302 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.aux_sym_3356 V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem sum_eq_of_nnreal_lem_10 (h : AuxStruct239.AuxStruct302 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    aux_sym_6129 (W.K V (aux_decl_2 σ y l)) (W.K V (aux_decl_2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.sum_lem_44 h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [aux_decl_2, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [aux_decl_2, e]

theorem eq_of_nnreal_lem_463 [DecidableEq σ] {α : σ} {Z : auxDef_6683} (h : AuxStruct239.AuxStruct302 R V) (h' : AuxStruct239.AuxStruct302 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (aux_decl_2 σ y l) = W.K V (aux_decl_2 σ y l) :=
  W.aux_eq_lem_13452 h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def logDef_23 (R : AuxNs6363) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem of_eventually_filter_lem_40 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.AuxNs2477 (logDef_23 R w' b) := by
  refine of_eventually_filter_lem_34 hw' hw ?_
  filter_upwards [h2, eventually_filter_le_lem_37] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [logDef_23, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem of_eventually_filter_lem_14 {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (aux_sym_8036 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    AuxNs6858 R u (Sum.elim z fun k : Fin m × Fin 2 => logDef_23 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  fld_1741 := Sum.inl_ne_inr
  fld_1082 := Sum.inl_ne_inr
  aux_sym_9315 := Sum.inl_injective.ne aux_sym_8036
  aux_sym_9366 := by simp
  aux_sym_576 := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, eventually_filter_le_lem_37] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, eventually_filter_le_lem_37] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end aux_sym_4249.AuxNs1028.AuxNs1547
