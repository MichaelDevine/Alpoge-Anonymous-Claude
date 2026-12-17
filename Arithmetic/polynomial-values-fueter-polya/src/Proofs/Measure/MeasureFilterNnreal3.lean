module

public import Proofs.Measure.MeasureEventuallyFilterEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs5060

open AuxStruct239

variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem aux_lem_4685 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {L Y : auxDef_6683} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.aux_sym_3254 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : aux_sym_1782 α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.aux_decl_53 (z δ)))) :
    R.aux_sym_3254 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.aux_decl_53 (z δ)) γ q) α p) := by
  rw [← aux_lem_7472 aux_sym_8036, ← aux_lem_7472 aux_sym_8036]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, aux_sym_5944.1 δ]

theorem eq_of_nnreal_lem_476 (hn : 0 < R.n) (h : (aux_sym_360.fin u).AuxNs149 R) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hP : R.AuxNs1888 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : aux_sym_1782 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + aux_sym_2745 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, aux_sym_2965, -, h_step_45742⟩ := hP.aux_sym_3957
  have hL := hP.log_lem_16 ()
  have aux_sym_425 := (AuxStruct302.aux_lem_28384 aux_sym_5944).aux_sym_4519 aux_sym_8036 (β := 1) (χ := aux_sym_2745 u) (AuxNs6363.aux_lem_2524 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at aux_sym_425
  refine eq_of_eventually_filter_lem_14 W hn h hP.depth aux_sym_5944 aux_sym_8036 (hP.aux_sym_797.mono fun _ h => h.ge) aux_sym_2965 hdt hw hL h_step_45742 (aux_sym_5944.aux_sym_10048 γ) rfl
    (by rw [Function.update_eq_self]; rfl) aux_sym_425.2 ?_ rfl
  have un := aux_lem_4685 aux_sym_5944 aux_sym_8036 (hL.1 ()) (aux_sym_5944.1 γ) hP.log_lem_23
  rwa [Function.update_eq_self] at un

theorem eq_of_nnreal_lem_176 (hn : 0 < R.n) (h : (aux_sym_360.inf u).AuxNs149 R) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hP : R.AuxNs1888 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : aux_sym_1782 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (aux_sym_2745 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, aux_sym_2965, h_step_45742, -⟩ := hP.aux_sym_3957
  have hL := hP.log_lem_7 ()
  have aux_sym_425 : AuxStruct302 R (Function.update (Function.update Z γ (Z α)) α (aux_sym_2745 u • Z α + Z γ)) := by
    have aux_sym_6942 := ((AuxStruct302.aux_lem_28384 aux_sym_5944).comp (Equiv.swap α γ).toEmbedding).aux_sym_4519 aux_sym_8036 (β := 1) (χ := aux_sym_2745 u)
      (AuxNs6363.aux_lem_2524 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert aux_sym_6942 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, aux_sym_8036.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine eq_of_eventually_filter_lem_14 W hn h hP.depth aux_sym_5944 aux_sym_8036 (hP.aux_sym_797.mono fun _ h => h.ge) aux_sym_2965 hdt hw hL h_step_45742 (aux_sym_5944.aux_sym_10048 α) aux_sym_2965
    rfl aux_sym_425.2 (aux_lem_4685 aux_sym_5944 aux_sym_8036 (hL.1 ()) (aux_sym_5944.1 α) hP.log_lem_68) ?_
  have aux_sym_4519 := W.aux_sym_10435 _ γ α (-aux_sym_2745 u) 1 w aux_sym_8036.symm aux_sym_425.1 aux_sym_425.2 h.2.1.aux_sym_191 (AuxNs6363.aux_lem_2524 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [aux_sym_8036.symm] using aux_sym_5944.aux_sym_10048 γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) aux_sym_4519
  rw [Function.update_comm aux_sym_8036, Function.update_idem]
  simp [aux_sym_8036.symm, aux_sym_360.aux_sym_198]

end aux_sym_4249.AuxNs1028.AuxNs5060
