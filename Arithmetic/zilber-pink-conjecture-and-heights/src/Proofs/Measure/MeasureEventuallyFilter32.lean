module
public import Proofs.Measure.MeasureEventuallyFilterEq7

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
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ aux_sym_1782 α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : aux_sym_1782 α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, aux_sym_5944.1 δ i]
  have hc := h.comp hl (split aux_sym_8036).symm.toEmbedding
  rwa [aux_lem_7472 aux_sym_8036 L Y Z, aux_lem_7472 aux_sym_8036 p q fun δ => R.aux_decl_53 (z δ)] at hc

theorem eq_of_nnreal_lem_476 (hn : 0 < R.n) (h : (aux_sym_360.fin u).AuxNs149 R) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hP : R.AuxNs1888 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : aux_sym_1782 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + aux_sym_2745 u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, aux_sym_2965, -, h_step_45742⟩ := hP.aux_sym_3957
  have hi : R.AuxNs1924 (Function.update (Function.update Z γ (Z γ)) α (Z α + aux_sym_2745 u • Z γ)) := by
    have hs := aux_sym_5944.aux_lem_17768.aux_sym_4519 aux_sym_5944.1 aux_sym_8036 (β := 1) (χ := aux_sym_2745 u) (AuxNs6363.aux_lem_2524 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := aux_lem_4685 aux_sym_5944 aux_sym_8036 ((hP.log_lem_16 ()).1 ()) (aux_sym_5944.1 γ) hP.log_lem_23
  exact eq_of_eventually_filter_lem_14 W hn h hP.depth aux_sym_5944 aux_sym_8036 (hP.aux_sym_797.mono fun i hi => hi.ge) aux_sym_2965 hdt hw
    (hP.log_lem_16 ()) h_step_45742 (aux_sym_5944.aux_sym_10048 γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem eq_of_nnreal_lem_176 (hn : 0 < R.n) (h : (aux_sym_360.inf u).AuxNs149 R) (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ)
    (hP : R.AuxNs1888 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : aux_sym_1782 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : aux_sym_437 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (aux_sym_2745 u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, aux_sym_2965, h_step_45742, -⟩ := hP.aux_sym_3957
  have hL := hP.log_lem_7 ()
  set F := Function.update (Function.update Z γ (Z α)) α (aux_sym_2745 u • Z α + Z γ) with h_step_29193
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne aux_sym_8036.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.AuxNs1924 F := by
    have hc := aux_sym_5944.aux_lem_17768.comp aux_sym_5944.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.aux_sym_4519 (fun δ i => ?_) aux_sym_8036 (β := 1) (χ := aux_sym_2745 u) (AuxNs6363.aux_lem_2524 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne aux_sym_8036.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact aux_sym_5944.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact aux_sym_5944.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact aux_sym_5944.1 δ i
  have hFs : ∀ δ, ∃ y, R.AuxNs131 (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [h_step_29193, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [h_step_29193, Function.update_of_ne hα, Function.update_self]; exact aux_sym_5944.aux_sym_10048 α⟩
    · exact ⟨_, by rw [h_step_29193, Function.update_of_ne hα, Function.update_of_ne hγ]; exact aux_sym_5944.aux_sym_10048 δ⟩
  have e2 : (-aux_sym_2745 u) • F γ + (1 : auxDef_283) • F α = Z γ := by
    rw [h_step_29193, Function.update_of_ne aux_sym_8036.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have aux_sym_7858 : Function.update F γ ((-aux_sym_2745 u) • F γ + (1 : auxDef_283) • F α) =
      Function.update Z α (aux_sym_2745 u • Z α + Z γ) := by
    rw [e2, h_step_29193, Function.update_comm aux_sym_8036.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne aux_sym_8036.symm _ _).symm
  have hK : W.K (Function.update Z α (aux_sym_2745 u • Z α + Z γ)) w = W.K F w := by
    rw [← aux_sym_7858]
    refine W.aux_sym_10435 F γ α (-aux_sym_2745 u) 1 w aux_sym_8036.symm hFs hi h.2.1.aux_sym_191 (AuxNs6363.aux_lem_2524 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact aux_sym_5944.aux_sym_10048 γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := aux_lem_4685 aux_sym_5944 aux_sym_8036 (hL.1 ()) (aux_sym_5944.1 α) hP.log_lem_68
  exact eq_of_eventually_filter_lem_14 W hn h hP.depth aux_sym_5944 aux_sym_8036 (hP.aux_sym_797.mono fun i hi => hi.ge) aux_sym_2965 hdt hw
    hL h_step_45742 (aux_sym_5944.aux_sym_10048 α) aux_sym_2965 rfl hi hu hK

end aux_sym_4249.AuxNs1028.AuxNs5060
