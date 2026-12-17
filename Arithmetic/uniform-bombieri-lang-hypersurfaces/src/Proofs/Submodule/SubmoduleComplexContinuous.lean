import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (aux_sym_1914)

private lemma aux_lem_19057 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_lem_32 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n)
    (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => aux_sym_1914 (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma continuous_of_complex_lem_22 {X ι : Type} [TopologicalSpace X] [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (aux_sym_273 s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

theorem aux_lem_33390 : auxDef_5094 := by
  intro aux_sym_8186 common comb finite aux_sym_889 h_step_52121 limit n d N c X _ U y κ T σ a hU hy hA
  refine ⟨⟨c, hA.free⟩, finite n d N c X U y κ T σ a hU hy hA, aux_sym_889 n d N c X U y κ T σ a hU hy hA,
    ⟨c * (n + 2), fun v k r s hk hs => ?_⟩⟩
  obtain ⟨C, hC⟩ := h_step_52121 n d N c X U y κ T σ a hU hy hA v k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have aux_sym_8886 := aux_sym_8186.aux_sym_8886 n X U hU.1
  have dense : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} :=
    (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X id 1 (aux_lem_19057 U)
  have aux_sym_939 : U.AuxNs627 fun x => U.aux_sym_113 y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x := by
    have h₁ := (comb n d N c X U y κ T σ a hU hy hA v).1
    have h₂ := (comb n d N c X U y κ T σ a hU hy hA (1, 0, 0)).1
    have e : (fun x => U.aux_sym_113 y κ v x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) =
        U.aux_sym_113 y κ v + ((c * (n + 2) : ℕ) : ℝ) • U.aux_sym_113 y κ (1, 0, 0) := by
      funext x
      simp [aux_sym_2191.aux_sym_113]
    rw [e]
    exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ _ h₂)
  have cont : ContinuousOn (fun x => aux_sym_273 s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    ((continuous_of_complex_lem_22 fun i => aux_sym_8886.2.2.2.2.2.1 _ (hs i).1).rpow_const fun _ _ => Or.inr (by positivity)).mul
      ((continuousOn_const.mul (continuous_lem_32 U aux_sym_8886.1)).rexp)
  exact limit n X U _ _ _ C hU.1 aux_sym_939 cont (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀ ⟨hx₀, dense hx₀⟩

end aux_sym_5167.aux_sym_7962.aux_sym_279
