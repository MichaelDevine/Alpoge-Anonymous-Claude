module

public import Proofs.Convex.ConvexMeasurableMeasureEq2

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs4004
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem matrix_option_eq_zero_lem (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : aux_sym_3844.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → AuxStruct26.Sub.aux_decl_369 v (fun k => (a k).elim ⊤ (auxDef_2234 y)) =
        matrixISupDef_2 v' fun k => (a' k).elim ⊤ (auxDef_2234 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := aux_lem_21216.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← eq_of_matrix_lem_784]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, auxDef_2234, hy x hx, aux_sym_6440.aux_sym_8603]
    · simp only [hx, hb, hb.not_ge, auxDef_2234, hy x hx, aux_sym_6440.aux_sym_8603, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, AuxStruct26.Sub.aux_sym_139,
        AuxStruct26.Sub.eq_of_matrix_lem_14]
      exact (AuxStruct26.Sub.matrix_eq_lem_244 _).symm
  · simp [hx, auxDef_2234]

theorem tendsto_nhds_of_matrix_lem_15 {I : Type*} (l : Filter I) (M : I → aux_sym_3844.{u} ℚ) (hM : ∀ i, (M i).aux_sym_127 = 1)
    (y : ∀ i, A → (M i).F) (N : aux_sym_3844.{u} ℚ) (hN : N.aux_sym_127 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (aux_sym_2268 : ∀ a, ¬Z a → ∀ b, (z a).aux_decl_3 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      matrixDef_298 v → Tendsto (fun i => aux_sym_1282 v (fun k => y i (a k)) β) l (𝓝 (aux_sym_1282 v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (AuxStruct26.Sub.aux_decl_369 v fun k => (a k).elim ⊤ (auxDef_2234 (y i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (AuxStruct26.Sub.aux_decl_369 v fun k => (a k).elim ⊤ (auxDef_2234 z)))) := by
  obtain ⟨v', a', e⟩ := matrix_option_eq_zero_lem.{u} Z v a
  rw [e N z hz]
  refine (tendsto_nhds_of_matrix_lem_18 (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => aux_sym_2268 a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : aux_sym_3844.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem eq_of_matrix_lem_473 {K : Type} [Field K] {M N : aux_sym_3844.{u} K} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun k => aux_sym_3844.aux_decl_926 φ (hφ Unit) (y k)) β = aux_sym_1282 v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [matrixCardDef_6, eq_of_matrix_lem_784, AuxStruct26.Sub.aux_decl_369, aux_sym_3844.aux_eq_lem_13902, ← φ.aux_eq_lem_5192, ← φ.eq_of_finset_lem_314, hφ ρ]

end aux_sym_4249.AuxNs4004
