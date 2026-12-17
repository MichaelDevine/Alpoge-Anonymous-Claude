module
public import Proofs.Convex.ConvexMeasurableMeasureEq3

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
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, eq_of_matrix_lem_784]
  unfold AuxStruct26.Sub.aux_decl_369
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, aux_sym_9362]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, auxDef_2234, hy b, aux_sym_6440.aux_sym_8603, AuxStruct26.Sub.aux_sym_139, aux_sym_9362,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem tendsto_nhds_of_matrix_lem_15 {I : Type*} (l : Filter I) (M : I → aux_sym_3844.{u} ℚ) (hM : ∀ i, (M i).aux_sym_127 = 1)
    (y : ∀ i, A → (M i).F) (N : aux_sym_3844.{u} ℚ) (hN : N.aux_sym_127 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (aux_sym_2268 : ∀ a, ¬Z a → ∀ b, (z a).aux_decl_3 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      matrixDef_298 v → Tendsto (fun i => aux_sym_1282 v (fun k => y i (a k)) β) l (𝓝 (aux_sym_1282 v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (AuxStruct26.Sub.aux_decl_369 v fun k => (a k).elim ⊤ (auxDef_2234 (y i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (AuxStruct26.Sub.aux_decl_369 v fun k => (a k).elim ⊤ (auxDef_2234 z)))) := by
  obtain ⟨v', a', hs⟩ := matrix_option_eq_zero_lem.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v' fun k => (a' k).elim ⊤ (auxDef_2234 (y' i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v' fun k => (a' k).elim ⊤ (auxDef_2234 z')))) := by
    refine tendsto_nhds_of_matrix_lem_18 l M hM y' N hN z' (fun b => aux_sym_2268 b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem eq_of_matrix_lem_473 {K : Type} [Field K] {M N : aux_sym_3844.{u} K} {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun k => aux_sym_3844.aux_decl_926 φ (hφ Unit) (y k)) β = aux_sym_1282 v y β := by
  have e : ∀ U : κ → M.Sub Unit, matrixISupDef_2 v (fun k => φ.app Unit (U k)) = φ.app ρ (matrixISupDef_2 v U) := fun U => by
    simp only [matrixISupDef_2, hφ.i_sup_eq_lem_71, AuxStruct26.Hom.aux_eq_lem_5192]
  simp only [aux_sym_1282, matrixCardDef_6, aux_sym_3844.aux_eq_lem_13902, e, hφ ρ]

end aux_sym_4249.AuxNs4004
