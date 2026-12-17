module
public import Proofs.Measure.MeasureZmodFilter49

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

variable {A : aux_sym_279} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev aux_sym_8806 (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := aux_sym_267 ρ (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v)

theorem dist_log_le_lem_6 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (aux_sym_8806 A l q l₁ l₂ ρ v) (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  dist_log_le_of_nnreal_lem A.toAuxStruct53 hq h hρ v

theorem dist_log_le_lem_7 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (aux_decl_808 A (aux_sym_8806 A l q l₁ l₂ ρ)) (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨h_step_46425, aux_sym_8261⟩ := log_eq_of_nnreal_lem_2 A.toAuxStruct53 l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at h_step_46425 ⊢
  have S0 : 0 ≤ S := h_step_46425 ▸ sq_nonneg _
  have hF : aux_sym_4249.aux_sym_10020.aux_sym_2804 (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) = √S := by
    rw [← h_step_46425, Real.sqrt_sq (aux_sym_4249.aux_sym_10020.aux_sym_6881 _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (log_le_of_nnreal_lem_10 hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (aux_sym_4249.aux_sym_10020.aux_sym_6881 _) hx 2
  have aux_sym_805 : ∀ v, S / 3 - √S * δ ≤ aux_sym_4249.aux_sym_10020.aux_sym_6129 (aux_sym_8806 A l q l₁ l₂ ρ v) (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) :=
      fun v => by
    have e := aux_sym_4249.aux_sym_10020.aux_le_lem_3977 (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v)
      (aux_sym_8806 A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, aux_sym_4249.aux_sym_10020.aux_sym_876 (nnrealDef_88 _ _ _ _ _), aux_sym_4249.aux_sym_10020.aux_sym_876 (nnrealDef_88 _ _ _ _ _), (aux_sym_8261 v).2] at e
    have d := mul_le_mul_of_nonneg_left ((dist_log_le_lem_6 (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => aux_sym_805 v).trans
    (sum_le_lem_226 (fun v => aux_lem_5621 ρ _) (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [aux_sym_4249.aux_sym_10020.aux_sym_6129, h_step_46425] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem dist_sum_le_lem_26 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : aux_decl_808 A (fun v => y v ⊞₂ f v) = aux_decl_808 A y ⊞₂ aux_decl_808 A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.auxDef_6224 P (y v ⊞₂ f v)) (A.auxDef_6224 P (y v) ⊞₂ A.auxDef_6224 P (f v)) ≤ 1)
    (h₂ : dist (A.auxDef_6224 P (aux_decl_808 A fun v => y v ⊞₂ f v)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.auxDef_6224 P (aux_decl_808 A y ⊞₂ aux_decl_808 A f)) (A.auxDef_6224 P (aux_decl_808 A y) ⊞₂ A.auxDef_6224 P (aux_decl_808 A f)) ≤ 1)
    (h₄ : dist (A.auxDef_6224 P (aux_decl_808 A y)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) ≤ 1) :
    dist (zmodDef_288 A P fun v => w v ⊞₂ A.auxDef_6224 P (f' v)) (zmodDef_288 A P w ⊞₂ A.auxDef_6224 P u) ≤
      2 * ∑ v, dist (A.auxDef_6224 P (y v)) (w v) + (6 + 3 * δ + dist (aux_decl_808 A f) u) := by
  have red : ∀ a b, dist (A.auxDef_6224 P a) (A.auxDef_6224 P b) ≤ dist a b := fun a b => by
    simpa using (A.aux_lem_20003 P).dist_le_mul a b
  have aux_sym_10973 := fun z z' => (dist_sum_le_lem_23 (A.res P).mass P aux_injective_lem_281 z z' (0 : AlgebraicClosure (ZMod P))).1
  have aux_sym_3679 : ∀ v, dist (w v ⊞₂ A.auxDef_6224 P (f' v)) (A.auxDef_6224 P (y v ⊞₂ f v)) ≤
      dist (A.auxDef_6224 P (y v)) (w v) + δ + 1 := fun v => by
    have b := aux_sym_4249.aux_sym_10020.dist_lem_19 (w v) (A.auxDef_6224 P (f' v)) (A.auxDef_6224 P (y v)) (A.auxDef_6224 P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.auxDef_6224 P (f' v)) (A.auxDef_6224 P (y v) ⊞₂ A.auxDef_6224 P (f v)) (A.auxDef_6224 P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.auxDef_6224 P (y v ⊞₂ f v)) (A.auxDef_6224 P (y v) ⊞₂ A.auxDef_6224 P (f v))]
  have s₁ : dist (zmodDef_288 A P fun v => w v ⊞₂ A.auxDef_6224 P (f' v)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.auxDef_6224 P (f' v)) (A.auxDef_6224 P (y v ⊞₂ f v)) := aux_sym_10973 _ _
  have s₂ : dist (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) (zmodDef_288 A P w) ≤ ∑ v, dist (A.auxDef_6224 P (y v)) (w v) := aux_sym_10973 _ _
  have b₂ := aux_sym_4249.aux_sym_10020.dist_lem_19 (A.auxDef_6224 P (aux_decl_808 A y)) (A.auxDef_6224 P (aux_decl_808 A f)) (zmodDef_288 A P w) (A.auxDef_6224 P u)
  have t₁ := dist_triangle (A.auxDef_6224 P (aux_decl_808 A y)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) (zmodDef_288 A P w)
  have t₂ := dist_triangle (A.auxDef_6224 P (aux_decl_808 A y ⊞₂ aux_decl_808 A f)) (A.auxDef_6224 P (aux_decl_808 A y) ⊞₂ A.auxDef_6224 P (aux_decl_808 A f))
    (zmodDef_288 A P w ⊞₂ A.auxDef_6224 P u)
  have t₃ := dist_triangle (zmodDef_288 A P fun v => A.auxDef_6224 P (y v ⊞₂ f v)) (A.auxDef_6224 P (aux_decl_808 A fun v => y v ⊞₂ f v))
    (zmodDef_288 A P w ⊞₂ A.auxDef_6224 P u)
  have t₄ := dist_triangle (zmodDef_288 A P fun v => w v ⊞₂ A.auxDef_6224 P (f' v)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v ⊞₂ f v))
    (zmodDef_288 A P w ⊞₂ A.auxDef_6224 P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [aux_sym_3679 0, aux_sym_3679 1, aux_sym_3679 2, red (aux_decl_808 A f) u]

end aux_sym_4249.AuxNs1028
