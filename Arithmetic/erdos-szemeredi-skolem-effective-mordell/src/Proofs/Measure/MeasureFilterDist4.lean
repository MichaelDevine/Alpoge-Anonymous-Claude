module

public import Proofs.Measure.MeasureZmodFilter3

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
  dist_log_le_of_nnreal_lem _ hq h hρ v

theorem dist_log_le_lem_7 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (aux_decl_808 A (aux_sym_8806 A l q l₁ l₂ ρ)) (nnrealDef_88 A.toAuxStruct53 l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, aux_sym_6589⟩ := log_eq_of_nnreal_lem_2 A.toAuxStruct53 l (by omega : 2 ≤ q) h
  set u := nnrealDef_88 A.toAuxStruct53 l q l₁ l₂
  have up : aux_sym_10020.aux_sym_2804 (aux_decl_808 A (aux_sym_8806 A l q l₁ l₂ ρ)) ≤ aux_sym_10020.aux_sym_2804 u + 3 * δ := by
    have := log_le_of_nnreal_lem_10 hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (aux_sym_6881 u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - aux_sym_10020.aux_sym_2804 u * δ ≤ aux_sym_10020.aux_sym_6129 (aux_sym_8806 A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := dist_le_lem_5 u (aux_decl_311 A.toAuxStruct53 l q l₁ l₂ v) (aux_sym_8806 A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((dist_log_le_lem_6 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (aux_sym_6881 u)
    rw [aux_sym_10020.aux_sym_876 u, aux_sym_10020.aux_sym_876 u, (aux_sym_6589 v).2, dist_comm] at h₁
    linarith
  have low := sum_le_lem_226 (f := aux_sym_8806 A l q l₁ l₂ ρ) (fun v => aux_lem_5621 ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (aux_sym_6881 u), dist_lem]
  have := pow_le_pow_left₀ (aux_sym_6881 _) up 2
  nlinarith [one 0, one 1, one 2]

theorem dist_sum_le_lem_26 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : aux_decl_808 A (fun v => y v ⊞₂ f v) = aux_decl_808 A y ⊞₂ aux_decl_808 A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.auxDef_6224 P (y v ⊞₂ f v)) (A.auxDef_6224 P (y v) ⊞₂ A.auxDef_6224 P (f v)) ≤ 1)
    (h₂ : dist (A.auxDef_6224 P (aux_decl_808 A fun v => y v ⊞₂ f v)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.auxDef_6224 P (aux_decl_808 A y ⊞₂ aux_decl_808 A f)) (A.auxDef_6224 P (aux_decl_808 A y) ⊞₂ A.auxDef_6224 P (aux_decl_808 A f)) ≤ 1)
    (h₄ : dist (A.auxDef_6224 P (aux_decl_808 A y)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) ≤ 1) :
    dist (zmodDef_288 A P fun v => w v ⊞₂ A.auxDef_6224 P (f' v)) (zmodDef_288 A P w ⊞₂ A.auxDef_6224 P u) ≤
      2 * ∑ v, dist (A.auxDef_6224 P (y v)) (w v) + (6 + 3 * δ + dist (aux_decl_808 A f) u) := by
  have red : ∀ x x', dist (A.auxDef_6224 P x) (A.auxDef_6224 P x') ≤ dist x x' := fun x x' => by
    simpa using (aux_sym_279.aux_lem_20003 P).dist_le_mul x x'
  have aux_sym_10973 : ∀ z z', dist (zmodDef_288 A P z) (zmodDef_288 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (dist_sum_le_lem_23 (A.res P).mass P aux_injective_lem_281 z z' _).1
  have aux_sym_5829 : ∀ v, dist (A.auxDef_6224 P (y v ⊞₂ f v)) (w v ⊞₂ A.auxDef_6224 P (f' v)) ≤
      dist (A.auxDef_6224 P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.auxDef_6224 P (y v ⊞₂ f v)) (A.auxDef_6224 P (y v) ⊞₂ A.auxDef_6224 P (f v)) (w v ⊞₂ A.auxDef_6224 P (f' v))
    linarith [dist_lem_19 (A.auxDef_6224 P (y v)) (A.auxDef_6224 P (f v)) (w v) (A.auxDef_6224 P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := aux_sym_10973 (fun v => A.auxDef_6224 P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.auxDef_6224 P (f' v)
  have s₂ := aux_sym_10973 (fun v => A.auxDef_6224 P (y v)) w
  have s₃ := dist_lem_19 (A.auxDef_6224 P (aux_decl_808 A y)) (A.auxDef_6224 P (aux_decl_808 A f)) (zmodDef_288 A P w) (A.auxDef_6224 P u)
  have s₄ := dist_triangle (A.auxDef_6224 P (aux_decl_808 A y)) (zmodDef_288 A P fun v => A.auxDef_6224 P (y v)) (zmodDef_288 A P w)
  have s₅ := dist_triangle4 (zmodDef_288 A P fun v => w v ⊞₂ A.auxDef_6224 P (f' v)) (A.auxDef_6224 P (aux_decl_808 A y ⊞₂ aux_decl_808 A f))
    (A.auxDef_6224 P (aux_decl_808 A y) ⊞₂ A.auxDef_6224 P (aux_decl_808 A f)) (zmodDef_288 A P w ⊞₂ A.auxDef_6224 P u)
  have s₆ := dist_triangle_left (zmodDef_288 A P fun v => w v ⊞₂ A.auxDef_6224 P (f' v)) (A.auxDef_6224 P (aux_decl_808 A y ⊞₂ aux_decl_808 A f))
    (zmodDef_288 A P fun v => A.auxDef_6224 P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [aux_sym_5829 0, aux_sym_5829 1, aux_sym_5829 2, red (aux_decl_808 A f) u]

end aux_sym_4249.AuxNs1028
