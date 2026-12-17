module

public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace MeasureDistNs25

theorem aux_lem_26843 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    AuxNs234 fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem aux_lem_23373 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : aux_sym_1797 → Γ}
    {X : aux_sym_1797 → Δ} (h_step_34477 : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact aux_lem_24513 (aux_lem_18682 (Equiv.ofBijective _ hbij)) _ h_step_34477

end MeasureDistNs25

theorem of_nnreal_lem_162 {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (aux_sym_2202 : auxDef_4804 ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → AuxStruct302 w Γ} {y : Fin k → AuxStruct302 w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, AuxNs5581 (ξ v) (R / t) o) (hy : ∀ v, AuxNs5581 (y v) (R' / t) o) :
    Le act (aux_sym_5632 hν pt t R ξ) (aux_sym_5632 hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X h_step_34477
  have hb := (h ⟨0, hk⟩).1
  have aux_sym_8343 := MeasureDistNs25.aux_lem_26843 hb
  have h_step_44648 := MeasureDistNs25.aux_lem_23373 hb h_step_34477
  have hA : AuxNs2909 A := aux_lem_24513 aux_lem_22755 _ h_step_34477
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set aux_sym_9445 : Fin k → AuxStruct302 w (Γ × Δ) := fun v =>
    add (aux_sym_254 Prod.fst aux_lem_22755 (ξ v)) (aux_sym_254 Prod.snd aux_lem_22134 (y v)) with hzs
  set zs' : Fin k → AuxStruct302 w (Γ × Δ) := fun v =>
    add (aux_sym_254 (fun p : Γ × Δ => act p.1 p.2) aux_sym_8343 (ξ v)) (aux_sym_254 Prod.snd aux_lem_22134 (y v)) with h_step_1851
  have hN : ∀ v, aux_sym_7087 (aux_sym_9445 v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := aux_sym_7087.aux_sym_5632 hν aux_sym_2202 hk ht (R + R') hN (aux_sym_352 A X) h_step_34477
  have heq : (aux_sym_5632 hν pt t (R + R') zs').Y (aux_sym_352 A X) =
      (aux_sym_5632 hν pt t (R + R') aux_sym_9445).Y (aux_sym_352 (fun o => act (A o) (X o)) X) := rfl
  have h1 := MeasureDistNs27.dist_le_of_nnreal_lem_10 hν aux_sym_2202 hk ht hξ hy (B := A) (X := X) h_step_34477
  have h2 := MeasureDistNs27.dist_le_of_nnreal_lem_10 hν aux_sym_2202 hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) h_step_44648
  rw [heq] at hC
  have aux_sym_9449 : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((aux_sym_5632 hν pt t R ξ).Y A ⊞₂ (aux_sym_5632 hν pt t R' y).Y X)
          ((aux_sym_5632 hν pt t (R + R') aux_sym_9445).Y (aux_sym_352 A X)) +
        dist ((aux_sym_5632 hν pt t (R + R') aux_sym_9445).Y (aux_sym_352 A X))
          ((aux_sym_5632 hν pt t (R + R') aux_sym_9445).Y (aux_sym_352 (fun o => act (A o) (X o)) X)) +
        dist ((aux_sym_5632 hν pt t (R + R') aux_sym_9445).Y (aux_sym_352 (fun o => act (A o) (X o)) X))
          ((aux_sym_5632 hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (aux_sym_5632 hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have aux_sym_7858 : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, aux_sym_7858]
        nlinarith

end AuxNs207

end aux_sym_10207
