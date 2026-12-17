import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

open Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs5459 (AuxStruct22)

variable {B Y : Type}

theorem mvpoly_eval_eq_lem_48 (C : aux_sym_2191 B 1) (T : aux_sym_2191 Y 2) (q : Y → B) (x : B) (t : AuxStruct22 1) :
    MvPolynomial.eval t (mvpolyAevalDef_37 C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [mvpolyAevalDef_37, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem aux_eq_lem_6474 (C : aux_sym_2191 B 1) (T : aux_sym_2191 Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (mvpolyAevalDef_37 C T q x).Δ := by
  simp only [aux_sym_2191.slice, mvpolyAevalDef_37]
  congr 2
  funext i
  fin_cases i <;> simp

theorem aux_eq_lem_7795 (C : aux_sym_2191 B 1) (T : aux_sym_2191 Y 2) (q : Y → B) (x : B) (a : AuxStruct22 2) :
    (T.slice a).p = (mvpolyAevalDef_37 C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : aux_sym_2191 B 1} {T : aux_sym_2191 Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem AuxNs4917.aux_subset_lem_100 (h : AuxNs4917 C T q) (x : B) :
    (mvpolyAevalDef_37 C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem AuxNs4917.aux_lem_28054 (h : AuxNs4917 C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).aux_sym_8435 f) :
    (mvpolyAevalDef_37 C T q x).aux_sym_8435 f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.aux_subset_lem_100 x (hσ.2.2 ξ hξ).1,
    by rw [aux_eq_lem_7795 C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem AuxNs4917.aux_lem_7918 (l : auxDef_13762) (h : AuxNs4917 C T q) (hx : x ∈ C.Ω) (hf : T.aux_sym_8435 f) :
    (mvpolyAevalDef_37 C T q x).aux_sym_8435 f :=
  h.aux_lem_28054 (((l 1 Y T h.2.1).2 _ (by rw [aux_eq_lem_6474 C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem AuxNs4917.aux_lem_3557 (l : auxDef_13762) (h : AuxNs4917 C T q) (hx : x ∈ C.Ω) (hf : T.AuxNs3221 f) :
    (mvpolyAevalDef_37 C T q x).AuxNs3221 f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [aux_eq_lem_6474 C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [aux_eq_lem_6474 C T q x, aux_eq_lem_7795 C T q x] at hc
  exact ⟨h.aux_lem_28054 h1, a, c, fun y hy => hc y (h.aux_subset_lem_100 x hy)⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
