import Proofs.Measure.MeasureMvpolyComplex6

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5777

private theorem eval_lem_21 {n : ℕ} {X : Type} (U : aux_sym_2191 X (n + 1)) (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1))
    (s : AuxStruct22 1) : MvPolynomial.eval s (U.aux_sym_215 L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [aux_sym_2191.aux_sym_215, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem eq_of_mvpoly_eval_lem_7 {n : ℕ} {X : Type} {U V : aux_sym_2191 X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [aux_sym_2191.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem aux_eq_lem_9880 (z : AuxStruct22 1) : (0 : AuxStruct22 1) + z 0 • (1 : AuxStruct22 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem aux_eq_lem_7992 (X : Type) (C : aux_sym_2191 X 1) : C.aux_sym_215 (0, 1) = C := by
  refine eq_of_mvpoly_eval_lem_7 ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (aux_eq_lem_9880 (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [eval_lem_21, aux_eq_lem_9880]

theorem sum_lem_233 {n : ℕ} (X : Type) (U : aux_sym_2191 X (n + 2)) (a : AuxStruct22 (n + 2)) (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1)) :
    (U.slice a).aux_sym_215 L =
      U.aux_sym_215 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine eq_of_mvpoly_eval_lem_7 ?_ rfl fun z => ?_
  · ext x
    have e := sum_of_complex_lem_17 a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (aux_iff_lem_1057 U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (aux_sym_38 a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = aux_sym_38 a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (aux_eq_lem_10414 _ _)
      exact ⟨(aux_iff_lem_1057 U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [eval_lem_21, eval_lem_21, eval_eq_lem_47, sum_of_complex_lem_17]
    rfl

end AuxNs5777

end aux_sym_5167.aux_sym_7962.AuxNs362
