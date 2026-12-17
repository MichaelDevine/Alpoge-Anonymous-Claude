module
public import Proofs.Measure.MeasureGaloisNumberField12
public import Proofs.Prime.PrimeEnnrealNnrealEq4
import Proofs.Prime.PrimeNnreal2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4385

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p} (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)

def auxDef_1458 : AuxNs4528 (primeDef_6 p.1.P) S.R := (AuxNs4528.aux_decl_111 (Λ := primeDef_6 p.1.P) (M := S.R))^[Q.b] Q.D.auxDef_261

def auxDef_2964 : AuxNs4528 (primeDef_6 p.1.P) S.R := (AuxNs4528.aux_decl_111 (Λ := primeDef_6 p.1.P) (M := S.R))^[Q.b'] Q.E.auxDef_261

theorem aux_eq_lem_15677 (v : C) : ∃ s : aux_sym_7243 p.1.P,
    (primeDef_6 p.1.P).up Q.b (s : OnePoint (aux_sym_7243 p.1.P)) = Q.D.aux_sym_283 v ∧
      (primeDef_6 p.1.P).up Q.b' (s : OnePoint (aux_sym_7243 p.1.P)) = Q.E.aux_sym_283 v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_13926, h1]
    rfl
  · rw [aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_13926, h2]
    show _ = ((p.1.ι (Q.E.aux_sym_7877.τ • Q.E.ul v) : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P))
    rw [Q.aux_sym_7830]

theorem aux_lem_3166 : Q.auxDef_1458.AuxNs1207 ∧ Q.auxDef_2964.AuxNs1207 := by
  exact ⟨aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_4288 _ Q.D.aux_sym_4288, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_4288 _ Q.E.aux_sym_4288⟩

theorem aux_eq_lem_834 : Q.auxDef_1458.aux_sym_92 = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.auxDef_261.aux_sym_92 ∧ Q.auxDef_2964.aux_sym_92 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.auxDef_261.aux_sym_92 := by
  exact ⟨aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_7060 _ Q.D.aux_sym_4288, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_7060 _ Q.E.aux_sym_4288⟩

theorem aux_eq_lem_13319 (y : S.R.F) : aux_sym_2804 Q.auxDef_1458 = aux_sym_2804 Q.D.auxDef_261 ∧ aux_sym_2804 Q.auxDef_2964 = aux_sym_2804 Q.E.auxDef_261 ∧
    aux_sym_6129 Q.auxDef_1458 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) y) = aux_sym_6129 Q.D.auxDef_261 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) y) ∧
    aux_sym_6129 Q.auxDef_2964 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) y) = aux_sym_6129 Q.E.auxDef_261 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) y) := by
  exact ⟨aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_4301 _ _, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_4301 _ _,
    aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_7964 _ _ _, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_7964 _ _ _⟩

theorem aux_lem_31313 (s : OnePoint (aux_sym_7243 p.1.P)) (z : S.R.F) :
    AuxNs4528.aux_sym_281 s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.auxDef_1458 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * AuxNs4528.aux_sym_281 ((primeDef_6 p.1.P).up Q.b s) z Q.D.auxDef_261 ∧
      AuxNs4528.aux_sym_281 s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.auxDef_2964 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * AuxNs4528.aux_sym_281 ((primeDef_6 p.1.P).up Q.b' s) z Q.E.auxDef_261 := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold auxDef_1458
    rw [aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_9200, div_self (hP _), one_smul]
  · unfold auxDef_2964
    rw [aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_9200, div_self (hP _), one_smul]

end AuxNs4385

end aux_sym_10207.AuxNs316
