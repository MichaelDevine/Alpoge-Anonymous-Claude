module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Matrix.MatrixLogEnnreal14

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

def auxDef_3330 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (v : Fin k) (a : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (aux_sym_10033.aux_sym_3244 fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def iInfDef_7 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  ⨅ v, auxDef_3330 E v (n * s v) e

structure AuxNs5809 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (s : Fin k → ℕ) (W : ℤ → A.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, A.AuxNs457 (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

end aux_sym_9833
