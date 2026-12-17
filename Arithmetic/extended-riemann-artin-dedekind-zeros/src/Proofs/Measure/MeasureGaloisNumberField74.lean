module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Prime.PrimeLogNnrealEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureGaloisNs179

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_dist_lem_14 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {ω : AuxNs26} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : AuxNs5183 w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : AuxNs5183 w ω y x' e ε := by
  obtain ⟨g, hg0, aux_sym_1561, hm⟩ := hc
  refine ⟨g, hg0, aux_sym_1561, AuxNs26.AuxNs6603.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.aux_sym_27 P y) (x P) (x' P)
  linarith [hx P hP]

end aux_sym_10207.AuxNs214.MeasureGaloisNs179
