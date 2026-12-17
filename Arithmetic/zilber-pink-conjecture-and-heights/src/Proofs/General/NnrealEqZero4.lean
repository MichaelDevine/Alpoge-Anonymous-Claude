module

public import Proofs.Topology.EventuallyContinuousDistLe2
public import Proofs.Metric.DistNnreal7
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Metric.DistNnrealFinsetExists2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {A : aux_sym_279} {Γ Δ : Type}

theorem aux_eq_zero_lem_191 (hI : distDef_18 A) (ℓ : Nat.Primes) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Indep Z Z')
    {p : aux_sym_1917 aux_sym_247} (hp : p.AuxNs392) (hu : aux_sym_34 Z (A.F p)) {x : A.M.F} (hx : aux_sym_34 Z' x) (hx0 : x.aux_sym_181 = 0) :
    aux_sym_3781 (A.pl ℓ) (A.F p) x = 0 := by
  have hu0 : (A.F p).aux_sym_181 = 0 := (A.toAuxStruct53.aux_eq_zero_lem_665 hp).1
  have hip : aux_sym_6129 (A.F p) x = 0 := aux_eq_zero_lem_338 aux_sym_5944 (aux_lem_3602 hp) hu hx
  have hnn := aux_le_lem_10636 (A.pl ℓ) hu0 hx0
  have hb := aux_le_lem_6679 hI ℓ aux_sym_5944 hp hu hx hx0
  unfold aux_sym_3781 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem aux_le_lem_9190 (hI : distDef_18 A) (ℓ : Nat.Primes) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Indep Z Z')
    {p : aux_sym_1917 aux_sym_247} (hp : p.AuxNs392) (hu : aux_sym_34 Z (A.F p)) {x : A.M.F} (hx : aux_sym_34 Z' x) (hx0 : x.aux_sym_181 = 0)
    {y : A.M.F} (hy : y.aux_sym_181 = 0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 x) + aux_sym_6129 y (A.F p) ≤ (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (x ⊞₂ A.F p)) := by
  have hd := aux_eq_zero_lem_191 hI ℓ aux_sym_5944 hp hu hx hx0
  have h := aux_le_lem_6957 (A.pl ℓ) hy hx0 (A.toAuxStruct53.aux_eq_zero_lem_665 hp).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end aux_sym_9833
