import Proofs.Metric.CoprimeDistLog3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

def aux_decl_368 {A : aux_sym_279} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 z.aux_sym_2728

def aux_sym_7725 : Prop := ∀ (A : aux_sym_279) (g : aux_sym_4202 aux_sym_247) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  AuxNs1675.logSumDef_29 A m φ (aux_decl_657 A g U) (aux_decl_657 A g U') = AuxNs1675.logSumDef_29 A m φ U U'

def aux_sym_10825 : Prop := ∀ (A : aux_sym_279) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 - aux_sym_2804 T.aux_sym_2728 * √(2 * aux_decl_368 q Θ x) ≤
      (A.pl q).b T ((A.pl q).aux_sym_344 (x ⊞₂ Θ))

def AuxNs222 : Prop := ∀ (A : aux_sym_279) (_ : AuxNs273 A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.AuxNs1526 w → A.AuxNs1526 Θ →
  aux_sym_10033.AuxNs2652 w R → aux_sym_10033.AuxNs2652 Θ R → 0 < N →
  aux_decl_368 q (m • Θ) (m • w) ≤ m * (A.aux_sym_139 q ((N : ℝ≥0) • w) Θ + m * aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N))

def auxDef_14003 : Prop := aux_sym_2246 → aux_sym_11020
def auxDef_2920 : Prop := AuxNs335 → aux_sym_11020 → aux_sym_10324

structure AuxStruct21 : Prop where
  aux_sym_6327 : aux_sym_10324
  t1 : AuxNs475
  t2 : aux_sym_1183
  aux_sym_9222 : aux_sym_6445
  aux_sym_8421 : aux_sym_3388
  aux_sym_9739 : AuxNs81
  aux_sym_7625 : aux_sym_9099
  t8 : aux_sym_7725
  g1 : aux_sym_10825
  g2 : AuxNs222

theorem aux_lem_33283 (c1 : AuxNs335) (c2 : aux_sym_2246) (aux_sym_4544 : auxDef_14003) (aux_sym_6327 : auxDef_2920) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_9222 : aux_sym_6445) (aux_sym_8421 : aux_sym_3388)
    (aux_sym_9739 : AuxNs81) (aux_sym_7625 : aux_sym_9099)
    (t8 : aux_sym_7725) (g1 : aux_sym_10825) (g2 : AuxNs222) : AuxStruct21 :=
  ⟨aux_sym_6327 c1 (aux_sym_4544 c2), t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625, t8, g1, g2⟩

end aux_sym_5167.E.AuxNs124
