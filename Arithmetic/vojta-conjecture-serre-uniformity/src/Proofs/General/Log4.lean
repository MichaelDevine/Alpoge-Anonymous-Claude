import Proofs.Measure.MeasureZmodPrimeLe9
import Proofs.Topology.ZmodPrimeFilter7

namespace aux_sym_5167.E.AuxNs6906

def auxDef_12698 (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + aux_sym_5687 2000 n + 10
def auxDef_1777 (n : ℕ) : ℕ := 530 + 224 * n
def auxDef_13677 (n : ℕ) : ℕ := 2 * (auxDef_12698 n * auxDef_1777 n) + 10 * (auxDef_12698 n + 30)

open aux_sym_4249 in
def logDef_127 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A), d.aux_decl_646 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (auxDef_12698 n * auxDef_1777 n) ≤ J → Real.log J ≤ t →
  aux_sym_2357.AuxNs2910 d (fun p _ _ _ 𝒥 => AuxNs4096.AuxNs1004 (p := p) 𝒥) n 10 2 (auxDef_12698 n) (auxDef_12698 n * auxDef_1777 n) J t

end aux_sym_5167.E.AuxNs6906
