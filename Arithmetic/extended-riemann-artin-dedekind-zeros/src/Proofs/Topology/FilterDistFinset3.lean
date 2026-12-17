module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Submodule.SubmoduleZmodFinset
import Proofs.Metric.DistFinset7

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051

def auxDef_14039 : Fin 4 → aux_sym_7379 := ![(0, false), (1, false), (0, true), (1, true)]

def auxDef_8380 (i : Fin 4) (b : Bool) : aux_sym_7379 := auxDef_14039 (AuxNs385.aux_sym_389 i b)

open AuxNs4540 in
private theorem aux_lem_15193 {g : ℕ} (s : AuxNs2966 g) (i : Fin 4) :
    AuxNs57 (aux_sym_7863 (auxDef_7949 s (auxDef_8380 i false))) (aux_sym_7863 (auxDef_7949 s (auxDef_8380 i true))) ∨
      AuxNs57 (aux_sym_7863 (auxDef_7949 s (auxDef_8380 i true))) (aux_sym_7863 (auxDef_7949 s (auxDef_8380 i false))) := by
  fin_cases i <;> simp [auxDef_8380, auxDef_14039, AuxNs385.aux_sym_389, auxDef_7949, aux_sym_7863, AuxNs57] <;> omega

theorem dist_sum_le_lem_14 (κ : ℕ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → AuxNs119)
    (hm : aux_sym_340 κ → Λ), Function.Injective pos ∧
    (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : AuxNs2966 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) →
      ∃ π : AuxNs4045 (κ * h) → Λ,
      ∑ s, ∑ i, load s i *
          dist (pos (π (auxDef_7949 s (auxDef_8380 i false)))) (pos (π (auxDef_7949 s (auxDef_8380 i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (auxDef_172 e))) (pos (hm (aux_decl_670 e))) ≤ 3 := by
  open AuxNs4540 in
  refine ⟨aux_decl_89 κ, inferInstance, inferInstance, (aux_sym_195 ·), fun e => ⟨aux_sym_363 e, aux_sym_10392 e⟩,
    aux_injective_lem_382.comp Subtype.val_injective, dist_eq_lem_109,
    fun p q => by linarith [dist_le_lem_275 p.2 q.2], fun h hh load hl => ?_⟩
  obtain ⟨s, hs, hsum⟩ := aux_lem_3381 hh (W := _ × _)
    (fun w => aux_sym_7863 (auxDef_7949 w.1 (auxDef_8380 w.2 false))) (fun w => aux_sym_7863 (auxDef_7949 w.1 (auxDef_8380 w.2 true)))
    (fun w => aux_lem_15193 w.1 w.2) (Function.uncurry load) (fun w => hl w.1 w.2)
  refine ⟨fun e => ⟨box h s (aux_sym_7863 e), aux_mem_lem_2442 hs e⟩, ?_,
    fun e => by linarith [dist_le_lem_266 hs e]⟩
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hsum

end AuxNs1051

end aux_sym_4249
