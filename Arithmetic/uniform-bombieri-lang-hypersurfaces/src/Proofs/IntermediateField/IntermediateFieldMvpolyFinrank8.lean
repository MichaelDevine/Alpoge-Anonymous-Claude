import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe
set_option autoImplicit false

noncomputable section
namespace aux_sym_9017.AuxNs5783
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem aux_lem_21511 : aux_sym_9017.auxDef_2545 := by
  intro aux_sym_7649 _ deg aux_sym_5422 bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := aux_sym_5422 N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, aux_sym_444, aux_sym_5862, ev⟩ := aux_sym_370 (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, aux_sym_3558, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, aux_sym_4243, aux_sym_6682, aux_sym_5027, h⟩ := pull aux_sym_7649 (fun O o => aux_sym_9017.aux_sym_7871.aux_sym_3341 O o _) aux_sym_444 aux_sym_5862 tb aux_sym_3558
  have aux_sym_3426 : ∀ P, aeval aux_sym_444 P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K aux_sym_4243.fg σ y E aux_sym_4243 aux_sym_444 aux_sym_6682 aux_sym_5862 fun θ hθ => opt aux_sym_4243.tb θ fun n e => hB X cut K aux_sym_444 aux_sym_3426 n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (aux_sym_6682 ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := aux_sym_1281 ξ W (AuxNs315 D m) (hm n m (mm n nN) k W z D aux_sym_3431 gt tb aux_sym_3558) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ aux_sym_5027) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := aux_sym_9765 aux_sym_444 c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end aux_sym_9017.AuxNs5783
