import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe5
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe5
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5892.S
open GT
open MvPolynomial (aeval)
theorem aux_sym_5510 (aux_sym_6970 : AuxNs2186.S.mvpolyIdealOptionDef_3) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (eta : aux_sym_9017.auxDef_8522) : AuxNs2186.S.mvpolyAlgHomOptionDef_2 := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp aux_sym_5862 W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, aux_sym_3558, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ aux_sym_9017.AuxNs15 k W) ∧ ∃ d ≠ (0 : L), ∀ g, AuxNs315 D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, aux_sym_4243, aux_sym_6682, aux_sym_5027, h⟩ := aux_sym_9017.AuxNs5783.pull aux_sym_7649 (fun O o => aux_sym_9017.aux_sym_7871.aux_sym_3341 O o _) ξ aux_sym_5862 tb aux_sym_3558
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := aux_sym_9017.AuxNs5130.ne_zero_of_mvpoly_option_lem_2 aux_sym_7649 aux_sym_1466 aux_sym_4243 eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ aux_sym_6682 aux_sym_5862 fun θ hθ => by
      obtain ⟨a, a1, e, aux_sym_2268⟩ := aux_sym_378 aux_sym_4243.tb aux_sym_6682 hθ δ
      have := aux_sym_6970 k L N δ X ξ cut gp aux_sym_5862 (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) aux_sym_4243.tb.1 aux_sym_2268
      exact ⟨R, fun z => aux_sym_2268 (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ aux_sym_5027), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := aux_sym_9017.AuxNs5783.aux_sym_9765 ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (aux_sym_373 rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, aux_sym_6713, a, w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_138 fg tb (va n k W z D fg aux_sym_9017.AuxNs5783.aux_sym_3431 tb aux_sym_3558 gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, aux_sym_3055, aux_sym_2416, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := h g a
  choose P p1 p2 using fun o => aux_sym_4680 (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (aux_sym_9490 o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 aux_sym_6713)
  refine ⟨P, b, p1, aux_sym_8407, aux_sym_6691.trans_ne n0, fun o => ?_⟩
  rw [aux_sym_6691, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end AuxNs2186.AuxNs5892.S
