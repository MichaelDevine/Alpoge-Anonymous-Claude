import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.CombinatoricsGraphNs734SizeMatrixLinearExists

set_option autoImplicit false
namespace CoreArithmeticNs1418
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace CombinatoricsGraphNs734

theorem abs_le_lem_2070 {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (IsCombinatoricsGraphLePred60^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14

theorem matrix_linear_le_lem_270 {R N : ℕ} (hR : ContainsSpecialLinear R) (hN : N ≤ R) : IsSubmoduleMatrixCardExistsPred N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.coreArithmeticDef_56 hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.abelian_heights_le_lem_14).mul ((Le.mul Le.abelian_heights_le_lem_14 (a 0)).add Le.abelian_heights_le_lem_14)).add Le.abelian_heights_le_lem_14)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_486 : Le 7 R k := hk ▸ Le.mul Le.abelian_heights_le_lem_14 ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.abelian_heights_le_lem_14)).mul
    ((a 2).mul (a 2))).add Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14)
  have K : Le (4 + 3 * k + 1) R (IsCoreArithmeticLePred110 N) := hk ▸ (abs_le_lem_2070 s _).add Le.abelian_heights_le_lem_14
  have c : Le (4 + 3 * k + 1 + 4) R (IsSubmoduleMatrixCardExistsPred N) := ((Le.pow Le.abelian_heights_le_lem_14 K).add (a _)).add ((K.add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14)
  have linear_recurrence_eq_lem_500 : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.abelian_heights_le_lem_14 (Le.mul Le.abelian_heights_le_lem_14 linear_recurrence_eq_lem_486)).add Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14
  exact ((c hR).trans (core_arithmetic_le_lem_1846 (matrix_linear_prop_of_surj_lem_4 hR linear_recurrence_eq_lem_500.mono) R)).trans (abs_le_lem_1406 _ (core_arithmetic_le_lem_4468 1 R))

end CombinatoricsGraphNs734

theorem card_eq_lem_134 : MatrixDetCoprimeStruct2 := fun ι _ _ R hR hι => by
  refine ⟨CombinatoricsGraphNs734.IsSubmoduleMatrixCardExistsPred (Fintype.card ι), CombinatoricsGraphNs734.matrix_linear_le_lem_270 hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := CombinatoricsGraphNs734.ideal_exists_of_prime_lem 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end CoreArithmeticNs1418
