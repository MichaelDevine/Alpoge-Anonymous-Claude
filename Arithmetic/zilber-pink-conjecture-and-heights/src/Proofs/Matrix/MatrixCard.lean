import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixDetExists4

set_option autoImplicit false
namespace aux_sym_3620
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_7322

theorem aux_lem_27541 {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (aux_sym_8270^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.aux_sym_373).pow Le.aux_sym_373

theorem aux_le_lem_1125 {R N : ℕ} (hR : aux_sym_6058 R) (hN : N ≤ R) : aux_decl_57 N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.aux_decl_256 hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.aux_sym_373).mul ((Le.mul Le.aux_sym_373 (a 0)).add Le.aux_sym_373)).add Le.aux_sym_373)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have aux_sym_5336 : Le 7 R k := hk ▸ Le.mul Le.aux_sym_373 ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.aux_sym_373)).mul
    ((a 2).mul (a 2))).add Le.aux_sym_373).add Le.aux_sym_373)
  have K : Le (4 + 3 * k + 1) R (aux_sym_2730 N) := hk ▸ (aux_lem_27541 s _).add Le.aux_sym_373
  have c : Le (4 + 3 * k + 1 + 4) R (aux_decl_57 N) := ((Le.pow Le.aux_sym_373 K).add (a _)).add ((K.add Le.aux_sym_373).pow Le.aux_sym_373)
  have aux_sym_5555 : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.aux_sym_373 (Le.mul Le.aux_sym_373 aux_sym_5336)).add Le.aux_sym_373).add Le.aux_sym_373
  exact ((c hR).trans (aux_le_lem_2757 (aux_sym_10407 hR aux_sym_5555.mono) R)).trans (aux_lem_19385 _ (aux_le_lem_6896 1 R))

end aux_sym_7322

theorem aux_lem_7167 : matrixDetTraceDef_7 := fun ι _ _ R hR hι => by
  refine ⟨aux_sym_7322.aux_decl_57 (Fintype.card ι), aux_sym_7322.aux_le_lem_1125 hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := aux_sym_7322.aux_decl_21 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end aux_sym_3620
