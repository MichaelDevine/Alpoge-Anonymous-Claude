import Proofs.NumberField.NumberFieldMvpolyFinrank110

namespace aux_sym_5167.AuxNs409.AuxNs36

open MvPolynomial Module

namespace AuxNs1381

variable {F : Type} [Field F]

def linearMapSumDef (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem sum_eq_lem_311 (g v : Fin 3 → F) : linearMapSumDef g v = ∑ l, g l * v l := by
  simp [linearMapSumDef, LinearMap.sum_apply]

theorem finrank_linear_map_le_lem_3 {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (linearMapSumDef g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (linearMapSumDef g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have aux_sym_8036 : LinearMap.range (linearMapSumDef g) ≠ ⊥ := by
    intro h
    have hmem : linearMapSumDef g (Pi.single c 1) ∈ LinearMap.range (linearMapSumDef g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, sum_eq_lem_311] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (linearMapSumDef g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact aux_sym_8036 (Submodule.finrank_eq_zero.mp h0)
  omega

theorem mvpoly_eval_ne_zero_of_finset_lem_2 {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : mvpolyFinsetAevalDef_11 Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end AuxNs1381

open AuxNs1381 in
theorem aux_lem_32475 : AuxNs1381 := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := mvpoly_eval_ne_zero_of_finset_lem_2 hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (linearMapSumDef g) := by
    intro i
    rw [LinearMap.mem_ker, sum_eq_lem_311]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h_step_15736 := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at h_step_15736
      simpa [hg, mul_comm] using h_step_15736
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (linearMapSumDef g) := fun i => ⟨_, hmem i⟩
  have aux_sym_6589 : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (linearMapSumDef g)).subtype
    exact hli
  have hcard := aux_sym_6589.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := finrank_linear_map_le_lem_3 hgne
  omega

end aux_sym_5167.AuxNs409.AuxNs36
