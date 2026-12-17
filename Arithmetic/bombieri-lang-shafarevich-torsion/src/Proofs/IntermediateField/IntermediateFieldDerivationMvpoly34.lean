import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyPolyEq4
set_option autoImplicit false

open Polynomial

namespace aux_sym_7646.B
open aux_sym_6087

theorem aux_lem_8211 : AlgHomStruct → auxDef_2763 → AuxNs60 := fun _ ad K Ω _ _ _ _ _ _ p τ E f aux_sym_5436 hE σ _ _ O u i B ι _ s fg aux_sym_3308 hs => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosed E := by
    rw [show E = (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) Ω).restrictScalars ℚ from
      IntermediateField.ext fun z => (hE z).trans mem_algebraicClosure_iff.symm]
    exact (algebraicClosure.isAlgClosure _ Ω).isAlgClosed
  rcases ad K Ω p τ E f aux_sym_5436 hE σ O u i aux_sym_3308 with h | ⟨q, w, θ, V, χ, ev, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, aux_sym_8407, aux_sym_6691⟩
  · obtain ⟨φ⟩ := aux_sym_7325 (B.fg_iff_finiteType.1 fg)
    refine ⟨φ, fun a => ?_⟩
    generalize φ (s a) = e
    have i := ((hE e).1 e.2).isIntegral
    have l : ∀ y : IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ)), algebraMap _ Ω y ∈ E := fun y =>
      (hE _).2 (isAlgebraic_algebraMap y)
    exact ⟨h e.2, fun D k => aux_sym_1508 D (fun y => k _ (IntermediateField.adjoin_le_iff (T := (algebraMap K Ω).toRatAlgHom.fieldRange).2
      (Set.range_comp_subset_range τ _) y.2) (h (l y))) (h e.2) (minpoly.aeval _ _)
      ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (h (inv_mem (pm l e.2 _)))⟩
  have := Fintype.ofFinite ι
  choose k hk using fun a => (hs a).2
  choose a b c1 c2 using fun j => aux_sym_8407 (k j) (hk j ▸ (hs j).1)
  obtain ⟨φ, ρ, x, d1, d2, ⟨d3, aux_sym_5663⟩, aux_sym_6133⟩ := aux_sym_105 (g := χ.derivative * ∏ j, b j) (fun n => by
    by_cases z : n = 0
    · simp [z]
    simpa using (ValuationSubring.valuation_le_one_iff _ _).1 (aux_sym_3308.2.2 (MvPolynomial.C (n : ℚ)⁻¹) (by simpa using z) (by simp)).le)
    a1 a2 a3 (fun P => (aux_sym_6438 P).2) aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 (by simp only [eval₂_mul, eval₂_finsetProd, map_mul, map_prod, aux_sym_6807, c1]; simp) fg
  have h_step_9501 : ∀ P, ρ P ∈ O := d1 O.toSubring a3
  have aux_sym_8180 := aux_sym_7736 h_step_9501 aux_sym_1912 d2
  have aux_sym_4684 : ∀ y, y ∣ χ.derivative * ∏ j, b j → y.eval₂ ρ x ≠ 0 ∧ (y.eval₂ ρ x)⁻¹ ∈ O := fun y ⟨y', e⟩ => by
    rw [e, eval₂_mul] at d3 aux_sym_5663
    have := mul_mem aux_sym_5663 (pm h_step_9501 aux_sym_8180 y')
    rw [mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul d3)] at this
    exact ⟨left_ne_zero_of_mul d3, this⟩
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨n, m⟩ := aux_sym_4684 (b j) ((Finset.dvd_prod_of_mem b (Finset.mem_univ j)).mul_left _)
  rw [show (φ (s j) : Ω) = _ from (eq_mul_inv_iff_mul_eq₀ n).2 (aux_sym_6133 (s j) (a j) (b j) (hk j ▸ c2 j))]
  refine ⟨mul_mem (pm h_step_9501 aux_sym_8180 _) m, fun D aux_sym_4428 => ?_⟩
  let S : Subring Ω :=
    { carrier := {y | y ∈ O ∧ D y ∈ O}
      mul_mem' := fun {y z} p q => ⟨mul_mem p.1 q.1, D.leibniz y z ▸ add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun {y z} p q => ⟨add_mem p.1 q.1, map_add D y z ▸ add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun {y} p => ⟨neg_mem p.1, map_neg D y ▸ neg_mem p.2⟩ }
  have h_step_36315 := d1 S fun v => ⟨a3 v, aux_sym_6691 D aux_sym_4428 v⟩
  have aux_sym_4665 : x ∈ S := ⟨aux_sym_8180, aux_sym_1508 D (fun P => (h_step_36315 P).2) aux_sym_8180 d2 (aux_sym_4684 _ (dvd_mul_right _ _)).1 (aux_sym_4684 _ (dvd_mul_right _ _)).2⟩
  refine (S.mul_mem (pm h_step_36315 aux_sym_4665 _) ⟨m, ?_⟩).2
  rw [Derivation.leibniz_inv]
  exact mul_mem (neg_mem (pow_mem m 2)) (pm h_step_36315 aux_sym_4665 _).2

end aux_sym_7646.B
