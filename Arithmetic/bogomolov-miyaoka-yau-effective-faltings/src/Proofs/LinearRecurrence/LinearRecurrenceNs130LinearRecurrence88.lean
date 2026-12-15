import Proofs.CoreArithmetic.LinearRecurrenceNs130Sum462
import Proofs.MatrixLinear.LinearRecurrenceNs130LinIndepEq

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

theorem linear_recurrence_prop_lem_88 (hu : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) {T : ℂ} {x : A →ₐ[ℂ] ℂ} (hx : x ∈ matrix_linear_nonempty_lem_12 φ T) :
    (u.F T).IsRoot (x f) := by
  have h := core_arithmetic_eq_lem_13754 x φ f (sumDef_462 u)
  rw [core_arithmetic_eq_lem_10744, hu, map_zero, show x φ = T from hx, poly_sum_eq_lem_2] at h
  exact h.symm

private theorem linear_recurrence_eq_lem_2 (φ f : A) (q : ℂ[X]) : subst φ f (C q) = aeval φ q := eval₂_C _ _

private theorem sum_eq_of_matrix_lem_4 (φ f : A) : subst φ f X = f := eval₂_X _ _

private theorem LinearRecurrenceNs4.mvpoly_poly_ne_zero_lem_8 (hb : LinearRecurrenceNs4 φ b) (Q : Ideal A) [Q.IsMaximal] {T : ℂ}
    (hT : φ - algebraMap ℂ A T ∈ Q) : ∃ x : A →ₐ[ℂ] ℂ, ∀ y ∈ Q, x y = 0 := by
  have hφ : Ideal.Quotient.mkₐ ℂ Q φ = algebraMap ℂ (A ⧸ Q) T := Ideal.Quotient.eq.2 hT
  have : Module.Finite ℂ (A ⧸ Q) := by
    refine ⟨Submodule.fg_def.2 ⟨range fun a => Ideal.Quotient.mkₐ ℂ Q (b a), finite_range _,
      eq_top_iff.2 fun z _ => ?_⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ Q z
    obtain ⟨q, hq⟩ := (hb y).exists
    rw [hq, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_mul, ← aeval_algHom_apply, hφ, aeval_algebraMap_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have : Algebra.IsIntegral ℂ (A ⧸ Q) := Algebra.IsIntegral.of_finite ℂ _
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ Q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), fun y hy => ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]

theorem LinearRecurrenceNs4.linear_recurrence_exists_lem_40 (hb : LinearRecurrenceNs4 φ b) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1)
    (hu : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) {T Y : ℂ} (hY : (u.F T).IsRoot Y) : ∃ x ∈ matrix_linear_nonempty_lem_12 φ T, x f = Y := by
  let _ := (subst φ f).toAlgebra
  have : Module.Finite ℂ[X][X] A := by
    refine ⟨Submodule.fg_def.2 ⟨range b, finite_range _, eq_top_iff.2 fun y _ => ?_⟩⟩
    obtain ⟨q, hq⟩ := (hb y).exists
    rw [hq]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← linear_recurrence_eq_lem_2 φ f]
    exact Submodule.smul_mem _ (C (q a)) (Submodule.subset_span ⟨a, rfl⟩)
  let ev : ℂ[X][X] →+* ℂ := (evalRingHom Y).comp (mapRingHom (evalRingHom T))
  have : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev fun c => ⟨C (C c), by simp [ev]⟩
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker ev) fun P hP => by
    obtain ⟨P', rfl⟩ := (core_arithmetic_iff_lem_428 hk hφ hf hu P).1 hP
    refine Ideal.mul_mem_right _ _ ?_
    change ((sumDef_462 u).map (evalRingHom T)).eval Y = 0
    rw [poly_sum_eq_lem_2]
    exact hY
  have key : ∀ P, ev P = 0 → subst φ f P ∈ Q := fun P hP => show P ∈ Q.under ℂ[X][X] from hQ ▸ hP
  have h₁ := key (C (X - C T)) (by simp [ev])
  have h₂ := key (X - C (C Y)) (by simp [ev])
  rw [linear_recurrence_eq_lem_2, map_sub, aeval_X, aeval_C] at h₁
  rw [map_sub, sum_eq_of_matrix_lem_4, linear_recurrence_eq_lem_2, aeval_C] at h₂
  obtain ⟨x, hx⟩ := hb.mvpoly_poly_ne_zero_lem_8 Q h₁
  refine ⟨x, ?_, ?_⟩
  · simpa [matrix_linear_nonempty_lem_12, sub_eq_zero] using hx _ h₁
  · simpa [sub_eq_zero] using hx _ h₂

theorem LinearRecurrenceNs4.linear_recurrence_eq_of_separable_lem_4 (hb : LinearRecurrenceNs4 φ b) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1)
    (hu : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn (fun x => x f) (matrix_linear_nonempty_lem_12 φ T) ((u.F T).rootSet ℂ) := by
  have hmem : ∀ Y, Y ∈ (u.F T).rootSet ℂ ↔ (u.F T).IsRoot Y := fun Y => by
    rw [mem_rootSet_of_ne (nat_deg_lt_lem_42 hk u T).ne_zero, coe_aeval_eq_eval, IsRoot.def]
  have himage : (fun x : A →ₐ[ℂ] ℂ => x f) '' matrix_linear_nonempty_lem_12 φ T = (u.F T).rootSet ℂ := by
    ext Y
    refine ⟨?_, fun hY => hb.linear_recurrence_exists_lem_40 hk hφ hf hu ((hmem Y).1 hY)⟩
    rintro ⟨x, hx, rfl⟩
    exact (hmem _).2 (linear_recurrence_prop_lem_88 hu hx)
  have hcard : ((u.F T).rootSet ℂ).ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hT (IsAlgClosed.splits _),
      nat_deg_eq_lem_136 hk]
  rw [← himage] at hcard ⊢
  exact (injOn_of_ncard_image_eq (le_antisymm (ncard_image_le (hb.convex_measure_eq_lem_1568 T)) (hcard ▸ hb.ncard_le_lem_74 T))
    (hb.convex_measure_eq_lem_1568 T)).bijOn_image

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
