import Proofs.PolynomialRings.PolynomialRingsNs1370PolynomialRingsExistsPart2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial hiding funext
open IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polynomial_rings_le_lem_484 polynomial_rings_le_lem_1426)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (Lift PolynomialRingsNs1702 WittSubspacePointsNs4 opt tac_step_34)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure PolynomialRingsNs1328 (f : ArtinGaloisNs82 κ 2) (Y : Set (MatrixLinearNs848 → κ)) : Type where
  A : MatrixLinearNs2040 κ 2
  B : MatrixLinearNs2040 κ 2
  z : MatrixLinearNs848 → κ
  polynomial_rings_eq_lem_1446 : MatrixLinearNs1334 f A
  pB : MatrixLinearNs1334 f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  norm_le_lem : eval (z ∘ .inl) A ≠ 0
  matrix_linear_le_lem_1332 : eval (z ∘ .inl) B ≠ 0
namespace PolynomialRingsNs1328
variable {f : ArtinGaloisNs82 κ 2} {Y : Set (MatrixLinearNs848 → κ)}
def a (t : PolynomialRingsNs1328 f Y) : MatrixLinearNs2040 κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : PolynomialRingsNs1328 f Y) : MatrixLinearNs2040 κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : ArtinGaloisNs82 κ 2) (Y : Set (MatrixLinearNs848 → κ)) (x : Fin 3 → Ω) (t : PolynomialRingsNs1328 f Y) : Ω := aeval x t.a / aeval x t.b
theorem absDef_20 (t : PolynomialRingsNs1328 f Y) : t.a ≠ 0 := mul_ne_zero t.polynomial_rings_eq_lem_1446.1.1 (C_ne_zero.2 t.matrix_linear_le_lem_1332)
theorem matrixLinearDef_184 (t : PolynomialRingsNs1328 f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.polynomial_rings_eq_lem_1446.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.norm_le_lem)⟩
theorem ex (schemes_curves_eq_lem_1218 : LinearRecurrenceNs12 Y) {A B : MatrixLinearNs2040 κ 2} (p : MatrixLinearNs1334 f A) (q : MatrixLinearNs1334 f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : PolynomialRingsNs1328 f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := schemes_curves_eq_lem_1218 _ (p.1.mul q.1)
  rw [map_mul] at matrix_linear_ne_zero_lem_38
  exact ⟨⟨A, B, z, p, q, e, matrix_linear_mem_lem_1776, left_ne_zero_of_mul matrix_linear_ne_zero_lem_38, right_ne_zero_of_mul matrix_linear_ne_zero_lem_38⟩, rfl, rfl⟩
theorem polynomial_rings_prop_lem_2038 [IsAlgClosed κ] (core_arithmetic_eq_of_prime_lem_4 : PrimeBijStruct) (schemes_curves_eq_lem_1218 : LinearRecurrenceNs12 Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : WittSubspacePointsNs4 κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex schemes_curves_eq_lem_1218 (polynomial_rings_eq_lem_5008 core_arithmetic_eq_of_prime_lem_4 t.polynomial_rings_eq_lem_1446) (polynomial_rings_eq_lem_5008 core_arithmetic_eq_of_prime_lem_4 t.pB) (by
    rw [(f.tot_deg_ne_zero_lem_4 t.polynomial_rings_eq_lem_1446.1).2, (f.tot_deg_ne_zero_lem_4 t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.norm_le_lem
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.matrix_linear_le_lem_1332
  have witt_subspace_eq_lem_2272 := (map_ne_zero (algebraMap κ Ω)).2 t.norm_le_lem
  have witt_subspace_eq_lem_3180 : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have witt_subspace_le_lem_560 : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have core_arithmetic_eq_lem_5898 : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898]
  field_simp
theorem propIndicator (hx : AlgebraicIndependent κ x) (many : IsClosedSchemeExistsPred f) (schemes_curves_eq_lem_1218 : LinearRecurrenceNs12 Y) : ∃ s : Fin 3 → PolynomialRingsNs1328 f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := prime_dvd_lem_12 many
  have tensorPower : ∀ i n, MatrixLinearNs1334 f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := PolynomialRingsNs232.tot_deg_eq_lem_24 ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex schemes_curves_eq_lem_1218 (tensorPower (i.1 + 1) (E 0).totalDegree).1 (tensorPower 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(tensorPower _ _).2, (tensorPower _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := polynomial_rings_le_of_prime_prod_lem hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).absDef_20, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).matrix_linear_le_lem_1332.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).norm_le_lem.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem matrix_linear_nonempty_lem_12 (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (schemes_curves_eq_lem_1218 : LinearRecurrenceNs12 Y) (tt : MatrixLinearNs1090 f kt Y) : PolynomialRingsNs1702 kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_114 hx a b _ matrixLinearDef_184 P
  obtain ⟨N', D', n', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_114 hx a b _ matrixLinearDef_184 Q
  replace polynomial_rings_le_lem_1128 : aeval (v f Y x) P * aeval x D = aeval x N := polynomial_rings_le_lem_1128
  replace polynomial_rings_exists_lem_690 : aeval (v f Y x) Q * aeval x D' = aeval x N' := polynomial_rings_exists_lem_690
  obtain rfl : N = 0 := hx (by rw [← polynomial_rings_le_lem_1128, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 polynomial_rings_eq_lem_3516
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [polynomial_rings_exists_lem_690, z, map_zero])
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := schemes_curves_eq_lem_1218 _ (PolynomialRingsNs232.tot_deg_eq_lem_24 ((a2.mul polynomial_rings_eq_lem_4406).mul mvpoly_poly_eq_lem_1986) (mul_ne_zero (mul_ne_zero a3 polynomial_rings_eq_lem_3516) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at matrix_linear_ne_zero_lem_38
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((polynomial_rings_le_lem_1056 _ matrix_linear_ne_zero_lem_38.1.1).trans (map_zero _))).resolve_right matrix_linear_ne_zero_lem_38.1.1,
    left_ne_zero_of_mul ((core_arithmetic_le_lem_4402 _ matrix_linear_ne_zero_lem_38.1.2).trans_ne matrix_linear_ne_zero_lem_38.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.polynomial_rings_eq_lem_1446 t.pB t.deg z matrix_linear_mem_lem_1776 _ t.mem
end PolynomialRingsNs1328

theorem artin_galois_eq_lem_4734 : IsArtinGaloisEqPred1402 := fun core_arithmetic_eq_of_prime_lem_4 log convexMeasureDef_234 κ _ _ _ f d2 kt Y hc many schemes_curves_eq_lem_1218 tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := polynomial_rings_prop_lem_1764 κ
  obtain ⟨φ, -, hφ⟩ := core_arithmetic_eq_of_prime_lem_4.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have sqrtNormIntegralDef := l1
    rw [show (f.pow 1).F = f.F from funext fun i => ArtinGaloisNs82.deriv_sum_eq_lem_24 _] at sqrtNormIntegralDef
    exact sqrtNormIntegralDef
  obtain ⟨W, complexAnalyticDef_128, complexAnalyticDef_66, polynomial_rings_lt_lem_158⟩ := polynomial_rings_le_lem_1826 (κ := κ) (hx.ne_zero 0)
  have abs_ne_zero_lem_140 := PolynomialRingsNs1328.polynomial_rings_prop_lem_2038 core_arithmetic_eq_of_prime_lem_4 schemes_curves_eq_lem_1218 l
  obtain ⟨s, ind⟩ := PolynomialRingsNs1328.propIndicator hx many schemes_curves_eq_lem_1218
  have pt := PolynomialRingsNs1328.matrix_linear_nonempty_lem_12 hx schemes_curves_eq_lem_1218 tt
  have v0 : ∀ t, PolynomialRingsNs1328.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.absDef_20) ((map_ne_zero_iff _ hx).2 t.matrixLinearDef_184.2.2)
  have complexAnalyticDef_38 : adjoin κ (Set.range (PolynomialRingsNs1328.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact polynomial_rings_lt_lem_158 _ _ _ t.matrixLinearDef_184.1 t.matrixLinearDef_184.2.1)
  generalize PolynomialRingsNs1328.v f Y x = v at abs_ne_zero_lem_140 ind pt v0 complexAnalyticDef_38
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → MatrixLinearNs278 f := fun u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 =>
    convexMeasureDef_234 κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, complexAnalyticDef_128 (complexAnalyticDef_38 u1)⟩ : adjoin κ (linear_recurrence_le_lem x)), core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ (complexAnalyticDef_128 (complexAnalyticDef_38 u1))
  by_cases c : ∀ r ∈ linear_recurrence_le_lem x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.prop_fld_1726⟩ l c pt abs_ne_zero_lem_140
      ((trdeg_le_of_injective (inclusion complexAnalyticDef_38) (inclusion_injective complexAnalyticDef_38)).trans complexAnalyticDef_66) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, _⟩ => fin u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have core_arithmetic_eq_lem_20322 : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := abs_ne_zero_lem_140 (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have wittMvpolyPolyDef_84 : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := tac_step_34 (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  refine .inr (fin _ u1 wittMvpolyPolyDef_84 (by_contra fun n => ?_))
  have core_arithmetic_le_lem_2850 : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 wittMvpolyPolyDef_84) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [core_arithmetic_eq_lem_20322, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using polynomial_rings_lt_lem_158 _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine polynomial_rings_not_of_card_lem W complexAnalyticDef_66 _ (by simp) ?_ (opt (a := x i / x j) core_arithmetic_le_lem_2850 fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, complexAnalyticDef_38 core_arithmetic_eq_lem_20322, complexAnalyticDef_38 u1]

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
