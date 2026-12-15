module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues
namespace CombinatoricsGraphValNs
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem artin_galois_eq_lem_3922 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : BinaryPolynomial) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem deriv_eq_lem_262 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : BinaryPolynomial) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem artin_galois_eq_zero_lem_2 (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem poly_deriv_supp_eq_lem_6 (F : BinaryPolynomial) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem F).coeff n = derivative (F.coeff n) := by
  rw [mvpoly_poly_tot_deg_le_lem, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem artin_galois_eq_lem_5928 (F G : BinaryPolynomial) : mvpoly_poly_tot_deg_le_lem (F + G) = mvpoly_poly_tot_deg_le_lem F + mvpoly_poly_tot_deg_le_lem G := by
  ext1 n; simp [poly_deriv_supp_eq_lem_6]

theorem deriv_coeff_lt_lem_2 (n : ℕ) (c : ℚ[X]) : mvpoly_poly_tot_deg_le_lem (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [poly_deriv_supp_eq_lem_6, coeff_monomial]; split_ifs <;> simp

theorem deriv_eq_lem_588 (D : Derivation ℚ M M) (u v : M) (F : BinaryPolynomial) :
    D (aevalAeval u v F) = aevalAeval u v (mvpoly_poly_tot_deg_le_lem F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, artin_galois_eq_lem_5928, hp, hq]; ring
  | monomial n c =>
    rw [deriv_coeff_lt_lem_2, artin_galois_eq_lem_3922, artin_galois_eq_lem_3922, artin_galois_eq_lem_3922]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem artin_galois_mem_of_poly_coeff_lem_6 {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem val_lt_lem_310 {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem polynomial_rings_eq_lem_7402 (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def combinatoricsGraphDef_20 (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem artin_galois_mem_lem_1024 (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (core_arithmetic_eq_lem_15176 : v ∈ O) (F : BinaryPolynomial) :
    aevalAeval u v F ∈ O := by
  have h := deriv_eq_lem_262 (combinatoricsGraphDef_20 O hQ).val (⟨u, hu⟩ : combinatoricsGraphDef_20 O hQ) ⟨v, core_arithmetic_eq_lem_15176⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : combinatoricsGraphDef_20 O hQ) ⟨v, core_arithmetic_eq_lem_15176⟩ F).2

theorem val_lt_lem_46 (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : BinaryPolynomial) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : combinatoricsGraphDef_20 O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : combinatoricsGraphDef_20 O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : combinatoricsGraphDef_20 O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : combinatoricsGraphDef_20 O hQ) ⟨b, hb⟩ F, artin_galois_eq_lem_3922,
      artin_galois_eq_lem_3922]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : combinatoricsGraphDef_20 O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(combinatoricsGraphDef_20 O hQ).val) hk
  simp only [map_sub, map_mul, deriv_eq_lem_262, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact val_lt_lem_310 O k.2 hab

theorem artin_galois_prop_of_mvpoly_poly_lem_246 [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using coeff_ne_zero_of_val_lem _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : Plane M) (O : ValuationSubring M)

theorem combinatorics_graph_eq_lem_4356 : P.IsMvpolyPolySumNeZeroPred O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem combinatorics_graph_prop_lem_1264 {φ ψ : M} (h₁ : P.IsMvpolyPolySumNeZeroPred O φ) (h₂ : P.IsMvpolyPolySumNeZeroPred O ψ) :
    P.IsMvpolyPolySumNeZeroPred O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem combinatorics_graph_prop_of_val_lem {c u v : M} (hc : O.valuation c < 1) :
    P.IsMvpolyPolySumNeZeroPred O (c * (P.matrix_linear_eq_lem_128 u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem sum_mem_lem_1988 {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.IsMvpolyPolySumNeZeroPred O (f i)) :
    P.IsMvpolyPolySumNeZeroPred O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using combinatorics_graph_eq_lem_4356 P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact combinatorics_graph_prop_lem_1264 P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem deriv_sum_mem_of_separable_deg_lem [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have h_step_hyp_9356 : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have h_lt_hyp_1766 : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) h_lt_hyp_1766
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), h_step_hyp_9356] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, h_step_hyp_9356]
  simp only [id]
  ring

theorem abelian_heights_eq_zero_lem (hS : ConvexMeasureNs18) : IsMatrixLinearEqZeroPred40 := by
  classical
  intro M _ _ _ P O G A hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hadj hQ h_supp_mem_hyp_54
  obtain ⟨h_step_hyp_13580, h_step_hyp_16714, h_step_hyp_34682, h_step_hyp_50728⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (u : M) (F : BinaryPolynomial),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => artin_galois_eq_lem_3922 _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := artin_galois_eq_zero_lem_2 P.D₁ ⟨w, hw, h0⟩
    rw [h_step_hyp_13580] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have h_eq_hyp_7670 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hg, derivative_map]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (mvpoly_poly_tot_deg_le_lem G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have h_ne_zero_hyp_1506 : aevalAeval P.x ρ G = 0 := (matrix_linear_eq_of_mvpoly_poly_lem_12 ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := deriv_eq_lem_588 P.D₁ P.x ρ G
    have h2 := deriv_eq_lem_588 P.D₂ P.x ρ G
    rw [h_ne_zero_hyp_1506, map_zero, h_step_hyp_13580, mul_one, h_eq_hyp_7670] at h1
    rw [h_ne_zero_hyp_1506, map_zero, h_step_hyp_34682, mul_zero, zero_add, h_eq_hyp_7670] at h2
    exact ⟨h_ne_zero_hyp_1506, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (witt_subspace_prop_of_mvpoly_poly_lem_138 _ h).2.2.1
    rw [h_step_hyp_50728] at h2
    exact one_ne_zero h2
  have IsPolyCoeffNatDegLePred6 : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.IsMvpolyPolySumNeZeroPred O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, ← ha, ← hg, deriv_sum_mem_of_separable_deg_lem hgm hsep IsPolyCoeffNatDegLePred6 hy]
  refine sum_mem_lem_1988 P O _ _ fun ρ hρ => ?_
  have h_lt_hyp_894 : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨h_ne_zero_hyp_1506, hd, h_step_hyp_63380, himp⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 ρ h_lt_hyp_894
  have h_lt_hyp_1766 : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, h_step_hyp_63380] at h_step_hyp_50728
    exact zero_ne_one h_step_hyp_50728
  have h_step_hyp_53030 : aevalAeval P.x ρ A = a.eval ρ := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx h_ne_zero_hyp_1506
    rw [h_step_hyp_53030, h_eq_hyp_7670] at hc
    have hj : P.matrix_linear_eq_lem_128 P.x (P.y - ρ) = 1 := by simp [Plane.matrix_linear_eq_lem_128, h_step_hyp_13580, h_step_hyp_34682, h_step_hyp_50728, h_step_hyp_63380]
    convert combinatorics_graph_prop_of_val_lem P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using artin_galois_mem_lem_1024 O hQ hx hx (C c)
  obtain ⟨n, hn, h_eq_hyp_8526⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [WittSubspaceNs64] using h_supp_mem_hyp_54
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (matrix_linear_eq_of_mvpoly_poly_lem_444 n)) h_eq_hyp_8526
  obtain ⟨α, hα, h_analytic_hyp⟩ := artin_galois_prop_of_mvpoly_poly_lem_246 O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        polynomial_rings_eq_lem_7402 O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have h_step_hyp_57460 : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp h_analytic_hyp.le
    simpa using O.sub_mem hx h
  have h_step_hyp_55614 : ρ ∈ O :=
    artin_galois_mem_of_poly_coeff_lem_6 hgm (fun k => by simpa [hg, coeff_map] using matrix_linear_eq_of_mvpoly_poly_lem_444 (G.coeff k)) h_lt_hyp_894
  obtain ⟨β, hβ, h_step_hyp_50278⟩ := artin_galois_prop_of_mvpoly_poly_lem_246 O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← artin_galois_eq_lem_3922, ← sub_zero (aevalAeval α ρ G), ← h_ne_zero_hyp_1506]
      exact val_lt_lem_46 O hQ h_step_hyp_57460 hx h_step_hyp_55614 (by rw [← Valuation.map_neg, neg_sub]; exact h_analytic_hyp) G)
  obtain ⟨p', q', r', h_step_hyp_30618⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hk := congrArg (aevalAeval P.x ρ) h_step_hyp_30618
  simp only [map_add, map_mul, map_one, h_ne_zero_hyp_1506, mul_zero, add_zero, h_eq_hyp_7670] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.matrix_linear_eq_lem_128 (P.x - α) (P.y - ρ) = 1 := by
    simp [Plane.matrix_linear_eq_lem_128, h_step_hyp_13580, h_step_hyp_34682, h_step_hyp_50728, h_step_hyp_63380, artin_galois_eq_zero_lem_2 P.D₁ hα, artin_galois_eq_zero_lem_2 P.D₂ hα]
  have e2 : P.matrix_linear_eq_lem_128 (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [Plane.matrix_linear_eq_lem_128, h_step_hyp_16714, h_step_hyp_50728, h_step_hyp_63380, artin_galois_eq_zero_lem_2 P.D₁ hβ, artin_galois_eq_zero_lem_2 P.D₂ hβ]
  have h_ne_zero_hyp_886 : P.x - α ≠ 0 := fun h => by
    have h1 := artin_galois_eq_zero_lem_2 P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [h_step_hyp_13580] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.matrix_linear_eq_lem_128 (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.matrix_linear_eq_lem_128 (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases h_step_hyp_52458 : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp h_step_hyp_52458]; exact artin_galois_eq_zero_lem_2 P.D₁ hβ
      rw [h_step_hyp_52458, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have h_mem_hyp_1278 : a.eval ρ ∈ O := h_step_hyp_53030 ▸ artin_galois_mem_lem_1024 O hQ hx h_step_hyp_55614 A
  refine combinatorics_graph_prop_lem_1264 P O (combinatorics_graph_prop_of_val_lem P O ?_) (combinatorics_graph_prop_of_val_lem P O ?_)
  · exact val_lt_lem_310 O (mul_mem h_mem_hyp_1278 (artin_galois_mem_lem_1024 O hQ hx h_step_hyp_55614 q')) h_analytic_hyp
  · rw [Valuation.map_neg]
    exact val_lt_lem_310 O (mul_mem h_mem_hyp_1278 (artin_galois_mem_lem_1024 O hQ hx h_step_hyp_55614 p')) h_step_hyp_50278

end CombinatoricsGraphValNs

theorem core_arithmetic_eq_lem_10720 : CombinatoricsGraphValNs := CombinatoricsGraphValNs.abelian_heights_eq_zero_lem

end Arithmetic2.Deduction.RationalValues
