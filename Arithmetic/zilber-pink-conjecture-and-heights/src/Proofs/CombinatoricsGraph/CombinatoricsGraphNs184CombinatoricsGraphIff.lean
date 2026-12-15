import Proofs.CombinatoricsGraph.CombinatoricsGraphNs184NormLe1060

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs184
open Matrix L
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224)
theorem combinatorics_graph_iff_lem_98 {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ sum_iff_lem {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem combinatorics_graph_eq_lem_2702 {n N : ℕ} {a a' : MatrixLinearNs1452 n} (h : CoreArithmeticNs3878 N a.1) (e : ∀ l : CoreArithmeticInjNs2, ∃ κ, AbelianHeightsNs314 (polynomialRingsDef_1212 l) 1 κ ∧ convexMeasureDef_662 l a' = κ⁻¹ * convexMeasureDef_662 l a * κ) : CoreArithmeticNs3878 N a'.1 :=
  (matrix_eq_lem_202 h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using norm_le_lem_362 (norm_le_lem_362 (matrix_linear_eq_lem_13756 p) ((matrix_eq_lem_202 h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem combinatorics_graph_eq_lem_610 (matrix_linear_eq_lem_414 : IsCardAbsExistsPred6) (artin_galois_exists_lem_670 : CoreArithmeticNs1770) : IsAbsProdExistsPred10 := fun n => by
  classical
  obtain ⟨c, h0⟩ := matrix_linear_eq_lem_414 n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx abs_lt_lem_58 => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).matrixLinearDef_184
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ CoreArithmeticNs3878 N a.1) ∧ (∀ l ∉ g.T, convexMeasureDef_662 l.1 a ∈ MatrixLinearNs2890 D M l) ∧ ∀ l : g.T, ∃ κ ∈ PolynomialRingsNs1298 D.L l.1,
      convexMeasureDef_662 l.1 e.1 = κ⁻¹ * convexMeasureDef_662 l.1 δ * κ ∧ convexMeasureDef_662 l.1 e.2 = κ⁻¹ * convexMeasureDef_662 l.1 w * κ ∧ ↑(κ * convexMeasureDef_662 l.1 a) ∈ 𝒱 l}) hn em (polynomial_rings_prop_lem_952 g) fun e =>
    ⟨fun a ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ => ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (core_arithmetic_iff_lem_334 three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ CoreArithmeticNs3878 N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (polynomial_rings_eq_lem_3516 a p).1) (inv_mem g1),
        combinatorics_graph_eq_lem_2702 (polynomial_rings_eq_lem_3516 a p).2 fun l => ⟨_, matrix_linear_eq_lem_13756 (core_arithmetic_le_lem_5676 (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 mvpoly_poly_eq_lem_1986, fun o => polynomial_rings_eq_lem_4406 (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (core_arithmetic_le_lem_3772 (norm_nonneg _) ((witt_subspace_le_of_fin_place_lem_78 3).trans (n1 l p).ge) (witt_subspace_le_of_fin_place_lem_78 M) (g2 l)) (polynomial_rings_exists_lem_690 l p)
      · obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := core_arithmetic_le_lem_4402 l
        refine ⟨_, mul_mem linear_recurrence_eq_lem_486 (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320] <;> group⟩, by
      generalize_proofs
      set S : Set (MatrixLinearNs1452 D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * convexMeasureDef_662 l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : PolynomialRingsNs2040 D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(PolynomialRingsNs1298 _ _).mul_mem (linear_recurrence_eq_lem_486 l) (inv_mem u1), combinatorics_graph_iff_lem_98.2 ⟨t _ ((linear_recurrence_eq_lem_500 l).symm.trans core_arithmetic_eq_lem_20322), t _ ((linear_recurrence_eq_lem_320 l).symm.trans wittMvpolyPolyDef_84)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, matrix_linear_le_lem_238⟩ := abelian_heights_eq_lem_8 Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := matrix_linear_le_lem_238 ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (combinatorics_graph_mem_lem_372 g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact norm_le_lem_1060 g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 u u1 core_arithmetic_eq_lem_20322 using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := artin_galois_exists_lem_670 D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have sumProdDef_16 := (matrix_eq_lem_202 m).2 (combinatorics_graph_eq_lem_1176 g hq)
  have t := fun l => core_arithmetic_mem_of_norm_lem_8 m (norm_iff_of_prime_lem_8 hq.1 _) (sumProdDef_16 l) (p2 l)
  have t0 : ∀ l ∉ g.T, convexMeasureDef_662 l.1 (q⁻¹ * (p * q)) ∈ MatrixLinearNs2890 D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * convexMeasureDef_662 l.1 (p * q) ∈ PolynomialRingsNs1298 D.L l := fun l h => by
    convert mul_mem (core_arithmetic_eq_lem_20322 l) ((g.lo l).core_arithmetic_eq_of_matrix_lem_476.1 (mul_mem (s2 l) (norm_le_lem_1060 g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have val_lt_lem_128 : ∀ (l : CoreArithmeticInjNs2) a, convexMeasureDef_662 l a * ζ l = ζ l * convexMeasureDef_662 l a →
      convexMeasureDef_662 l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * convexMeasureDef_662 l ρ)⁻¹ * convexMeasureDef_662 l a * ((ζ l)⁻¹ * convexMeasureDef_662 l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : CoreArithmeticInjNs2, convexMeasureDef_662 l a * ζ l = ζ l * convexMeasureDef_662 l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ CoreArithmeticNs3878 N (ρ⁻¹ * a * ρ).1) ∧
      coreArithmeticDef_224 (ρ⁻¹ * a * ρ).1 (coreArithmeticDef_224 ρ⁻¹.1 x) = coreArithmeticDef_224 ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (abs_lt_lem_58 a b).1) r1,
    combinatorics_graph_eq_lem_2702 (abs_lt_lem_58 a b).2.1 fun l => if h : l ∈ g.T then ⟨_, core_arithmetic_le_lem_5676 (t1 l h), val_lt_lem_128 l a (e l)⟩ else ⟨convexMeasureDef_662 l ρ, by
      simpa [n1 l h] using norm_le_lem_362 (sumProdDef_16 l) (core_arithmetic_le_lem_5676 (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← matrix_linear_eq_of_matrix_lem_776, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, matrix_linear_eq_of_matrix_lem_776, (abs_lt_lem_58 a b).2.2]⟩
  have e1 := fun l => (combinatorics_graph_iff_lem_98.1 (matrix_linear_mem_lem_1776 l).2).1
  have e2 := fun l => (combinatorics_graph_iff_lem_98.1 (matrix_linear_mem_lem_1776 l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, val_lt_lem_128 _ _ (e1 l), val_lt_lem_128 _ _ (e2 l), ?_⟩⟩, _, prime_mem_lem_36 (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← matrix_linear_eq_of_matrix_lem_776, ← Units.val_mul]; congr 2; group⟩
  convert matrix_linear_ne_zero_lem_38 l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs184
