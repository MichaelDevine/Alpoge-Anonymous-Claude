import Proofs.CoreArithmetic.ConvexMeasureNs1604CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812)
variable {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {C : D'.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} {x : T.X} {g g' : T.G} {γ γ' : matrixLinearDef_768 D'.n}

theorem matrix_eq_lem_592 (h : α * o.mat g = matrixMatrixDef_106 γ.1 * α) (h' : α * o.mat g' = matrixMatrixDef_106 γ'.1 * α) : α * o.mat (g * g') = matrixMatrixDef_106 (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, matrix_eq_lem_1324, Matrix.mul_assoc]
theorem matrix_linear_iff_lem_766 : α * o.mat 1 = matrixMatrixDef_106 (1 : matrixLinearDef_768 D'.n).1 * α := by rw [map_one, Matrix.mul_one, show matrixMatrixDef_106 _ = 1 from matrix_eq_lem_1670, Matrix.one_mul]
theorem matrix_eq_lem_2332 (h : α * o.mat g = matrixMatrixDef_106 γ.1 * α) : α * o.mat g⁻¹ = matrixMatrixDef_106 γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (matrix_linear_eq_lem_8980 γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem abs_eq_lem_1172 (h : α * o.mat g = matrixMatrixDef_106 γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = matrixMatrixDef_106 (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using matrix_linear_iff_lem_766
  | succ e a => simpa only [pow_succ] using matrix_eq_lem_592 a h
theorem convex_measure_eq_lem_1706 (t : ℂˣ) (x : T.X) : IsConvexMeasureExistsPred2 o α (t • x) = IsConvexMeasureExistsPred2 o α x := congrArg (mvpoly_poly_eq_lem_4 α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem combinatorics_graph_mem_lem_208 {E : PolynomialRingsNs280} {β : CombinatoricsGraphNs978 E.n D.n ℚ} {δ : CombinatoricsGraphNs978 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : IsConvexMeasureExistsPred2 o β (g • x) = mvpoly_poly_eq_lem_4 δ (IsConvexMeasureExistsPred2 o α x) := by
  rw [IsConvexMeasureExistsPred2, IsConvexMeasureExistsPred2, o.eqv, ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_9512, h]
theorem combinatorics_graph_mem_lem_82 (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.matrix_linear_eq_lem_3452 g (m.z i) x, m.core_arithmetic_mem_lem_118 i g a]
theorem artin_galois_le_lem_368 {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.prod_ne_zero_lem_6 x; Units.ext ((mul_eq_right₀ n).1 ((schemes_curves_eq_lem_1672 t x i).symm.trans (h i)))
theorem combinatorics_graph_eq_lem_5700 {V : ValuationSubring ℂ} (r : m.WittSubspaceNs42 AlgebraicNumbers x) {t : ℂˣ} (h : m.ArtinGaloisNs1088 V (t • x)) : ∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • x) ∧ m.WittSubspaceNs42 AlgebraicNumbers (s • x) := by
  obtain ⟨c, k, u⟩ := (supp_val_iff_lem.1 h).2
  obtain ⟨i, q⟩ := coreArithmeticDef_100 k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.tensor_liouville_prop_lem_2 (by simp [e]), fun j => ?_⟩
  simpa [schemes_curves_eq_lem_1672, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem combinatorics_graph_exists_lem_420 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, IsMatrixLinearLePred76⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using IsMatrixLinearLePred76 i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (IsMatrixLinearLePred76 l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def mvpoly_poly_eq_lem (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def core_arithmetic_le_lem_90 (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (mvpoly_poly_eq_lem e l j)) * m.z (mvpoly_poly_eq_lem e j j) ^ (r - A.card)
theorem prod_exists_lem_18 (A : Finset (Fin r)) (j : Fin r) : T.PolynomialRingsNs64 r (core_arithmetic_le_lem_90 e A j) := fun s x => by
  simp only [core_arithmetic_le_lem_90, map_mul, map_prod, map_pow, schemes_curves_eq_lem_1672, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem prod_eq_lem_84 (i) : T.ev x (m.z i) = T.ev x (m.z (mvpoly_poly_eq_lem e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, mvpoly_poly_eq_lem, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem combinatorics_graph_ne_zero_lem_90 : T.ev x (m.z (mvpoly_poly_eq_lem e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.prod_ne_zero_lem_6 x; k (by rw [prod_eq_lem_84 h n, z, zero_mul])
theorem exp_norm_eq_lem (l l') : T.ev x (m.z (mvpoly_poly_eq_lem e l l')) = T.ev x (m.z (mvpoly_poly_eq_lem e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [prod_eq_lem_84 h n]
  simp only [mvpoly_poly_eq_lem, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem polynomial_rings_eq_lem_2986 (A : Finset (Fin r)) (l) : T.ev x (core_arithmetic_le_lem_90 e A l) =
    T.ev x (m.z (mvpoly_poly_eq_lem e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [core_arithmetic_le_lem_90, map_mul, map_prod, map_pow, exp_norm_eq_lem h n l, Finset.prod_congr rfl fun k _ => exp_norm_eq_lem h n k l]
  generalize T.ev x (m.z (mvpoly_poly_eq_lem e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem core_arithmetic_le_lem_4808 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (mvpoly_poly_eq_lem e j j)))) ∧
      ∀ A l, N (T.ev x (core_arithmetic_le_lem_90 e A l)) ≤ N (T.ev x (m.z (mvpoly_poly_eq_lem e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [prod_eq_lem_84 h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [polynomial_rings_eq_lem_2986 h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem val_iff_lem_50 (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (core_arithmetic_le_lem_4808 h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [prod_eq_lem_84 h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (combinatorics_graph_ne_zero_lem_90 h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem combinatorics_graph_eq_lem_5586 : IsPolynomialRingsIffPred54 := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_exists_lem_1094 h
  obtain ⟨a, e, v, cd, ch⟩ := is.prodDef_104
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (IsConvexMeasureExistsPred2 o α x) (e i j) := v
  have mem : ∀ x, IsConvexMeasureExistsPred2 o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (convex_measure_eq_lem_1706 s x).symm⟩, fun p w => supp_val_iff_lem_4.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => combinatorics_graph_mem_lem_208 k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : IsConvexMeasureExistsPred2 o α x = y := (congrArg _ q).trans ((core_arithmetic_eq_lem_9512 α β y).symm.trans (by rw [polynomial_rings_eq_lem_4406, matrix_linear_ne_zero_lem_240]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (combinatorics_graph_ne_zero_lem_90 (v x) n))⁻¹ • x, convex_measure_eq_lem_1706 _ _, fun r i => ?_⟩
    rw [schemes_curves_eq_lem_1672, prod_eq_lem_84 (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (combinatorics_graph_ne_zero_lem_90 (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (mvpoly_poly_eq_lem e l j)) (r (mvpoly_poly_eq_lem e l' j)))
    rwa [exp_norm_eq_lem (v x) n l, exp_norm_eq_lem (v x) n l', mul_div_mul_left _ _ (combinatorics_graph_ne_zero_lem_90 (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [IsConvexMeasureExistsPred2, ← core_arithmetic_eq_lem_9512, mvpoly_poly_eq_lem_1986, matrix_linear_ne_zero_lem_240] using congrArg (mvpoly_poly_eq_lem_4 β) q
  · obtain ⟨j, n, u⟩ := combinatorics_graph_exists_lem_420 w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (val_iff_lem_50 (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (mvpoly_poly_eq_lem e l j) 1 + .single (mvpoly_poly_eq_lem e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨mvpoly_poly_eq_lem e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [mvpoly_poly_eq_lem]⟩⟩, fun i s =>
        (val_iff_lem_50 (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (IsConvexMeasureExistsPred2 o α x) l / C.θ 3 (IsConvexMeasureExistsPred2 o α x) j) = 1 ∧ i = mvpoly_poly_eq_lem e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [mvpoly_poly_eq_lem, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, polynomial_rings_eq_lem_4406, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * o.mat g = matrixMatrixDef_106 γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, matrix_eq_lem_592 b d⟩⟩,
      1, one_mem _, matrix_linear_iff_lem_766⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, matrix_eq_lem_2332 b⟩⟩
    obtain ⟨M, m1, -, log_sum_prod_exists_lem⟩ := (matrix_linear_mem_lem_14 D D' α (core_arithmetic_eq_lem_7758 h)).2 N p
    have l : m.ConvexMeasureSitesNs A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (log_sum_prod_exists_lem γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, core_arithmetic_le_lem_6248 t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.core_arithmetic_eq_of_matrix_lem_476 g).1 g.2
        ⟨_, core_arithmetic_exists_lem_1084 (mul_mem (mul_mem c (core_arithmetic_le_lem_6248 t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using core_arithmetic_eq_lem_17386 δ.mul_inv (core_arithmetic_mem_lem_1012 a)), matrix_eq_lem_592 (matrix_eq_lem_592 f b) (matrix_eq_lem_2332 f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al val_iff_lem_160 => ?_⟩
    obtain ⟨G, _, _, -, κ, mvpoly_poly_ideal_mem_lem_34, linear_recurrence_eq_lem_486, cd, -⟩ := l.SchemesCurvesNs32 ⊤
    haveI := Fact.mk hq
    obtain ⟨s, h_step_hyp_2702⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ val_iff_lem_160)
    obtain ⟨g, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 s
    obtain ⟨γ, c, f⟩ := (is.core_arithmetic_eq_of_matrix_lem_476 g).1 g.2
    obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := nat_deg_exists_lem hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ artin_galois_eq_lem_6518)
    exact n1 (h_step_hyp_2702 ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((linear_recurrence_eq_lem_486 _).2 ⟨_, core_arithmetic_exists_lem_1084 (pow_mem c n) polynomial_rings_not_lem_24, abs_eq_lem_1172 f n⟩)))

theorem combinatorics_graph_eq_lem_3974 : IsMatrixLinearLtPred26 := by
  intro T D D' o α C m h is
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := combinatorics_graph_eq_lem_5586 T D D' o α C m h is
  obtain ⟨ζ, norm_abs_le_lem_50, mk⟩ := is.core_arithmetic_eq_lem_2488
  refine ⟨ζ, norm_abs_le_lem_50, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, polynomial_rings_eq_lem_2330, abelianHeightsDef_16, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have submoduleDef_176 : ∀ {x x'}, T.CombinatoricsGraphNs820 σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.core_arithmetic_mem_lem_118 i g (l.le a), abelianHeightsDef_16]
  have key : ∀ x x' v, C.SchemesCurvesNs244 σ (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') v → MatrixLinearNs774 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.CombinatoricsGraphNs820 σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (core_arithmetic_dvd_lem_168 b (matrix_eq_lem_450 c))
    simpa [artin_galois_le_lem_368 fun i => (submoduleDef_176 q i).trans (e i).symm] using q
  refine ⟨Φ, polynomial_rings_eq_lem_2330, abelianHeightsDef_16, fun f r g a => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := polynomial_rings_exists_lem_554 matrix_abs_lt_lem_2 (T := matrixLinearDef_1564 C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (polynomial_rings_eq_lem_4406 x').1
  obtain ⟨x, rfl, -⟩ := mvpoly_poly_eq_lem_1986 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.core_arithmetic_eq_of_matrix_lem_476 _).1 (inv_mem a)
  have matrix_linear_mem_lem_1776 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [schemes_curves_eq_lem_1672, ← submoduleDef_176 q i]
  rw [← convex_measure_eq_lem_1706 (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (core_arithmetic_dvd_lem_168 e c) matrix_linear_mem_lem_1776 _ (m.val_exists_lem_148.1 (l.artin_galois_exists_of_submodule_lem ⊤ a (artin_galois_mem_lem_678 r))).1, artin_galois_eq_lem_146, artin_galois_eq_lem_146]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (core_arithmetic_eq_lem_17386 γ.mul_inv (core_arithmetic_dvd_lem_168 e c)) (fun i => by rw [combinatorics_graph_mem_lem_82 (inv_mem a), combinatorics_graph_mem_lem_82 (inv_mem a), matrix_linear_mem_lem_1776]) f r).symm
  rw [combinatorics_graph_mem_lem_208 w, combinatorics_graph_mem_lem_208 w, core_arithmetic_eq_lem_4192, core_arithmetic_eq_lem_4192]
  exact core_arithmetic_exists_lem_754 ((matrix_abs_lt_lem_2 _ (matrixLinearDef_1564 C) _ _ _ _ n).2.2.1 γ t).2 t

theorem norm_le_lem_276 (m : T.MatrixLinearNs1644) {f : T.R} (d : T.PolynomialRingsNs64 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin AlgebraicNumbers (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.prod_ne_zero_lem_6 x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.PolynomialRingsNs64 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.matrix_linear_mem_lem_1776 j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem schemes_curves_mem_lem_272 (D : PolynomialRingsNs280) : ∃ d, ArtinGaloisNs3002 D D d 1 := by simpa only [show matrixMatrixDef_106 (1 : matrixLinearDef_768 D.n).1 = 1 from matrix_eq_lem_1670] using core_arithmetic_exists_lem_732 (one_mem (D.core_arithmetic_eq_of_matrix_lem_476 3))
theorem tower (matrixDetMatrixDef_20 : IsMatrixExistsPred248) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) : ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := matrixDetMatrixDef_20 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨schemes_curves_mem_lem_272 D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem norm_sum_prod_mem_lem {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearNs2372.ConvexMeasureNs1122 (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.normSumProdDef D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.normSumProdDef, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem matrix_linear_eq_lem_4950 : IsCoreArithmeticEqPred2258 := by
  intro dep fin matrixDetMatrixDef_20 mvpoly_poly_ideal_mem_lem_2 core_arithmetic_lt_lem_330 matrix_linear_le_of_matrix_lem_2 D C
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 C
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 C m (schemes_curves_mem_lem_272 D) is
  obtain ⟨a, e, v, -⟩ := is.prodDef_104
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (IsConvexMeasureExistsPred2 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => core_arithmetic_exists_lem_762 ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => polynomial_rings_eq_lem_3516 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => norm_le_lem_276 m (artin_galois_eq_lem_2514 (g := g t.1) (m.matrix_linear_mem_lem_1776 t.2))
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ sumDef_200)
  obtain ⟨A₀, a0, -⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ sumDef_200
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => core_arithmetic_lt_lem_330 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (core_arithmetic_le_lem_90 e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using zmod_eq_lem_358 (prod_exists_lem_18 e t.1 t.2) (tot_deg_le_of_mvpoly_poly_lem_204 (m.matrix_linear_mem_lem_1776 (mvpoly_poly_eq_lem e t.2 t.2)) (C.r 3)))
    (fun i => tot_deg_le_of_mvpoly_poly_lem_204 (artin_galois_eq_lem_2514 (prod_exists_lem_18 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (polynomial_rings_eq_lem_4406 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := combinatorics_graph_exists_lem_420 nnnormHom (B.model.ne _ (polynomial_rings_eq_lem_4406 x).1)
      obtain ⟨j', n', u'⟩ := combinatorics_graph_exists_lem_420 nnnormHom (B.model.ne _ (polynomial_rings_eq_lem_4406 (g i • x)).1)
      obtain ⟨A, k', IsMatrixLinearLePred76⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) l / C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [norm_sum_prod_mem_lem _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (norm_sum_prod_mem_lem _ ((B.sep _ (polynomial_rings_eq_lem_4406 (g i • x)).1 _ (k.1.2.2.2 _ (polynomial_rings_eq_lem_4406 x).1)).2
        ⟨δ, dl, (core_arithmetic_eq_lem_9512 _ _ _).trans (by rw [polynomial_rings_exists_lem_690 _ _ x (hg i)]; exact core_arithmetic_eq_lem_4192 _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ IsMatrixLinearLePred76) 2))
      have sqrtNormIntegralDef := (c2 (i, mvpoly_poly_eq_lem e j j) (g i • x) _ (core_arithmetic_le_lem_4808 (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have core_arithmetic_le_lem_1308 : ‖T.ev x (core_arithmetic_le_lem_90 e t.1 t.2)‖ ≤ ‖T.ev x (m.z (mvpoly_poly_eq_lem e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (IsConvexMeasureExistsPred2 o 1 x) k / C.θ 3 (IsConvexMeasureExistsPred2 o 1 x) j‖ := by
        exact_mod_cast (core_arithmetic_le_lem_4808 (v x) n nnnormHom u).2 t.1 t.2
      have core_arithmetic_le_lem_2090 : ‖_‖ ≤ ‖T.ev x (m.z (mvpoly_poly_eq_lem e j j))‖ := (core_arithmetic_le_lem_4808 (v x) n nnnormHom u).1 (mvpoly_poly_eq_lem e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.matrix_linear_eq_lem_3452] at sqrtNormIntegralDef
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, artin_galois_eq_lem_146, inv_inv, polynomial_rings_eq_lem_2986 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (core_arithmetic_le_lem_1308.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sqrtNormIntegralDef _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (core_arithmetic_le_lem_2090.trans sqrtNormIntegralDef) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_12162 key) (matrix_linear_eq_lem_12162 fun i => (mvpoly_poly_ideal_mem_lem_2 T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, matrix_linear_mem_lem_1776⟩ : ∃ x, IsConvexMeasureExistsPred2 o 1 x = y ∧ T.ev x (m.z (mvpoly_poly_eq_lem e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := mvpoly_poly_eq_lem_1986 y hy
    exact ⟨(Units.mk0 _ (combinatorics_graph_ne_zero_lem_90 (v x) n))⁻¹ • x, convex_measure_eq_lem_1706 _ _, by simp [schemes_curves_eq_lem_1672, combinatorics_graph_ne_zero_lem_90 (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := combinatorics_graph_exists_lem_420 V.valuation.toMonoidWithZeroHom (B.model.ne _ (polynomial_rings_eq_lem_4406 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) l / C.θ 3 (IsConvexMeasureExistsPred2 o 1 (g i • x)) j', core_arithmetic_exists_lem_664 (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← polynomial_rings_exists_lem_690 _ _ x (hg i), ← (polynomial_rings_eq_lem_4406 _).2.2.2, ← (polynomial_rings_eq_lem_4406 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.polynomialRingsDef_124 _ _ _ ▸ t)⟩⟩
  have artinGaloisDef_98 := (V.valuation_le_one_iff _).2 (val_lt_lem_84 (fun i => by rw [prod_eq_lem_84 (v x) n, matrix_linear_mem_lem_1776, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (mvpoly_poly_eq_lem e j' j')))).1 (by rw [artin_galois_eq_lem_12]; exact m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 V _))))
  rw [artin_galois_eq_lem_146, inv_inv] at artinGaloisDef_98
  rw [map_mul, map_pow, polynomial_rings_eq_lem_2986 (v x) n, matrix_linear_mem_lem_1776, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, artin_galois_eq_lem_146, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((core_arithmetic_le_lem_4808 (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' artinGaloisDef_98 _))) 2)

end PureShimura.ConvexMeasureNs1604
