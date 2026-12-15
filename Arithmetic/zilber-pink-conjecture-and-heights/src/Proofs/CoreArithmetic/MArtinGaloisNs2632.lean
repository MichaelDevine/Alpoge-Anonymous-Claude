import Proofs.CoreArithmetic.MCombinatoricsGraphExists
import Proofs.WittSubspace.MWittSubspaceEq
import Proofs.MatrixLinear.MMatrixLinearClosed
import Proofs.CoreArithmetic.CombinatoricsGraphNs184MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720 RealInnerProductSpace IsUltrametricDist
open W (CoreArithmeticNs4008 artin_galois_iff_lem_86)
variable {D : PolynomialRingsNs280} {r : ℕ} [hr : Fact r.Prime]

structure ArtinGaloisNs2632 {G : Type} [Group G] [TopologicalSpace G] (x : Fin 3 → Fin 3 → ℚ_[r] → G) : Prop where
  matrix_linear_le_lem_368 : ∀ i j, i ≠ j → Continuous (x i j) ∧ x i j 0 = 1 ∧ ∀ a b, x i j (a + b) = x i j a * x i j b
  polynomialRingsDef_124 : ∀ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j → ∀ a b, x i j a * x j k b = x j k b * x i j a * x i k (a * b) ∧
    Commute (x i k a) (x i j b) ∧ Commute (x i k a) (x j k b)
theorem matrix_linear_eq_of_sum_lem_14 {Z} (T : PolynomialRingsNs1402 D Z) (G : Subgroup (GL (Fin D.n) ℚ_[r])) (m : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, contDef_48 n t ∈ G) :
    ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ArtinGaloisNs2632 x ∧ ∀ i j (d : i ≠ j) t, (x i j t).1 = contDef_48 (T.witt_subspace_exists_lem_2 d) t := by
  obtain ⟨x, h⟩ : ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ∀ i j (d : i ≠ j) t, x i j t = ⟨contDef_48 (T.witt_subspace_exists_lem_2 d) t, m _ _ t⟩ :=
    ⟨fun i j t => if d : i ≠ j then ⟨contDef_48 (T.witt_subspace_exists_lem_2 d) t, m _ _ t⟩ else 1, fun i j d t => dif_pos d⟩
  have c0 : ∀ {A B : IsPolynomialRingsEqPred490 D.n ℚ_[r]}, ad D.L _ A *ᵥ B = 0 → ∀ a b : ℚ_[r], Commute (ad D.L _ (a • A)) (ad D.L _ (b • B)) := fun e a b =>
    sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, matrix_linear_eq_zero_lem_1314 a, smul_mulVec, mulVec_smul, e, smul_zero, smul_zero, sum_eq_zero_lem_176])
  have c1 : ∀ {i j k l} (d : i ≠ j) (d' : k ≠ l), ad D.L _ (Z i j) *ᵥ Z k l = 0 → ∀ a b, Commute (x i j a) (x k l b) := fun d d' e a b => by
    rw [h _ _ d, h _ _ d']
    exact Subtype.ext (Units.ext (mvpoly_poly_eq_lem_416 (mvpoly_poly_eq_lem_416 (c0 e a b).symm.eq (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d) a) (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d) a)).symm
      (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d') b) (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d') b)))
  refine ⟨x, ⟨fun i j d => ?_, fun i j k ⟨d, p, q⟩ a b => ?_⟩, fun i j d t => by rw [h i j d]⟩
  · rw [funext (h i j d)]
    exact ⟨(cont_eq_lem_292 (T.witt_subspace_exists_lem_2 d)).1.subtype_mk _, Subtype.ext (cont_eq_lem_292 (T.witt_subspace_exists_lem_2 d)).2, fun a b => Subtype.ext (Units.ext (show tot_deg_exists_of_mvpoly_poly_lem_8 D _ = tot_deg_exists_of_mvpoly_poly_lem_8 D _ * tot_deg_exists_of_mvpoly_poly_lem_8 D _ by
      rw [tot_deg_exists_of_mvpoly_poly_lem_8, add_smul, matrix_linear_eq_lem_7480]
      exact IsNilpotent.exp_add_of_commute (c0 (matrix_linear_eq_zero_lem_986 _) a b) (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d) a) (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d) b)))⟩
  obtain ⟨-, e1, e2⟩ := (T.rel i k p.symm).2 j d.symm q.symm
  refine ⟨?_, c1 p.symm d e1 a b, c1 p.symm q.symm e2 a b⟩
  rw [h _ _ d, h _ _ q.symm, h _ _ p.symm]
  exact Subtype.ext (Units.ext (deriv_sum_eq_of_mvpoly_poly_lem (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 d) a) (matrix_linear_eq_lem_8324 (T.witt_subspace_exists_lem_2 q.symm) b) (by
    rw [← matrix_linear_eq_lem_4996, matrix_linear_eq_zero_lem_1314 a, smul_mulVec, mulVec_smul, smul_smul, show ad D.L _ (Z i j) *ᵥ Z j k = _ from ((T.rel i j d).2 k p q).1])
    (c0 e1 _ a) (c0 e2 _ b)))
section
variable {G : Type} [Group G] [TopologicalSpace G] {x : Fin 3 → Fin 3 → ℚ_[r] → G} (h : ArtinGaloisNs2632 x)
include h
theorem ArtinGaloisNs2632.core_arithmetic_eq_lem_90 {i j} (d : i ≠ j) (a) : (x i j a)⁻¹ = x i j (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← (h.matrix_linear_le_lem_368 i j d).2.2, add_neg_cancel, (h.matrix_linear_le_lem_368 i j d).2.1])
theorem ArtinGaloisNs2632.convexMeasureDef_2 {i j} (d : i ≠ j) (a) : Tendsto (fun m : ℕ => x i j a ^ r ^ m) atTop (𝓝 1) := by
  have : ∀ N : ℕ, x i j (N * a) = x i j a ^ N := fun N => by
    induction N with
    | zero => simp [(h.matrix_linear_le_lem_368 i j d).2.1]
    | succ N ih => rw [Nat.cast_succ, add_one_mul, (h.matrix_linear_le_lem_368 i j d).2.2, ih, pow_succ]
  simp only [← this, Nat.cast_pow, ← (h.matrix_linear_le_lem_368 i j d).2.1]
  exact ((h.matrix_linear_le_lem_368 i j d).1.tendsto 0).comp (zero_mul a ▸ core_arithmetic_ne_zero_lem_778.mul_const a)
theorem ArtinGaloisNs2632.sum_exists_of_lin_indep_lem {g k : G} (a : g ∈ Subgroup.zpowers (x 2 0 (r : ℚ_[r])⁻¹)) (b : k ∈ Subgroup.closure {x 0 1 1, x 1 2 1}) :
    (∃ t, ‖t‖ ≤ r ∧ g = x 2 0 t) ∧ ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ k = x 0 1 a * x 1 2 b * x 0 2 c := by
  have u : ∀ {a b : ℚ_[r]} {c : ℝ}, ‖a‖ ≤ c → ‖b‖ ≤ c → ‖a + b‖ ≤ c := fun a b => (norm_add_le_max _ _).trans (max_le a b)
  have ad := fun i j d => (h.matrix_linear_le_lem_368 i j d).2.2
  refine ⟨(Subgroup.zpowers_le (H := ⟨⟨⟨{g | ∃ t : ℚ_[r], ‖t‖ ≤ r ∧ g = x 2 0 t}, fun ⟨s, a, e⟩ ⟨t, b, f⟩ =>
    ⟨s + t, u a b, by rw [e, f, ad 2 0 (by decide)]⟩⟩, 0, by simp, (h.matrix_linear_le_lem_368 2 0 (by decide)).2.1.symm⟩, fun ⟨s, a, e⟩ =>
      ⟨-s, by rwa [norm_neg], by rw [e, h.core_arithmetic_eq_lem_90 (by decide)]⟩⟩)).2 ⟨_, by simp, rfl⟩ a, ?_⟩
  have st : ∀ s : ℚ_[r], ‖s‖ ≤ 1 → ∀ g, g = x 0 1 s ∨ g = x 1 2 s → ∀ k, (∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧
      k = x 0 1 a * x 1 2 b * x 0 2 c) → ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ g * k = x 0 1 a * x 1 2 b * x 0 2 c := by
    rintro s n _ (rfl | rfl) _ ⟨a, b, c, ⟨p, q, w⟩, rfl⟩
    · exact ⟨s + a, b, c, ⟨u n p, q, w⟩, by simp only [ad 0 1 (by decide), mul_assoc]⟩
    refine ⟨a, s + b, -(a * s) + c, ⟨p, u n q, u (by rw [norm_neg, norm_mul]; exact mul_le_one₀ p (norm_nonneg _) n) w⟩, ?_⟩
    rw [ad 1 2 (by decide), ad 0 2 (by decide), ← h.core_arithmetic_eq_lem_90 (by decide), ← mul_assoc (x 0 1 a), (h.polynomialRingsDef_124 0 1 2 (by decide) a s).1,
      mul_assoc _ (x 0 2 _), (h.polynomialRingsDef_124 0 1 2 (by decide) _ b).2.2.eq]
    group
  induction b using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, 0, by simp, by simp [h.matrix_linear_le_lem_368]⟩
  | mul_left g m k _ ih => exact st 1 (by simp) g m k ih
  | inv_mul_cancel g m k _ ih =>
    exact st (-1) (by simp) _ (m.imp (fun e => e ▸ h.core_arithmetic_eq_lem_90 (by decide) 1) fun e : g = _ => e ▸ h.core_arithmetic_eq_lem_90 (by decide) 1) k ih
end

theorem coreArithmeticDef_1216 (tau : IsPrimeCoprimeExistsPred2) (schemes_curves_eq_lem_1218 : AnalyticSubmoduleStruct) (matrix_linear_eq_lem_1756 : IsMatrixLinearExistsPred252) (sp : W.IsPolynomialRingsNeZeroPred D) (matrix_le_lem_74 : 16 ≤ r) {Z} (T : PolynomialRingsNs1402 D Z) {ν : CoreArithmeticNs1920 D.n ℚ_[r] → ℝ → Prop} {c : ℝ}
    (n1 : ν 1 1) (polynomial_rings_not_lem_24 : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) (convexMeasureDef_106 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z i j)) c)
    {Δ : Type} [Group Δ] (a : Δ →* CoreArithmeticNs1920 D.n ℚ) (ha : ∀ α, α ∈ CoreArithmeticNs1252 D r 3 ↔ ∃ δ, a δ = α) (R : CoreArithmeticNs42 Δ)
    (matrix_linear_le_lem_2338 : Dense {v | ∃ j, R.ConvexMeasureConeNs2 {δ | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j), matrixMatrixDef_106 γ = a δ} v}) {u v e : R.H} (e1 : R.ConvexMeasureConeNs2 Set.univ e) (e2 : ‖e‖ = 1)
    (eg : ∀ w j, R.ConvexMeasureConeNs2 {δ | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j), matrixMatrixDef_106 γ = a δ} w → CoreArithmeticNs4008 D ⊆ closure (artin_galois_iff_lem_86 '' (a '' {δ | R.π δ w = w})) → ⟪w, u⟫ = ⟪w, v⟫)
    {j : ℕ} (lt : ‖u‖ * ‖v‖ < 2 ^ j * ⟪u, e⟫ ^ 2) : ∃ δ g, ⟪R.π δ u, v⟫ ≠ 0 ∧ ν g ((c ^ 4) ^ (j + 1)) ∧ ‖core_arithmetic_eq_lem_218 (a δ) - g‖ < 1 := by
  have matrix_linear_le_lem_238 : 3 < r := by omega
  obtain ⟨p, hp⟩ : ∃ p : Δ →* GL (Fin D.n) ℚ_[r], ∀ δ, (p δ).1 = core_arithmetic_eq_lem_218 (a δ) := ⟨((coeff_deg_sum_mem_lem ℚ_[r]).toMonoidHom.comp a).toHomUnits, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (GL (Fin D.n) ℚ_[r]), (G : Set _) = closure (Set.range p) := ⟨p.range.topologicalClosure, rfl⟩
  have cG : IsClosed (G : Set (GL (Fin D.n) ℚ_[r])) := hG ▸ isClosed_closure
  have h_step_hyp_58310 : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, contDef_48 n t ∈ G := fun Y n t => hG.ge
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (Metric.mem_closure_iff.2 fun ε e => by
      obtain ⟨α, m, d⟩ := matrix_linear_eq_lem_1756 D r 3 _ (CoreArithmeticNs2568.CombinatoricsGraphNs184.core_arithmetic_le_lem_4224 sp) three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 matrix_linear_le_lem_238.ne) (matrix_linear_eq_lem_8324 n t) ε e
      obtain ⟨δ, rfl⟩ := (ha α).1 m
      exact ⟨_, ⟨_, ⟨δ, rfl⟩, hp δ⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_iff_lem e).2 d⟩))
  obtain ⟨q, hq⟩ : ∃ q : Δ →* G, ∀ δ, (q δ).1 = p δ := ⟨p.codRestrict G fun δ => hG.ge (subset_closure ⟨δ, rfl⟩), fun _ => rfl⟩
  have dq : DenseRange q := Subtype.dense_iff.2 (hG.le.trans (closure_mono (by rintro _ ⟨δ, rfl⟩; exact ⟨_, ⟨δ, rfl⟩, hq δ⟩)))
  have IsNormLePred22 : Continuous fun g : G => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  replace matrix_linear_le_lem_2338 : Dense {v | ∃ O, IsOpen O ∧ 1 ∈ O ∧ R.ConvexMeasureConeNs2 (q ⁻¹' O) v} := matrix_linear_le_lem_2338.mono fun w h => h.elim fun j f =>
    ⟨_, isOpen_lt (IsNormLePred22.sub continuous_const).norm continuous_const, show ‖(1 : CoreArithmeticNs1920 D.n ℚ_[r]) - 1‖ < ‖(r : ℚ_[r])‖ ^ j by
      rw [sub_self, norm_zero]; exact pow_pos abelianHeightsDef_526 j, fun δ m => f δ (core_arithmetic_exists_of_norm_lem matrix_linear_le_lem_238 ((ha _).2 ⟨δ, rfl⟩) (by rw [← hp, ← hq]; exact m))⟩
  obtain ⟨π, p1, p2⟩ := tac_step_34 Δ G q R dq (matrix_linear_le_lem_2338.mono fun w h => h.imp fun O o => ⟨o.1.mem_nhds o.2.1, o.2.2⟩)
  obtain ⟨x, hx, ex⟩ := matrix_linear_eq_of_sum_lem_14 T G h_step_hyp_58310
  obtain ⟨y, hy⟩ : ∃ y, y = ![x 0 1 1, x 1 2 1, x 2 0 (r : ℚ_[r])⁻¹] := ⟨_, rfl⟩
  obtain ⟨u₀, linear_recurrence_eq_lem_96, artin_galois_eq_lem_252⟩ : ∃ u₀, (∀ i, π (y i) u₀ = u₀) ∧ ∀ w, (∀ i, π (y i) w = w) → ⟪w, u - u₀⟫ = 0 := by
    obtain ⟨P, hP⟩ := W.split ⟨⟨⟨{w | ∀ i, π (y i) w = w}, fun a b i => by rw [map_add, a i, b i]⟩, fun i => map_zero _⟩,
      fun c w a i => by rw [map_smul, a i]⟩ (show IsClosed {w | ∀ i, π (y i) w = w} from
        Set.setOf_forall _ ▸ isClosed_iInter fun i => isClosed_eq (π (y i)).continuous continuous_id)
    exact ⟨P u, hP u⟩
  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g, g ∈ S ↔ π g u₀ = u₀ :=
    ⟨⟨⟨⟨{g | π g u₀ = u₀}, fun {g _} a b => by rw [Set.mem_setOf_eq, map_mul]; exact (congrArg (π g) b).trans a⟩, by simp⟩,
      fun {g} a => by rw [Set.mem_setOf_eq, map_inv]; exact (π g).symm_apply_eq.2 (Eq.symm a)⟩, fun _ => Iff.rfl⟩
  have cS : IsClosed (S : Set G) := Set.ext hS ▸ isClosed_eq (p2 u₀).1 continuous_const
  have idealDef_180 : ∀ δ, (∃ g ∈ S.map G.subtype, g.1 = core_arithmetic_eq_lem_218 (a δ)) → R.π δ u₀ = u₀ := by
    rintro δ ⟨_, ⟨g, m, rfl⟩, e⟩
    rw [← p1, show q δ = g from Subtype.ext (Units.ext (by rw [hq, hp]; exact e.symm))]
    exact (hS g).1 m
  have polynomial_rings_mem_lem_360 : ∀ i j t, i ≠ j → x i j t ∈ S := (gen G r).1 x S cS (fun i j d => ⟨(hx.matrix_linear_le_lem_368 i j d).1, fun a b => ⟨(hx.matrix_linear_le_lem_368 i j d).2.2 a b,
    fun k p q => by
      have c := hx.polynomialRingsDef_124 i j k ⟨d, p, q⟩
      rw [(c a b).1, ← ((c _ b).2.2.mul_right (c _ a).2.1).eq]; group⟩⟩)
    ((hS _).2 (by subst hy; exact linear_recurrence_eq_lem_96 0)) ((hS _).2 (by subst hy; exact linear_recurrence_eq_lem_96 1)) ((hS _).2 (by subst hy; exact linear_recurrence_eq_lem_96 2))
  obtain ⟨⟨i, g1⟩, g2⟩ := convex_measure_eq_lem_2338 tau schemes_curves_eq_lem_1218 D r (S.map G.subtype) sp matrix_linear_le_lem_238 T (cG.isClosedEmbedding_subtypeVal.isClosedMap _ cS)
    (fun i j d t => ⟨_, polynomial_rings_mem_lem_360 i j t d, ex i j d t⟩) (by
      rintro _ ⟨s, m, rfl⟩ Y n t
      exact ⟨⟨_, h_step_hyp_58310 Y n 1⟩, (hS _).2 ((gen G r).2 ⟨R.H, π⟩ u₀ s _ (p2 u₀).1 ((hS s).1 m) (tendsto_subtype_rng.2 t)), rfl⟩)
  have linear_recurrence_eq_lem_486 : ⟪u₀, u⟫ = ⟪u₀, v⟫ := eg u₀ i (fun δ h => h.elim fun γ m => idealDef_180 δ (m.2 ▸ g1 γ m.1)) (g2.trans (closure_mono (Set.image_mono
    fun α m => ((ha α).1 m.1).elim fun δ e => ⟨δ, idealDef_180 δ (by rw [e]; exact m.2), e⟩)))
  have linear_recurrence_eq_lem_500 : ⟪u, e⟫ ^ 2 ≤ |⟪u₀, v⟫| := by
    have a := artin_galois_eq_lem_252 u₀ linear_recurrence_eq_lem_96
    have b := artin_galois_eq_lem_252 e fun i => (p2 e).2 _ isOpen_univ e1 _ trivial
    rw [inner_sub_right, sub_eq_zero] at a b
    rw [← linear_recurrence_eq_lem_486, a, real_inner_comm, b, real_inner_self_eq_norm_sq, abs_pow]
    exact sq_le_sq.2 (by simpa [e2] using abs_real_inner_le_norm e u₀)
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ i j t, i ≠ j → Dense {w | ∃ m, π (x i j t ^ r ^ m) w = w} := fun i j t d => matrix_linear_le_lem_2338.mono fun w h => h.elim fun O o =>
    ((hx.convexMeasureDef_2 d t).eventually (o.1.mem_nhds o.2.1)).exists.imp fun _ => (p2 w).2 O o.1 o.2.2 _
  have linear_recurrence_eq_lem_320 := fun i j k d a b => And.intro (hx.polynomialRingsDef_124 i j k d a b).1 (And.intro (hx.polynomialRingsDef_124 i j k d (a * b) a).2.1
    (And.intro (hx.polynomialRingsDef_124 i j k d (a * b) b).2.2 (mvpoly_poly_tot_deg_le_lem_236 i k (a * b) d.2.1.symm)))
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := abelian_heights_eq_lem_3072 G ⟨R.H, π⟩ y ![x 0 2 (1 * 1), x 1 0 (1 * (r : ℚ_[r])⁻¹), x 2 1 ((r : ℚ_[r])⁻¹ * 1)] r j u v u₀ hr.1 matrix_le_lem_74
    (fun i => by
      subst hy
      fin_cases i
      exacts [linear_recurrence_eq_lem_320 0 1 2 (by decide) _ _, linear_recurrence_eq_lem_320 1 2 0 (by decide) _ _, linear_recurrence_eq_lem_320 2 0 1 (by decide) _ _])
    (Set.forall_mem_range.2 linear_recurrence_eq_lem_96) (fun w f => (real_inner_comm _ _).trans (artin_galois_eq_lem_252 w (Set.forall_mem_range.1 f)))
    (lt.trans_le (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (by positivity)))
  have sz : ν (s.map fun p : G × G => p.1 * p.2).prod.1.1 ((c ^ 4) ^ s.length) := by
    clear s1 witt_subspace_eq_lem_2272
    subst hy
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1.pos
    have polynomial_rings_le_lem_1608 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (x i j t).1.1 c := fun i j d t m => by rw [ex i j d]; exact convexMeasureDef_106 i j d t m
    induction s with
    | nil => exact n1
    | cons b s ih =>
      obtain ⟨⟨m1, log_sum_prod_exists_lem⟩, abelian_heights_eq_lem_2914⟩ := List.forall_mem_cons.1 s2
      obtain ⟨⟨t, a1, a2⟩, a, b', c', ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, polynomial_rings_exists_lem_690⟩ := hx.sum_exists_of_lin_indep_lem m1 log_sum_prod_exists_lem
      rw [List.map_cons, List.prod_cons, List.length_cons, a2, polynomial_rings_exists_lem_690, show (c ^ 4) ^ (s.length + 1) = c * (c * c * c) * (c ^ 4) ^ s.length by ring]
      exact polynomial_rings_not_lem_24 _ _ _ _ (polynomial_rings_not_lem_24 _ _ _ _ (polynomial_rings_le_lem_1608 2 0 (by decide) t a1) (polynomial_rings_not_lem_24 _ _ _ _ (polynomial_rings_not_lem_24 _ _ _ _ (polynomial_rings_le_lem_1608 0 1 (by decide) a (mvpoly_poly_eq_lem_1986.trans r1))
        (polynomial_rings_le_lem_1608 1 2 (by decide) b' (polynomial_rings_eq_lem_4406.trans r1))) (polynomial_rings_le_lem_1608 0 2 (by decide) c' (polynomial_rings_eq_lem_3516.trans r1)))) (ih abelian_heights_eq_lem_2914)
  generalize (s.map fun p : G × G => p.1 * p.2).prod = w at witt_subspace_eq_lem_2272 sz
  obtain ⟨δ, d1, d2⟩ := dq.exists_mem_open ((isOpen_ne_fun ((p2 u).1.inner (continuous_const (y := v))) (continuous_const (y := 0))).inter
    (isOpen_lt (IsNormLePred22.sub (continuous_const (y := w.1.1))).norm (continuous_const (y := 1)))) ⟨w, witt_subspace_eq_lem_2272, by simp⟩
  exact ⟨δ, _, p1 δ ▸ d1, s1 ▸ sz, by rw [← hp, ← hq]; exact d2⟩

end PureShimura.CoreArithmeticNs3740.M
