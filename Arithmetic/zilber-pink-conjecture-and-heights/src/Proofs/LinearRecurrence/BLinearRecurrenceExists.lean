import Proofs.ArtinGalois.BArtinGaloisLt
import Proofs.MatrixLinear.MatrixLinearNs2860ArtinGalois98

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open Filter Topology
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {F : Type} [Field F]
theorem linear_recurrence_exists_lem_62 {W : CoreArithmeticNs1920 n F} {S : Set (CoreArithmeticNs1920 n F)} {𝒜 : Subalgebra F (CoreArithmeticNs1920 n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem poly_matrix_ncard_le_lem {W A B : CoreArithmeticNs1920 n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem abs_mem_lem_300 {g x : CoreArithmeticNs1920 n F} {V : CoreArithmeticNs2466 n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem submodule_iff_lem_76 {V : CoreArithmeticNs2466 n F} {a : IsPolynomialRingsEqPred490 n F} : a ∈ matrix_linear_prop_lem_2132 L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910 a, neg_mem_iff]
theorem separable_prop_of_poly_lem_4 {W A x x' : CoreArithmeticNs1920 n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (poly_matrix_ncard_le_lem h _).eq, minpoly.aeval, mul_zero]
theorem linear_recurrence_le_lem_56 {J} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {g ε : CoreArithmeticNs1920 n ℂ} {a : IsPolynomialRingsEqPred490 n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : MatrixLinearNs2814 L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : poly_exists_lem_4 (ε * g + (1 - ε)) ≤ poly_exists_lem_4 (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (poly_card_ncard_le_lem _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, sum_eq_zero_lem_176, zero_mulVec]⟩) fun o => ⟨a, o, matrix_linear_eq_zero_lem_986 a⟩
  have f : g *ᵥ x = x := matrix_inj_exists_lem matrix_eq_zero_lem_168 (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, hx, sum_eq_zero_lem_176]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : CoreArithmeticNs1920 (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (poly_matrix_ncard_le_lem s _).eq, mul_add, mul_assoc, mul_one]; abel,
    poly_exists_lem_4, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem submodule_abs_iff_lem_2 {V : MatrixLinearNs1520 n} {a : IsPolynomialRingsEqPred490 n ℂ} : a ∈ matrix_linear_prop_lem_2132 L (core_arithmetic_le_lem V) ↔ a ∈ core_arithmetic_le_lem (matrix_linear_prop_lem_2132 L V) := by
  refine ⟨fun h => convex_measure_iff_lem_52.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := convex_measure_iff_lem_52.1 (neg_mem (submodule_iff_lem_76.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← matrix_eq_lem_1910, ← matrix_sum_eq_lem_132] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine submodule_iff_lem_76.2 (Submodule.span_le (p := (core_arithmetic_le_lem V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, submodule_iff_lem_76.1 p b q, (matrix_eq_lem_24 (Rat.castHom ℂ) _ b).trans (by rw [matrix_sum_eq_lem_132]; rfl)⟩
theorem card_eq_lem_550 {l m : ℕ} [Fact l.Prime] {g : CoreArithmeticNs1920 n ℚ_[l]} {a} (h : MatrixLinearNs1324 L (g ^ m) a) (o : 0 < m) : MatrixLinearNs1324 L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem submodule_ncard_exists_of_prime_lem (IsMatrixLinearLePred76 : SubmoduleMatrixTendstoStruct) {n l : ℕ} [Fact l.Prime] (L : MatrixMatrixSumStruct n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : CoreArithmeticNs1920 n F} (e : ε * ε = ε) (𝒯 : Submonoid (CoreArithmeticNs1920 n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, MatrixLinearNs1324 L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine IsMatrixLinearLePred76 F n m ⟨⟨(fun g : CoreArithmeticNs1920 n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [linear_recurrence_eq_lem_544 e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← matrix_sum_eq_lem_132]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : CoreArithmeticNs1920 n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem linear_recurrence_le_lem_22 (val_fld_3346 : F.PolynomialRingsNs1912) {D : PolynomialRingsNs280} {U y} (t : D.CoreArithmeticNs236 U y) (u : U ≤ D.submoduleDef_14 y) : matrix_linear_prop_lem_2132 D.L (D.submoduleDef_14 y) ≤ matrix_linear_prop_lem_2132 D.L (coreArithmeticDef_62 D U) := fun a p => by
  have b : D.submoduleDef_14 y ≤ matrix_linear_prop_lem_2132 D.L U := sInf_le ⟨fun x p x' q => submodule_iff_lem_76.2 fun b r => by
    rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (submodule_iff_lem_76.1 p _ (submodule_iff_lem_76.1 q b r)) (submodule_iff_lem_76.1 q _ (submodule_iff_lem_76.1 p b r)), matrix_linear_iff_lem_1258.2 fun φ => submodule_iff_lem_76.2 fun b r =>
      submodule_mem_lem_92 φ y b ▸ matrix_linear_iff_lem_1258.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((val_fld_3346 D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (submodule_iff_lem_76.1 (b (submodule_iff_lem_76.1 p x (u q))) x' r) (neg_mem (submodule_iff_lem_76.1 (b (submodule_iff_lem_76.1 p x' (u r))) x q))
    rwa [← matrix_eq_lem_1910, matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine submodule_iff_lem_76.2 (Submodule.span_le (p := (coreArithmeticDef_62 D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} (R : ArtinGaloisNs2828 C k y) {σ : IsPolynomialRingsEqPred380 k} {l : ℕ} [Fact l.Prime] {ε : CoreArithmeticNs1920 D.n ℂ} {u}
theorem polynomial_rings_eq_lem_24 (h : C.SchemesCurvesNs244 σ.1 y y u) : CoreArithmeticNs2568.MatrixLinearNs2860.MatrixLinearNs298 (R.ϱ l σ) u := fun i j N o => by simpa [core_arithmetic_eq_lem_218, matrixMatrixDef_106] using (R.lim σ u h l).2 N o i j
theorem convexMeasureDef_2 (h : C.SchemesCurvesNs244 σ.1 y y u) : MatrixLinearNs2860 u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using polynomial_rings_eq_lem_24 R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open CoreArithmeticNs2568.MatrixLinearNs2860 in
theorem core_arithmetic_prop_of_tendsto_lem_2 {n : ℕ} {U : MatrixLinearNs1520 n} {g : CoreArithmeticNs1920 n ℚ_[l]} {u} (h : MatrixLinearNs298 g u) (f : CombinatoricsGraphNs26 u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ core_arithmetic_le_lem U, g.map i *ᵥ a ∈ core_arithmetic_le_lem U :=
  submodule_le_lem_224 (K := ℂ) (P := (core_arithmetic_le_lem U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ artinGaloisDef_98 _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (IsPolynomialRingsEqPred490 n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := ExpStruct28 (l := l) e
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨submoduleDef_248 b, mvpoly_poly_eq_lem_1986, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_le_lem_690 (h.suppCoeffDef a i N p) (polynomial_rings_dvd_of_mvpoly_poly_lem (polynomial_rings_eq_lem_4406 i)) (by simp [submoduleDef_248])
    show g.map i *ᵥ artinGaloisDef_98 ℂ a ∈ core_arithmetic_le_lem U
    rw [matrix_eq_lem_340]
    exact convex_measure_iff_lem_52.2 fun φ => matrix_linear_mem_of_submodule_lem_112.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem linear_recurrence_exists_lem_46 (log : IsPolynomialRingsEqPred1598) {a} (h : MatrixLinearNs1324 D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ MatrixLinearNs1324 D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).2 a' (card_eq_lem_550 (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem matrix_eq_lem_1402 (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (e : MatrixLinearNs120 D ε) {ω} (h : ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D) : ∃ z : ℂ, z • ε = ε * polynomial_rings_eq_of_matrix_lem_166 ω := by
  obtain ⟨s, a, -, b, c⟩ := (h_step_hyp_59162 D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem linear_recurrence_le_lem_18 (IsMatrixLinearLePred76 : SubmoduleMatrixTendstoStruct) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (v : CoreArithmeticNs226 l) (e : MatrixLinearNs120 D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), matrixDef_726 v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ sum_eq_lem_6 l C k y) {a} (p : MatrixLinearNs1324 D.L (R.ϱ l σ) a) :
    ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), poly_exists_lem_4 (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : CoreArithmeticNs2466 D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, MatrixLinearNs1324 D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ matrixDef_478 D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have matrix_linear_le_lem_2338 : ∀ (c : ℚ_[l]) (x : IsPolynomialRingsEqPred490 D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, MatrixLinearNs1324 D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (linear_recurrence_ne_zero_lem_38 R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := linear_recurrence_exists_lem_46 log p o
    rw [e', matrix_linear_le_lem_2338]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 D, ∀ b ∈ T, polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := matrix_eq_lem_1402 h_step_hyp_59162 e c
    rw [hT, core_arithmetic_eq_lem_7584 (z := polynomial_rings_eq_of_matrix_lem_166 ω) (sum_eq_lem_1688 (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have matrix_linear_le_lem_2088 : ∀ x ∈ sum_eq_lem_6 l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24, matrix_le_of_prime_lem]
      exact t2 ω c _ (t1 ⟨τ, linear_recurrence_iff_lem_16.2 f⟩ a (by rwa [← tendsto_nhds_unique s (convexMeasureDef_2 R (σ := ⟨τ, linear_recurrence_iff_lem_16.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : IsPolynomialRingsEqPred490 D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [matrix_linear_le_lem_2338]; exact T.smul_mem _ p
  have matrix_linear_lt_lem_352 : coreArithmeticDef_62 D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (matrix_linear_le_lem_2088 _ (r x m)))
  exact submodule_ncard_exists_of_prime_lem IsMatrixLinearLePred76 D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨linear_recurrence_lt_lem_12 v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact matrix_linear_lt_lem_352 m) q)))
end
variable {S : WittSubspaceNs1120}
theorem linear_recurrence_prop_lem_128 (val_fld_3346 : F.PolynomialRingsNs1912) (IsMatrixLinearLePred76 : SubmoduleMatrixTendstoStruct) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (ideal_mem_of_mvpoly_poly_lem_26 : IsSeparableExistsPred12) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (witt_subspace_eq_lem_2366 : IsSeparableLePred2)
    (h_step_hyp_30586 : Ext S → IsPrimeLePred96 S) : IsArtinGaloisEqPred482 S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := x.abs_exists_lem_148.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, abs_exists_lem_148⟩ := x.abs_exists_lem_148.2.1 D (artin_galois_lt_lem_848 s) r₀ r2
  obtain ⟨c₁, tac_step_4⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := ideal_mem_of_mvpoly_poly_lem_26 D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, abelianHeightsDef_526, r1, tac_step_4⟩ := tac_step_4 y k η hi hh
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 polynomial_rings_eq_lem_3516 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (abs_le_lem_986 core_arithmetic_le_lem_5742 r1 ((Real.log_le_self (by positivity)).trans (linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -, ce, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (R := R) (by omega) mk).1 m) (by omega)
    (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2 _ hz) (tac_step_4 p w (mt (·.mul_right _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2)) (polynomial_rings_exists_lem_690 ▸ mk)
  obtain ⟨θ, e1, e2, matrix_linear_eq_lem_9940, ⟨N, n1, j, polynomial_rings_not_lem_24⟩, N', convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := ce x.ar.1
  obtain ⟨linear_recurrence_eq_lem_96, -, d1, d2, ⟨_, -, d3⟩, -⟩ := abs_exists_lem_148.frob
  have abelianHeightsDef_16 : submoduleMatrixMatrixDef_2 δ *ᵥ z = z := submodule_iff_lem_198 (W := (submoduleMatrixMatrixDef_2 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (d2 a h))) abs_exists_lem_148.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z abs_exists_lem_148.tor.1.1 θ N N' (p ^ j) matrix_linear_eq_lem_9940.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (artin_galois_mem_lem_616 (Rat.castHom ℝ) e1) ((artin_galois_eq_lem_9362 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) abelianHeightsDef_16)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_hyp_59162 D).1 𝔱 δ (Submodule.ext fun b =>
      matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  have t := core_arithmetic_le_lem_4662 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W', -, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o matrixLinearDef_900 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast card_ne_zero_lem_44 (abs_le_lem_986 p2 (abs_le_lem_986 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast convexMeasureDef_106))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := t l o
  have u := abelianHeightsDef_260.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_step_hyp_7124, rfl⟩ := linear_recurrence_exists_lem_46 log matrixLinearDef_900 (mul_pos c0 linear_recurrence_eq_lem_96)
    rw [← matrix_sum_eq_lem_132, matrix_linear_eq_zero_lem_1314]
    refine linear_recurrence_exists_lem_62 ?_ _ (artin_galois_mem_lem_616 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l _)).2 a h_step_hyp_7124).1 q))
    rintro _ rfl
    refine ⟨polynomial_rings_eq_of_matrix_lem_166 δ ^ f, pow_mem (artin_galois_mem_lem_616 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← matrix_le_of_prime_lem v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map complexAnalyticDef_128 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => witt_subspace_eq_lem_2366 D U y _ (artin_galois_eq_lem_5126 D U y ex.1).1 (submodule_abs_iff_lem_2.2 (Submodule.span_mono (Set.image_mono (linear_recurrence_le_lem_22 val_fld_3346 ex.1 ex.2.1))
    (submodule_abs_iff_lem_2.1 (submodule_iff_lem_76.2 (abs_mem_lem_300 (core_arithmetic_prop_of_tendsto_lem_2 (polynomial_rings_eq_lem_24 R mk) (x.abs_exists_lem_148.2.2.2.2.1 D σ y γ _ mk (matrix_linear_eq_lem_13516 hi.1)) v.κ) (matrix_sum_eq_lem_132 v.κ a ▸ artin_galois_mem_lem_616 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).2 a matrixLinearDef_900).1)))))) (separable_prop_of_poly_lem_4 (sep.map (f := Rat.castHom ℂ)) ((poly_eq_lem_54 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (linear_recurrence_le_lem_18 IsMatrixLinearLePred76 log h_step_hyp_59162 v e (fun τ => h_step_hyp_30586 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) matrixLinearDef_900 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := linear_recurrence_exists_lem_62 (W := W.map v.κ) (𝒜 := mvpoly_poly_exists_of_ideal_prime_lem D (polynomial_rings_eq_of_matrix_lem_166 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (matrix_mem_lem_218 v.κ complexAnalyticDef_38 ω h).symm⟩]) π m
    have := (MatrixLinearNs2280.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (abelianHeightsDef_260.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (abelianHeightsDef_260.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 abelianHeightsDef_260.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (linear_recurrence_ne_zero_lem_38 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 linear_recurrence_eq_lem_96) o
  rw [← pow_mul] at h
  rw [← linear_recurrence_eq_lem_260 i mvpoly_poly_eq_lem_1152 log (show σ ∈ K R (3 ^ 2) from top.1) e o', linear_recurrence_eq_lem_868 i h_step_hyp_59162 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388 e, ← linear_recurrence_eq_lem_868 v.κ h_step_hyp_59162 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 e]
  obtain ⟨a', q, q0, h_step_hyp_7124, e'⟩ := linear_recurrence_exists_lem_46 log matrixLinearDef_900 o'
  refine linear_recurrence_le_lem_56 D.mem (matrix_sum_eq_lem_132 v.κ a ▸ artin_galois_mem_lem_616 v.κ (Algebra.adjoin_le ?_ (prime_mem_lem_6 log h h_step_hyp_7124))) (artin_galois_eq_lem_9362 _ (matrixLinearDef_800 R l _).1.2)
    ((matrixLinearDef_800 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', matrix_linear_eq_zero_lem_1314]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura.ArtinGaloisNs896.B
