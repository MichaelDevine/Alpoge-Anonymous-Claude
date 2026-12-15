import Proofs.CoreArithmetic.ConstantZeroInjEq352

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.ArtinGaloisNs1350.constantZero
open Set Function PureShimura.PolynomialRingsNs2190 MvPolynomial CombinatoricsGraphNs618 Matrix
open Filter hiding map map_map map_id map_injective
open Algebra (adjoin subset_adjoin adjoin_le)
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}

scoped instance : IsAlgClosed AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
def CoreArithmeticNs2670 (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring AlgebraicNumbers :=
  (V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap AlgebraicNumbers ℂ)
theorem tac_step_34 (s : Set T.R) (f : T.R) : f ∈ Subring.closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ s) ↔ f ∈ adjoin (CoreArithmeticNs2670 V K) s := by
  rw [Algebra.mem_adjoin_iff, show (T.IsAbelianHeightsLePred24 V K : Set T.R) = range (algebraMap (CoreArithmeticNs2670 V K) T.R) from
    Set.ext fun _ => ⟨fun ⟨a, u, e⟩ => ⟨⟨a, u⟩, e⟩, fun ⟨a, e⟩ => ⟨a.1, a.2, e⟩⟩]
theorem artin_galois_le_lem_2912 {P : Subring AlgebraicNumbers → Prop} (h : ∀ᶠ O in mvpolyPolyDef_48 AlgebraicNumbers, P O) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧
    (∀ K, K₀ ≤ K → P (CoreArithmeticNs2670 ⊤ K)) ∧ IsPrimeValExistsPred4 fun _ V => ∀ K, K₀ ≤ K → P (CoreArithmeticNs2670 V K) := by
  obtain ⟨E, u⟩ := polynomial_rings_mem_lem_134 h
  have := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicNumbers)).2 inferInstance
  obtain ⟨N, n0, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ E
  have k := fun a (v : a ∈ E) => IntermediateField.subset_adjoin ℚ (Subtype.val '' (E : Set AlgebraicNumbers)) ⟨a, v, rfl⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin (forall_mem_image.2 fun a _ => a.2),
    fun K l => u _ fun a v => ⟨trivial, l (k a v)⟩, N.natAbs, Int.natAbs_pos.2 n0, fun p hp n V w K l => u _ fun a v =>
      ⟨(V.valuation_le_one_iff _).1 ?_, l (k a v)⟩⟩
  obtain ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).1 ((hN a v).algebraMap (B := ℂ)).tower_top
  obtain ⟨x, y, c⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d => n (Int.natCast_dvd.1 d)
  have : V.valuation (1 - x * p) = 1 := V.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (intCast_mem V x)) zero_le w)
  rw [← one_mul (V.valuation _), ← this, ← map_mul, this, show (1 - x * p : ℂ) = y * N by
    exact_mod_cast sub_eq_of_eq_add' c.symm, mul_assoc, ← zsmul_eq_mul _ N, ← map_zsmul, ← e]
  exact V.valuation_le_one ((y : V) * b)
def IsMatrixLinearLePred76 (V : ValuationSubring ℂ) : Ideal (CoreArithmeticNs2670 V ⊤) := (IsLocalRing.maximalIdeal V).comap
  (((algebraMap AlgebraicNumbers ℂ).comp (CoreArithmeticNs2670 V ⊤).subtype).codRestrict V fun a => a.2.1)
theorem val_iff_lem_384 {a : CoreArithmeticNs2670 V ⊤} : a ∈ IsMatrixLinearLePred76 V ↔ V.valuation (a.1 : ℂ) < 1 := V.valuation_lt_one_iff _
theorem ideal_val_eq_lem : (IsMatrixLinearLePred76 V).IsMaximal := Ideal.isMaximal_iff.2 ⟨by simp [val_iff_lem_384], fun J a _ n u => by
  have v : V.valuation (a.1 : ℂ) = 1 := ((V.valuation_le_one_iff _).2 a.2.1).antisymm (not_lt.1 (mt val_iff_lem_384.2 n))
  convert J.mul_mem_left ⟨a.1⁻¹, (V.valuation_le_one_iff _).1 (by simp [v]), trivial⟩ u
  exact Subtype.ext (inv_mul_cancel₀ (show a.1 ≠ 0 from fun z => by simp [z] at v)).symm⟩
theorem supp_iff_lem_4 {a : m.A V ⊤} : a ∈ m.coreArithmeticDef_62 V ⊤ ↔ a.1 ∈ IsMatrixLinearLePred76 V • (adjoin (CoreArithmeticNs2670 V ⊤) (range m.z)).toSubmodule := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨b, u, e⟩ := u
      rw [e, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul (r := ⟨b, (V.valuation_le_one_iff _).1 u.le, trivial⟩) (n := (1 : T.R)) (val_iff_lem_384.2 u)
        ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
    | smul a _ _ u => exact submodule_mem_of_ideal_lem_20 ((tac_step_34 _ _).1 a.2) u
  obtain ⟨b, u, e⟩ := Submodule.smul_induction_on (p := fun f => ∃ b ∈ m.coreArithmeticDef_62 V ⊤, b.1 = f) h (fun r u n v =>
    ⟨_, Ideal.mul_mem_right ⟨n, (tac_step_34 _ _).2 v⟩ _ (Ideal.subset_span (a := ⟨_, (tac_step_34 _ _).2 (Subalgebra.algebraMap_mem _ r)⟩)
      ⟨r.1, val_iff_lem_384.1 u, rfl⟩), (Algebra.smul_def r n).symm⟩) fun _ _ ⟨b, u, e⟩ ⟨c, v, f⟩ => ⟨_, add_mem u v, congrArg₂ _ e f⟩
  exact Subtype.ext e ▸ u
theorem mvpoly_poly_eq_lem_74 (c : m.κ →₀ ℕ) : aeval m.z (monomial c (1 : AlgebraicNumbers)) = m.prod_eq_lem_2 c := by simp [aeval_monomial, MatrixLinearNs1644.prod_eq_lem_2]
theorem mvpoly_poly_mem_lem_158 (I) : m.z (I 0) * m.J I ∈ adjoin AlgebraicNumbers (range m.z) := mul_mem (subset_adjoin ⟨_, rfl⟩) ((m.full _).1 (m.matrixLinearDef_602 I))
theorem sum_exists_of_mvpoly_poly_lem_4 (x : T.X) (P : MvPolynomial m.κ AlgebraicNumbers) : aeval (fun i => T.ev x (m.z i)) P = T.ev x (aeval m.z P) :=
  (comp_aeval_apply _ _ P).symm
theorem ideal_exists_of_mvpoly_poly_lem_12 {ι : Type} [Fintype ι] {f : ι → T.R} (h : ∀ i, f i ∈ adjoin AlgebraicNumbers (range m.z)) {g : T.R}
    (hg : g ∈ adjoin AlgebraicNumbers (range m.z)) (z : ∀ x, (∀ i, T.ev x (f i) = 0) → T.ev x g = 0) {c} (u : c ∈ m.χ) :
    ∃ (N : ℕ) (a : ι → T.R), (∀ i, a i ∈ adjoin AlgebraicNumbers (range m.z)) ∧ (m.prod_eq_lem_2 c * g) ^ N = ∑ i, a i * f i := by
  choose P p using fun i => artin_galois_le_lem_1782.1 (h i)
  obtain ⟨G, rfl⟩ := artin_galois_le_lem_1782.1 hg
  obtain ⟨N, e⟩ : monomial c 1 * G ∈ (Ideal.span (range P) ⊔ RingHom.ker (aeval (R := AlgebraicNumbers) m.z)).radical :=
    (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le fun w v => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      intro n
      obtain ⟨x, rfl⟩ := (m.matrix_linear_nonempty_lem_12 w).2 ⟨⟨c, u, fun i a e => n (by
        rw [aeval_monomial]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by simp [e, Finsupp.mem_support_iff.1 a])))⟩,
        fun Q q => v Q (Ideal.mem_sup_right q)⟩
      exact (sum_exists_of_mvpoly_poly_lem_4 m x G).trans (z x fun i => by
        rw [← p, ← sum_exists_of_mvpoly_poly_lem_4]; exact v _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨_, t, b, v, e⟩ := Submodule.mem_sup.1 e
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 t
  refine ⟨N, fun i => aeval m.z (a i), fun i => artin_galois_le_lem_1782.2 ⟨_, rfl⟩, ?_⟩
  simpa [p, mvpoly_poly_eq_lem_74, RingHom.mem_ker.1 v] using congrArg (aeval m.z) e.symm
theorem polynomial_rings_eq_lem_3212 : ∃ x, (∀ i, T.ev x (m.z i) ∈ AlgebraicNumbers) := by
  obtain ⟨x⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (polynomial_rings_iff_lem_318 (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, u, v⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := IsConvexMeasureExistsPred2 m.z (P := monomial c (1 : AlgebraicNumbers)) fun e => Finset.prod_ne_zero_iff.2 (fun i a => pow_ne_zero (c i) (v i a))
    (by simpa [aeval_monomial, Finsupp.prod, -Finset.prod_eq_zero_iff] using congrArg (T.ev x) e)
  obtain ⟨y, e⟩ := (m.matrix_linear_nonempty_lem_12 fun i => w i).2 ⟨⟨c, u, fun i a e => abelianHeightsDef_260 (by
    rw [eval_monomial]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by
      simp [show w i = 0 from Subtype.ext e, Finsupp.mem_support_iff.1 a])))⟩,
    fun Q q => (aeval_algebraMap_apply ℂ w Q).trans (by rw [show aeval w Q = 0 from complexAnalyticDef_38 Q q, map_zero])⟩
  exact ⟨y, fun i => congrFun e i ▸ (w i).2⟩
theorem matrix_linear_eq_lem_11338 {x : T.X} (h : m.WittSubspaceNs42 AlgebraicNumbers x) : ∀ᶠ O in mvpolyPolyDef_48 AlgebraicNumbers, ∀ V K, O = CoreArithmeticNs2670 V K → m.ArtinGaloisNs1088 V x ∧ m.WittSubspaceNs42 K x := by
  obtain ⟨c, u, v⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  refine (eventually_all.2 fun i => (matrix_linear_mem_of_coeff_lem (⟨_, h i⟩ : AlgebraicNumbers)).and (matrix_linear_mem_of_coeff_lem (⟨_, h i⟩ : AlgebraicNumbers)⁻¹)).mono ?_
  rintro _ a V K rfl
  refine ⟨⟨fun i => (a i).1.1, c, u, ?_⟩, fun i => (a i).1.2⟩
  simp only [MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i w => by
    rw [((V.valuation_le_one_iff (T.ev x (m.z i))).2 (a i).1.1).antisymm ((inv_le_one₀ (V.valuation.pos_iff.2 (v i w))).1
      ((map_inv₀ _ _).ge.trans ((V.valuation_le_one_iff (T.ev x (m.z i))⁻¹).2 (a i).2.1))), one_pow]
theorem artin_galois_eventually_lem_46 (I) {g : T.R} (hg : g ∈ adjoin AlgebraicNumbers (range m.z)) : ∀ᶠ O in mvpolyPolyDef_48 AlgebraicNumbers, ∀ V K, O = CoreArithmeticNs2670 V K → ∀ (a : m.A V K)
    (l : T.IsAbelianHeightsLePred24 V K ≤ m.A V K) (y : Fin (T.n + 1) → m.A V K), a.1 = g * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : g * (m.z (I 0) * m.J I) = 0
  · refine .of_forall fun _ V K _ a l y e _ L _ _ _ => ?_
    have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans (Subtype.ext (e.trans h))⟩
    exact triv _
  obtain ⟨D, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := artin_galois_eq_lem_7100 m I (right_ne_zero_of_mul h)
  have n := (map_ne_zero_iff _ inj_eq_lem_352).2 h
  let w := fun o : Option m.κ => o.elim (T.ι (g * (m.z (I 0) * m.J I)))⁻¹ fun i => T.ι (m.z i)
  have s := fun o => subset_adjoin (R := AlgebraicNumbers) (mem_range_self (f := w) o)
  have s1 : ∀ f ∈ adjoin AlgebraicNumbers (range m.z), T.ι f ∈ adjoin AlgebraicNumbers (range w) := fun f u => (Subalgebra.mem_comap _
    (IsScalarTower.toAlgHom AlgebraicNumbers T.R T.Ω) f).1 (adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap ..).2 (s (some i))) u)
  have all : ∀ (D) (S : Submodule (adjoin AlgebraicNumbers (range w)) T.Ω), PolynomialRingsNs448 (RingHom.id _) D → (∀ j, D (T.ι (m.z j)) ∈ S) →
      ∀ o, D (w o) ∈ S := fun D S d z => by
    have q : ∀ f ∈ adjoin AlgebraicNumbers (range m.z), D (T.ι f) ∈ S := fun f u => by
      induction u using Algebra.adjoin_induction with
      | mem _ u => exact u.elim fun i e => e ▸ z i
      | algebraMap c => exact (core_arithmetic_eq_zero_lem_764 d c).symm ▸ zero_mem S
      | add _ _ _ _ u v => rw [map_add, d.1]; exact add_mem u v
      | mul _ _ a b u v =>
        rw [map_mul, d.2, mul_comm (D _)]
        exact add_mem (S.smul_mem ⟨_, s1 _ a⟩ v) (S.smul_mem ⟨_, s1 _ b⟩ u)
    rintro (_ | j)
    · have := d.2 _ _ ▸ (congrArg D (mul_inv_cancel₀ n)).trans d.mvpoly_poly_eq_lem
      convert S.smul_mem ⟨_, neg_mem (mul_mem (s none) (s none))⟩ (q _ (mul_mem hg (mvpoly_poly_mem_lem_158 m I)))
      refine mul_left_cancel₀ n ((eq_neg_of_add_eq_zero_left this).trans ?_)
      show -(_ * (T.ι _)⁻¹) = _ * (-((T.ι _)⁻¹ * (T.ι _)⁻¹) * _)
      field_simp
    · exact z j
  refine (mvpoly_poly_prop_lem_326 (fun b => T.ι (m.z (I b))) w (fun b => s (some _)) D d1 (fun b => core_arithmetic_eq_zero_lem_764 (d1 b)) d2 (fun b o =>
    (Submodule.mem_one.1 (all _ 1 (d1 b) (fun j => (d3 b j).elim fun r u => Submodule.mem_one.2
      ⟨⟨_, mul_mem (s none) (s1 _ (mul_mem hg u.1))⟩, ?_⟩) o)).elim fun a e => e ▸ a.2)
    fun D' d z => all D' ⊥ d (core_arithmetic_le_lem_3474 D' d z)).mono ?_
  · show (T.ι _)⁻¹ * _ = _
    rw [inv_mul_eq_iff_eq_mul₀ n, map_mul, ← u.2, map_mul _ g, mul_assoc]
  rintro _ u V K rfl a l y e e' L _ _ _
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_eq_lem_236 (IsScalarTower.toAlgHom AlgebraicNumbers T.R T.Ω) inj_eq_lem_352 m.z (A := m.A V K) (tac_step_34 _) a (e.trans_ne h) L
  obtain ⟨α, hα⟩ := computable_abs_exists_lem (algebraMap AlgebraicNumbers T.R).injective (T.IsAbelianHeightsLePred24 V K).subtype fun c => c.2.imp fun _ v => v.2
  rw [e] at polynomial_rings_eq_lem_3516
  exact u _ L _ α β (fun c d v => Subtype.ext ((hα c).symm.trans ((congrArg _ v).trans (hα d)))) mvpoly_poly_eq_lem_1986 (fun c =>
    ⟨fun ⟨d, v⟩ => d.2.elim fun c' t => (algebraMap AlgebraicNumbers T.R).injective (t.2.trans ((hα d).symm.trans (congrArg _ v))) ▸ t.1,
      fun v => ⟨⟨_, c, v, rfl⟩, (algebraMap AlgebraicNumbers T.R).injective (hα _)⟩⟩) polynomial_rings_eq_lem_3516
    (fun c => (polynomial_rings_eq_lem_4406 _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_C _ _ c)).trans (hα c).symm)))
    fun b => (polynomial_rings_eq_lem_4406 _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_X' _ _ b)).trans (e' b)))
theorem mvpoly_poly_exists_lem_94 : ∃ π : Matrix (Fin (T.n + 1)) m.κ ℤ, ∀ x, x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z →
    (∀ i, x i ∈ adjoin AlgebraicNumbers (range m.z)) ∧ AlgebraicIndependent AlgebraicNumbers x ∧ ∀ i, IsIntegral (adjoin AlgebraicNumbers (range x)) (m.z i) := by
  obtain ⟨r, x, a, b, c⟩ := card_abs_exists_of_mvpoly_poly_lem_2 (k := AlgebraicNumbers) m.z
  obtain ⟨y, -⟩ := polynomial_rings_eq_lem_3212 m
  obtain ⟨I, h, -⟩ := m.core_arithmetic_eq_lem_19028 y
  obtain ⟨D, d1, d2, -, core_arithmetic_le_lem_3474⟩ := artin_galois_eq_lem_7100 m I fun e => h (by rw [e, map_zero])
  have i : AlgebraicIndependent AlgebraicNumbers fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom AlgebraicNumbers T.R T.Ω)
    (polynomial_rings_eq_of_mvpoly_poly_lem_692 D (fun b => (d1 b).mvpoly_poly_eq_lem_20) fun b => (d1 b).matrix_linear_eq_lem_120 (core_arithmetic_eq_zero_lem_764 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have s : ∀ (S : Subalgebra AlgebraicNumbers T.R), (∀ j, m.z j ∈ S) → ∀ i, x i ∈ S := fun S u i =>
    (Submodule.span_le (p := S.toSubring.toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 u) (a i)
  obtain rfl : r = T.n + 1 := le_antisymm (card_le_of_matrix_lem_2 b (s ((Subalgebra.algebraicClosure _ T.R).restrictScalars AlgebraicNumbers) fun j =>
    artin_galois_mem_lem_454 T.ι inj_eq_lem_352 i fun D' d z => core_arithmetic_le_lem_3474 D' d z j)) (card_le_of_matrix_lem_2 i fun j => (c _).isAlgebraic)
  choose π e using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (a i)
  refine ⟨of π, fun x' e' => ?_⟩
  obtain rfl : x' = x := e'.trans (funext fun i => (Finset.sum_congr rfl fun j _ => (zsmul_eq_mul _ _).symm).trans (e i))
  exact ⟨s _ fun j => subset_adjoin ⟨j, rfl⟩, b, c⟩
theorem matrix_linear_prop_lem_10 {c} (h1 : ∀ I, m.z (I 0) * m.J I ∈ m.A V K) (h2 : ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.prod_eq_lem_2 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) (h3 : ∀ I (a : m.A V K) (l : T.IsAbelianHeightsLePred24 V K ≤ m.A V K)
      (y : Fin (T.n + 1) → m.A V K), a.1 = m.prod_eq_lem_2 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale)
    (a : m.A V K) (l : T.IsAbelianHeightsLePred24 V K ≤ m.A V K) (e : a.1 = m.prod_eq_lem_2 c) :
    ((algebraMap (m.A V K) (Localization.Away a)).comp (Subring.inclusion l)).Smooth := by
  obtain ⟨N, b, hb⟩ := h2
  refine RingHom.Smooth.ofLocalizationSpanTarget _ (range fun I => algebraMap (m.A V K) _ ⟨_, h1 I⟩)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun I => algebraMap _ _ (b I), ?_⟩)
      ((IsLocalization.Away.algebraMap_isUnit a).pow N)) ?_
  · rw [← map_pow, show a ^ N = ∑ I, b I * ⟨_, h1 I⟩ from Subtype.ext (by simpa [e] using hb), map_sum]
    simp only [map_mul]
  rintro ⟨_, I, rfl⟩
  have := IsLocalization.Away.mul' (Localization.Away a) 
    (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)) a ⟨_, h1 I⟩
  have := RingHom.Smooth.comp (f := C) (RingHom.smooth_algebraMap.2 inferInstance) ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (h3 I (a * ⟨_, h1 I⟩) l (fun b => ⟨_, Subring.subset_closure (.inr ⟨I b, rfl⟩)⟩) (congrArg (· * _) e) (fun _ => rfl)
      (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)))).2
  rwa [RingHom.comp_assoc, eval₂Hom_comp_C] at this

theorem MatrixLinearNs2798 : IsArtinGaloisExistsPred296 := fun T m => by
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers T.R).injective
  obtain ⟨π, hπ⟩ := mvpoly_poly_exists_lem_94 m
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := hπ _ rfl
  generalize hx : π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
  have := IsIntegrallyClosed.of_equiv core_arithmetic_le_lem_5742.aevalEquiv.toRingEquiv
  obtain ⟨s, hs⟩ := deriv_val_exists_of_mvpoly_poly_lem m.z core_arithmetic_le_lem_5916
  have s1 : IsIntegral (adjoin AlgebraicNumbers (range x)) (∑ i, s i • m.z i) := IsIntegral.sum _ fun i _ => (core_arithmetic_le_lem_5916 i).zsmul _
  have s2 : ∑ i, s i • m.z i ∈ adjoin AlgebraicNumbers (range m.z) := sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  generalize hy : ∑ i, s i • m.z i = y at hs s1 s2
  let e := core_arithmetic_le_lem_5742.mvPolynomialOptionEquivPolynomialAdjoin
  have e1 : ∀ f, Polynomial.aeval y (e f) = aeval (fun o : Option _ => o.elim y x) f :=
    DFunLike.congr_fun (core_arithmetic_le_lem_5742.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin y)
  have e2 : ∀ f ∈ adjoin (adjoin AlgebraicNumbers (range x)) {y}, f ∈ adjoin AlgebraicNumbers (range fun o : Option _ => o.elim y x) := fun f u =>
    ((Algebra.adjoin_singleton_eq_range_aeval _ y).le u).elim fun Q v => artin_galois_le_lem_1782.2 ⟨e.symm Q, by
      rw [← e1, e.apply_symm_apply]; exact v⟩
  have lo : ∀ q : Polynomial (adjoin AlgebraicNumbers (range x)), q.degree < (minpoly (adjoin AlgebraicNumbers (range x)) y).degree →
      Polynomial.aeval y q = 0 → q = 0 := fun q l z =>
    Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd s1 z) l
  have CoreArithmeticNs646 := fun z => Polynomial.derivative_ne_zero.2 (minpoly.natDegree_pos s1).ne'
    (lo _ (Polynomial.degree_derivative_lt (minpoly.ne_zero s1)) z)
  have D1 := e2 _ (Polynomial.aeval_mem_adjoin_singleton _ y (p := (minpoly (adjoin AlgebraicNumbers (range x)) y).derivative))
  have le : ∀ o : Option _, o.elim y x ∈ adjoin AlgebraicNumbers (range m.z) := Option.rec s2 x1
  obtain ⟨S, S1, -, CoreArithmeticNs2740⟩ := matrix_linear_exists_lem_22 m.z (zero_mem (adjoin AlgebraicNumbers _))
  obtain ⟨x₀, r₀⟩ := polynomial_rings_eq_lem_3212 m
  choose! N a a1 a2 using fun c (u : c ∈ m.χ) => ideal_exists_of_mvpoly_poly_lem_12 m (mvpoly_poly_mem_lem_158 m) (one_mem _)
    (fun x z => (m.core_arithmetic_eq_lem_19028 x).elim fun I v => (v.1 (z I)).elim) u
  obtain ⟨K₀, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, N₀, n0, linear_recurrence_eq_lem_500⟩ := artin_galois_le_lem_2912 ((((mvpoly_poly_ideal_eq_zero_lem_18 _ m.z ((MulEquiv.irreducible_iff e.symm).2 (minpoly.irreducible s1))
    (fun f => by rw [← e1, minpoly.isIntegrallyClosed_dvd_iff s1, ← map_dvd_iff e, e.apply_symm_apply]) le D1 CoreArithmeticNs646
    fun i => e2 _ (hs i)).and ((val_iff_lem_8 m.z (adjoin_le (range_subset_iff.2 le) D1) CoreArithmeticNs646).and
      (val_iff_lem_8 m.z (one_mem _) one_ne_zero))).and (CoreArithmeticNs2740.and (matrix_linear_eq_lem_11338 m r₀))).and
    ((((eventually_all_finset m.χ).2 fun c u => eventually_all.2 fun I => (artin_galois_eventually_lem_46 m I (artin_galois_le_lem_1782.2 ⟨_, mvpoly_poly_eq_lem_74 m c⟩)).and
      (abs_mem_lem_256 (a1 c u I))).and (eventually_all.2 fun I => abs_mem_lem_256 ((m.full _).1 (m.matrixLinearDef_602 I)))).and
      ((witt_subspace_eq_lem_148 _ (minpoly.monic s1)).and (eventually_all.2 fun i => (sum_prod_le_of_norm_lem (core_arithmetic_le_lem_5916 i)).and (abs_mem_lem_256 (e2 _ (hs i)))))))
  have fr : ∀ {V K}, (S ⊆ adjoin (CoreArithmeticNs2670 V K) (range m.z) ∧ ∀ a ∈ adjoin (CoreArithmeticNs2670 V K) (range m.z), ∃ c ∈ adjoin (CoreArithmeticNs2670 V K) (range m.z),
      a - 0 * c ∈ Submodule.span (CoreArithmeticNs2670 V K) S) → ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (CoreArithmeticNs2670 V K) S := fun h f =>
    (tac_step_34 _ f).trans ⟨fun u => (h.2 f u).elim fun _ v => by simpa using v.2,
      fun u => (Subalgebra.mem_toSubmodule _).1 ((Submodule.span_le (p := Subalgebra.toSubmodule _)).2 h.1 u)⟩
  have polynomial_rings_prop_lem_664 : ∀ K, K₀ ≤ K → FiniteDimensional ℚ K → m.PolynomialRingsNs30 K := fun K l f => ⟨f, fun t u => matrix_linear_prop_of_mvpoly_poly_lem_16 (O := CoreArithmeticNs2670 ⊤ K)
    ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
      Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩ S1 fun f v => (fr (linear_recurrence_eq_lem_486 K l).1.2.1 f).1 (u v)⟩
  refine ⟨K₀, π, s, polynomial_rings_prop_lem_664 _ le_rfl linear_recurrence_eq_lem_476, fun K l f => ⟨polynomial_rings_prop_lem_664 K l f, ?_⟩⟩
  obtain ⟨N₁, n1, galois_mem_lem⟩ := polynomial_rings_eq_zero_of_inj_lem_4 K
  refine ⟨N₀ * N₁, mul_pos n0 n1, fun p hp n V v => ?_⟩
  replace linear_recurrence_eq_lem_500 := fun K' (l' : K ≤ K') => linear_recurrence_eq_lem_500 p hp (fun d => n (d.mul_right _)) V v K' (l.trans l')
  clear linear_recurrence_eq_lem_486 polynomial_rings_prop_lem_664 CoreArithmeticNs2740
  have g1 : ∀ K', K ≤ K' → ∀ I, m.J I ∈ m.A V K' := fun K' l' I => (tac_step_34 _ _).2 ((linear_recurrence_eq_lem_500 K' l').2.1.2 I)
  have g2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K'),
      m.prod_eq_lem_2 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K' l' c u =>
    ⟨N c, fun I => ⟨_, (tac_step_34 _ _).2 ((linear_recurrence_eq_lem_500 K' l').2.1.1 c u I).2⟩, by simpa using a2 c u⟩
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (linear_recurrence_eq_lem_500 ⊤ le_top).1.1
  replace p2 := p2 _ ideal_val_eq_lem.ne_top
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (linear_recurrence_eq_lem_500 K le_rfl).2.2
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred⟩ := witt_subspace_eq_lem_336 _ fun f => (tac_step_34 (V := V) (K := K) _ f).2
  refine ⟨⟨v, galois_mem_lem p hp (fun d => n (d.mul_left _)) V v⟩, ⟨fun t => core_arithmetic_ne_zero_lem_70 _ ideal_val_eq_lem.ne_top ((supp_iff_lem_4 m (a := 1)).1 (t.ge trivial)),
    fun {a b} u => (p1 _ ideal_val_eq_lem _ ((tac_step_34 _ _).1 a.2) _
    ((tac_step_34 _ _).1 b.2) ((supp_iff_lem_4 m).1 u)).imp (supp_iff_lem_4 m).2 (supp_iff_lem_4 m).2⟩, fun K' l' c u => matrix_linear_prop_lem_10 m
      (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' l' I)) (g2 K' l' c u)
      fun I => ((linear_recurrence_eq_lem_500 K' l').2.1.1 c u I).1 V K' rfl, ⟨g1 K le_rfl, g2 K le_rfl⟩, ⟨x₀, ((linear_recurrence_eq_lem_500 K le_rfl).1.2.2 V K rfl).1⟩,
    fun K' l' c u I a l y e e' => ((linear_recurrence_eq_lem_500 K' l').2.1.1 c u I).1 V K' rfl a l y e e' _,
    ⟨S, S1, fun K' l' f => (fr (linear_recurrence_eq_lem_500 K' l').1.2.1 f).trans (artin_galois_le_of_submodule_sum_lem _ S f).symm⟩, ?_⟩
  rw [hx, hy]
  refine ⟨core_arithmetic_le_lem_5742, fun i => (core_arithmetic_exists_lem_182 i).1 _ fun f => (tac_step_34 _ f).2, fun D d => ?_⟩
  obtain ⟨j, hj⟩ := computable_abs_exists_lem (α := algebraMap (adjoin AlgebraicNumbers (range x)) T.R) Subtype.val_injective
    (algebraMap (Subring.closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ range x)) T.R) fun f => ⟨⟨_, val_le_lem_234 ((tac_step_34 _ _).1 f.2)⟩, rfl⟩
  have mvpolyPolyDef_950 : ∀ q, Polynomial.aeval y (Polynomial.map j q) = Polynomial.aeval y q := fun q => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show RingHom.comp _ j = _ from RingHom.ext hj, Polynomial.aeval_def]
  have core_arithmetic_eq_lem_9840 : Injective j := fun f g w => Subtype.ext ((hj f).symm.trans ((congrArg _ w).trans (hj g)))
  have prop_fld_68 : Q.map j = minpoly (adjoin AlgebraicNumbers (range x)) y := Polynomial.map_injective _ Subtype.val_injective (by
    rw [← CoreArithmeticNs1878, Polynomial.map_map, show RingHom.comp _ j = _ from RingHom.ext hj])
  rw [← minpoly.unique' _ y IsValProdExistsPred (by rw [← mvpolyPolyDef_950, prop_fld_68, minpoly.aeval]) fun q w => or_iff_not_imp_left.2 fun z t => z
    ((Polynomial.map_eq_zero_iff core_arithmetic_eq_lem_9840).1 (lo _ (by
      rwa [← prop_fld_68, Polynomial.degree_map_eq_of_injective core_arithmetic_eq_lem_9840, Polynomial.degree_map_eq_of_injective core_arithmetic_eq_lem_9840]) ((mvpolyPolyDef_950 q).trans t))),
    ← mvpolyPolyDef_950, ← Polynomial.derivative_map, prop_fld_68] at d
  refine ⟨fun t => p2 (d ▸ (supp_iff_lem_4 m).1 t), fun i => ?_⟩
  rw [d]
  have u := (core_arithmetic_exists_lem_182 i).2
  have matrix_linear_eq_lem_4104 := fun f (t : f ∈ (T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ range x) => (adjoin (Subring.closure _) {y}).algebraMap_mem
    ⟨f, Subring.subset_closure t⟩
  generalize _ * m.z i = f at u ⊢
  induction u using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨_ | b, rfl⟩ := u
    exacts [subset_adjoin rfl, matrix_linear_eq_lem_4104 _ (.inr ⟨b, rfl⟩)]
  | algebraMap c => exact matrix_linear_eq_lem_4104 _ (.inl ⟨c.1, c.2, rfl⟩)
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v

end PureShimura.ArtinGaloisNs1350.constantZero
