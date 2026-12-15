import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearNs1132
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing Polynomial
variable {Λ : ArtinGaloisFramesNs l} {p : ℕ}

theorem linear_recurrence_eq_of_matrix_lem_26 {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : CoreArithmeticNs3224 p σ) (f : K →+* F) (h : n + 1 < p)
    {M : CoreArithmeticNs1920 n K} {z : F} {v} (v0 : v ≠ 0) (core_arithmetic_eq_lem_15176 : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have tensorPower : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, core_arithmetic_eq_lem_15176, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace tensorPower := tensorPower (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at tensorPower e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.tensor_liouville_le_lem_2.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, tensorPower, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem linear_recurrence_exists_of_prime_lem {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (coreArithmeticDef_584 : (p : F) ∈ V.nonunits) {M : CoreArithmeticNs1920 n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (core_arithmetic_eq_lem_15176 : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : CoreArithmeticNs1920 n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have tensorPower : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, core_arithmetic_eq_lem_15176, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, tensorPower]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have matrix_linear_mem_lem_1776 : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, mvpoly_poly_eq_lem_1986, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 mvpoly_poly_eq_lem_1986)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 coreArithmeticDef_584), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [matrix_linear_mem_lem_1776] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k) (μ : MatrixLinearNs556 H k) {g g' t t' u : CoreArithmeticNs1920 n k}
include γ δ μ
theorem MatrixLinearNs2206.linear_recurrence_exists_lem_76 (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) (p : g' ∈ CoreArithmeticNs2718 H k Λ) (p' : g' ∈ CoreArithmeticNs2718 H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have matrixLinearDef_166 : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.core_arithmetic_eq_of_matrix_lem_476 δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((ArtinGaloisNs2080 H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (matrixLinearDef_166 r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => core_arithmetic_exists_lem_678 (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, core_arithmetic_le_lem_1694, -, y2⟩ := γ.matrix_linear_exists_lem_162 (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem core_arithmetic_le_lem_1694 (h (i + r + 1))
  rw [← (CoreArithmeticOneNs.matrix_linear_eq_of_mvpoly_poly_lem_8 δ (core_arithmetic_exists_lem_678 (s i).mon (s i).inv) (s i) (show CoreArithmeticOneNs H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.submodule_eq_lem_354.matrix_linear_eq_lem_13740 (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem MatrixLinearNs2206.linear_recurrence_exists_lem_96 (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ CoreArithmeticNs3786 H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, CombinatoricsGraphNs4 H w g := by
  have abs_ne_zero_lem_140 : ∀ {s s' a : CoreArithmeticNs1920 n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ CoreArithmeticNs2718 H k {0} := fun {s s' a} p q r e =>
    polynomial_rings_iff_lem_564.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 p
      obtain ⟨d, rfl⟩ := matrix_linear_exists_lem_568 q
      have := congrFun₂ e i j
      rw [MatrixLinearNs2.artin_galois_eq_lem_1714, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, MatrixLinearNs2.matrix_linear_eq_lem_5506, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.core_arithmetic_exists_lem_752 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) hg
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_1222 ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.combinatorics_graph_eq_lem_2150 a1
    obtain ⟨v', v2, v3, -⟩ := γ.combinatorics_graph_eq_lem_2150 v1
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_exists_lem_478 ht
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := MatrixLinearNs2.matrix_linear_exists_lem_1222 witt_subspace_eq_lem_336 v1
    obtain ⟨b, w, mvpoly_poly_eq_lem_1986, -⟩ := mul_mem (core_arithmetic_le_lem_6536 ht') s1
    obtain ⟨b', w', polynomial_rings_eq_lem_4406, -⟩ := mul_mem s1 (core_arithmetic_le_lem_6536 ht)
    have f := δ.statement_type_bridge (γ.matrix_linear_le_lem_1216 b).1 (by simpa only [map_zero] using mvpoly_poly_eq_lem_1986.matrix_linear_le_lem_378 0) b' polynomial_rings_eq_lem_4406 (mul_mem a2 core_arithmetic_le_lem_1694) (mul_mem matrix_linear_mem_lem_1776 v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← matrix_linear_ne_zero_lem_334, ← mul_assoc z, ← matrix_linear_ne_zero_lem_38]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, core_arithmetic_exists_lem_182, one_mul])
    obtain ⟨s2, w, witt_subspace_eq_lem_2272, -⟩ := s1
    obtain ⟨d, rfl⟩ := matrix_linear_exists_lem_568 ht
    obtain ⟨d', rfl⟩ := matrix_linear_exists_lem_568 ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.matrix_linear_exists_lem_162 s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (witt_subspace_eq_lem_2272 i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.matrixDef_8
  have q := (γ.matrix_linear_iff_lem_258.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.matrix_exists_lem_254 hu h0) fun f => by rw [abs_ne_zero_lem_140 ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.matrix_eq_lem_6 hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (ArtinGaloisNs2926 _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.matrix_linear_exists_lem_162 hg
  rw [mul_one] at e
  exact γ.prod_eq_lem_2 μ (γ.matrix_linear_le_lem_1216 hg).1 g1 (abs_ne_zero_lem_140 ht ht' r' e) (abs_ne_zero_lem_140 ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem mvpoly_poly_eq_lem_1152 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (reg : LinIndepAbsStruct) : CoreArithmeticNs1968.IsAbelianHeightsExistsPred2 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.suppCoeffSumDef_2
  obtain ⟨c', -, hr⟩ := core_arithmetic_exists_lem_1024 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, linear_recurrence_eq_lem_486, rfl⟩ ⟨t1, -, matrix_linear_le_lem_2088⟩ ⟨-, polynomial_rings_eq_lem_4406⟩ ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ prop_fld_68 prop_fld_1064 h_eq_hyp_8928
  have w := core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e
  obtain ⟨h_eq_hyp_1798, h_step_hyp_62630, -⟩ := hc e.W (w.tensor_liouville_prop_lem_2 (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨h_step_hyp_29182, r1, r2, matrix_linear_le_lem_238⟩ := γ.matrix_linear_exists_lem_162 t1
  obtain rfl := inv_eq_right_inv r2
  have val_lt_lem_128 : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_mem_hyp_3184 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← val_lt_lem_128]; exact mul_mem (mul_mem t1 (matrix_linear_ne_zero_lem_222 core_arithmetic_eq_lem_9840)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.matrixDetDef_36 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', ConvexMeasureNs1344, CoreArithmeticNs820, CoreArithmeticNs2978⟩ := γ.matrix_linear_exists_lem_162 (pow_mem h_mem_hyp_3184 m)
  have p1 : J' ∈ CoreArithmeticNs2718 e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_eq_hyp_8928 _ (by
    rw [mulVec_mulVec, CoreArithmeticNs820, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ CoreArithmeticNs2718 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.matrix_linear_prop_lem_1686 ConvexMeasureNs1344).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, CoreArithmeticNs820, one_mulVec]
  obtain ⟨r, abelianHeightsDef_526, hG⟩ := γ.linear_recurrence_exists_lem_76 δ μ (γ.matrix_linear_le_lem_1216 (pow_mem h_mem_hyp_3184 m)).1 CoreArithmeticNs820 p1 (γ.core_arithmetic_eq_of_tendsto_lem (γ.matrix_linear_le_lem_1216 ConvexMeasureNs1344).1 CoreArithmeticNs2978 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_step_hyp_56626, h_step_hyp_20276, polynomial_rings_eq_lem_3886⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : CoreArithmeticNs1920 _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ mvpolyPolyDef_950 a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_step_hyp_56626.core_arithmetic_exists_lem_154 h_step_hyp_20276 (polynomial_rings_eq_lem_3886 Λ) (CoreArithmeticNs1874.sum_eq_zero_lem_152 ⟨h_step_hyp_56626, h_step_hyp_20276⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', core_arithmetic_eq_lem_23628, h7, -⟩ := h_step_hyp_56626.matrix_linear_exists_lem_162 h1
  have a1 := matrix_surj_le_lem (algebraMap Ω ℂ) h_step_hyp_56626.two h1
  have a2 := matrix_surj_le_lem (algebraMap Ω ℂ) h_step_hyp_56626.two core_arithmetic_eq_lem_23628
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have polynomial_rings_le_lem_1128 : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (matrix_linear_le_lem_906 le_top a1) t1
  obtain ⟨ω, core_arithmetic_le_lem_5742⟩ := γ.linear_recurrence_exists_lem_96 δ μ (pow_mem core_arithmetic_eq_lem_9840 (m * r)) (fun i hi z => prop_fld_68 i hi (by
      obtain ⟨d, hd⟩ := matrix_linear_exists_lem_568 core_arithmetic_eq_lem_9840
      obtain ⟨a, ha⟩ := MatrixLinearNs2.matrix_exists_lem_158 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have core_arithmetic_eq_lem_15176 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← MatrixLinearNs2.matrix_linear_eq_lem_9580, mulVec_mulVec, ← hd, val_lt_lem_128]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := linear_recurrence_exists_of_prime_lem e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (prop_fld_1064 a b)) v0 core_arithmetic_eq_lem_15176 (Nat.mul_pos m0 abelianHeightsDef_526).ne' z
      rw [hd, diagonal_apply_eq, linear_recurrence_eq_of_matrix_lem_26 w e.K.subtype (by omega) v0 core_arithmetic_eq_lem_15176 q hq])) (matrix_mem_lem_146 (algebraMap Ω ℂ) h2) (MatrixLinearNs2.matrix_linear_prop_lem_938 (P := (· ∈ CoreArithmeticNs3786 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => MatrixLinearNs2.matrix_linear_mem_lem_2126 trivial a.2 trivial)
      (fun _ _ => mul_mem) (matrix_le_lem_206 (algebraMap Ω ℂ) h_step_hyp_56626.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (val_lt_lem_128 _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 polynomial_rings_le_lem_1128 x1 core_arithmetic_le_lem_5742
  have core_arithmetic_le_lem_5916 := MatrixLinearNs2.matrix_linear_exists_lem_1462 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := matrix_linear_mem_lem_2414 (Λ := ⊥) (Λ' := ⊥) δ (γ.matrix_linear_le_lem_1216 x1).1 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_5742 (core_arithmetic_exists_lem_678 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916) (by simp) (matrix_linear_ne_zero_lem_222 a)
    rw [mul_assoc h, val_lt_lem_128, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (core_arithmetic_le_lem_1444 fun i p q => (p q).elim) this
  refine ⟨⟨k, MatrixLinearNs2.CoreArithmeticNs654.int (O := e.W) h_step_hyp_62630 ?_ (matrix_linear_mem_lem_2114 (A := e.W.toSubring) h_step_hyp_62630.two linear_recurrence_eq_lem_486), rfl⟩, h', ⟨a2, polynomial_rings_le_lem_1128, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← MatrixLinearNs2.combinatorics_graph_eq_lem_540 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (CoreArithmeticNs1874.sum_eq_zero_lem_152 ⟨h_eq_hyp_1798.map e.W.subtype, h_step_hyp_62630.map e.W.subtype⟩ e.K.subtype ?_) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _))
    have := mul_mem (mul_mem a2 (matrix_linear_ne_zero_lem_222 (it _ polynomial_rings_eq_lem_4406))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.combinatorics_graph_mem_lem_20 (matrix_linear_le_lem_2088 τ o)
  have core_arithmetic_le_lem_1694 := mul_mem a1 (matrix_surj_le_lem τ.toRingHom γ.two a2)
  have y2 := (core_arithmetic_le_lem_5742.mul v1).mul (matrix_eq_lem_162 τ.toRingHom (core_arithmetic_le_lem_5742.core_arithmetic_eq_lem_90 core_arithmetic_le_lem_5916))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨core_arithmetic_le_lem_1694, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toArtinGaloisNs636 core_arithmetic_le_lem_1694 a; ⟨i, y2.suppSumDef b q⟩⟩

end PureShimura.MatrixLinearNs1452
