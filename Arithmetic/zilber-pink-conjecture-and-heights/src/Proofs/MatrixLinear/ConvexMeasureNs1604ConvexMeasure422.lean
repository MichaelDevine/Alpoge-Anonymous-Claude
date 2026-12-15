import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2132
import Proofs.PolynomialRings.ConvexMeasureNs1604MvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.TensorLiouvilleNs16.T PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs MvPolynomial

theorem convexMeasureDef_422 : IsFinrankEqPred26 := fun T => ⟨fun _ => finrank_inj_card_eq_lem, artin_galois_exists_lem_210 T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ AlgebraicNumbers → ∃ Φ : T.R →ₐ[AlgebraicNumbers] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap AlgebraicNumbers T.R ⟨s, h⟩)).restrictScalars AlgebraicNumbers).comp T.artinGaloisDef_1432, fun x f => by
      simpa [artin_galois_eq_lem_920] using (Polynomial.eval₂_at_apply (p := T.artinGaloisDef_1432 f) (T.ev x : T.R →+* ℂ) (algebraMap AlgebraicNumbers T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by simp [a, b]) (AlgHom.ext fun f => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (artin_galois_eq_lem_146 _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem matrixDef_726 : cardSumZmodDef := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.matrix_linear_dvd_of_ideal_prime_lem, fun f => ⟨h.den hp f, h.matrixDef_726, fun i => by
  classical
  by_cases linear_recurrence_eq_lem_96 : f = 0
  · exact ⟨1, fun w _ _ => by simp [linear_recurrence_eq_lem_96]⟩
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  have coreArithmeticDef_2748 := fun n => h.core_arithmetic_eq_lem_90 (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.coeff_mem_lem_184 r i)
  have top : (⟨_, coreArithmeticDef_2748 P.natDegree⟩ : m.A V ⊤) ∉ m.coreArithmeticDef_62 V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.mvpoly_poly_ideal_eq_zero_lem_18.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, coreArithmeticDef_2748 P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, coreArithmeticDef_2748 n⟩ : m.A V ⊤) ∉ m.coreArithmeticDef_62 V ⊤ := ⟨_, top⟩
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ : ∃ j, (⟨_, coreArithmeticDef_2748 j⟩ : m.A V ⊤) ∉ m.coreArithmeticDef_62 V ⊤ ∧ ∀ n < j, (⟨_, coreArithmeticDef_2748 n⟩ : m.A V ⊤) ∈ m.coreArithmeticDef_62 V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (core_arithmetic_eq_lem_9840 _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, coreArithmeticDef_2748 n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.matrix_linear_le_of_card_lem_2 hp q (l (Ideal.subset_span rfl)) (core_arithmetic_eq_lem_9840 n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using linear_recurrence_eq_lem_96
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.tensor_liouville_prop_lem_2 mvpolyPolyDef_950, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, coreArithmeticDef_2748 _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, coreArithmeticDef_2748 n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem ncard_supp_eq_zero_of_lin_indep_lem : ConvexMeasureStruct12 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.ncard_supp_eq_zero_of_lin_indep_lem hp o l e a, fun l _ _ => h.artin_galois_exists_lem_712 l⟩
theorem core_arithmetic_prop_of_prime_lem_8 : IsIdealExistsPred12 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.core_arithmetic_prop_of_prime_lem_8 hp
theorem star : PolynomialRingsStruct424 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem matrix_linear_eq_lem_686 : IsSuppValExistsPred := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => supp_val_iff_lem_4.2 (by
    simpa only [RingHom.coe_coe, artin_galois_eq_lem_146, inv_inv] using h.cen hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.cen hp k T.ι w u.IsAbelianHeightsLePred24 (fun i => (u ⟨_, m.core_arithmetic_mem_lem_880 V i⟩).1) (h.val_exists_lem_72 u)⟩
theorem core_arithmetic_eq_lem_1694 : IsPolynomialRingsIffPred40 := fun T m m' V p g A A' can d d' le le' measurableDef_2 et' c c' k => by
  have linear_recurrence_eq_lem_486 : ∀ x, m.ArtinGaloisNs1088 V x → ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have linear_recurrence_eq_lem_500 : ∀ x, m'.ArtinGaloisNs1088 V x → ∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have mvpoly_poly_eq_lem_1986 := (matrix_linear_eq_lem_686 T m m' V p g d fun x _ => linear_recurrence_eq_lem_486 x).2
  have polynomial_rings_eq_lem_4406 := (matrix_linear_eq_lem_686 T m' m V p g⁻¹ d' fun x _ => linear_recurrence_eq_lem_500 x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.schemes_curves_mem_lem_272 can h' le measurableDef_2 c mvpoly_poly_eq_lem_1986
  have b := h'.schemes_curves_mem_lem_272 can h le' et' (by simpa using c') polynomial_rings_eq_lem_4406
  exact det_card_eq_lem_12 a (by simpa using b) (fun x t => artin_galois_prop_lem_1180 a (by simpa using b) t (linear_recurrence_eq_lem_486 x t).choose_spec)
    fun x t => artin_galois_prop_lem_1180 b a t (linear_recurrence_eq_lem_500 x t).choose_spec
theorem matrix_linear_exists_of_coprime_lem_4 : IsPrimeIffPred := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' measurableDef_2 et' =>
  core_arithmetic_eq_lem_1694 T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' measurableDef_2 et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem matrix_linear_eq_of_prime_val_lem_2 (h : IsPrimeValExistsPred4 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : IsPrimeValExistsPred4 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem matrix_linear_eq_lem_8618 (k : ∀ p V, P p V) : IsPrimeValExistsPred4 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem matrix_linear_eq_lem_4194 (h : IsPrimeValExistsPred4 P) (k : IsPrimeValExistsPred4 Q) : IsPrimeValExistsPred4 fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem matrix_linear_eq_lem_12162 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, IsPrimeValExistsPred4 (P i)) : IsPrimeValExistsPred4 fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem matrix_linear_mem_lem_436 {c : ℂ} (h : IsAlgebraic ℚ c) : IsPrimeValExistsPred4 fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_mem_lem_808 V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, combinatorics_graph_eq_lem_1820 V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644)
theorem matrix_linear_mem_lem_318 {f : T.R} (h : f ∈ T.polynomial_rings_exists_lem m.Γ) : IsPrimeValExistsPred4 fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact matrix_linear_eq_lem_8618 fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_mem_lem_436 (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.matrix_linear_mem_lem_932
  | add a b _ _ i j => exact matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem matrix_linear_eq_lem_386 (f : T.R) : IsPrimeValExistsPred4 fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_12162 fun n : P.support => matrix_linear_mem_lem_318 m (c n).1) fun _ _ _ _ k => schemes_curves_prop_of_poly_coeff_lem _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem matrix_linear_eq_lem_10270 (m' : T.MatrixLinearNs1644) (g : T.G) : IsPrimeValExistsPred4 fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.ArtinGaloisNs1088 V x → m'.ArtinGaloisNs1088 V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.polynomial_rings_lt_lem_186 fun c : m'.χ => T.ρ g⁻¹ (m'.prod_eq_lem_2 c)
  choose N hN using fun c : m.χ => m.sum_mem_of_ideal_lem_10 l.op _ (Set.range_subset_iff.2 fx) (SchemesCurvesNs450 A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.matrix_linear_nonempty_lem_12 _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, artin_galois_eq_lem_146, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.core_arithmetic_ne_zero_lem_158 (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_12162 fun j => matrix_linear_eq_lem_386 m _) (matrix_linear_eq_lem_12162 fun c => matrix_linear_eq_lem_12162 fun c' => matrix_linear_eq_lem_386 m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.matrix_linear_mem_lem_264 (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, artin_galois_eq_lem_146, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), artin_galois_eq_lem_146, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.artin_galois_mem_lem_456 (K := ⊤) z' _ (m'.matrix_linear_mem_lem_1684 V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem submodule_mem_lem_54 {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span AlgebraicNumbers S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent AlgebraicNumbers S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars AlgebraicNumbers).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem mvpoly_poly_ideal_mem_lem_2 : IsMatrixLinearEventuallyPred32 := fun T m m' => ⟨fun g => matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_10270 m m' g) (matrix_linear_eq_lem_10270 m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  det_card_eq_lem_12 a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  exact matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_12162 fun i => matrix_linear_eq_lem_4194 (matrix_linear_mem_lem_436 (artin_galois_eq_lem_9266 r (m.z i))) (matrix_linear_mem_lem_436 (artin_galois_eq_lem_9266 r (m.z i)).inv)) fun _ V _ _ h =>
    supp_val_iff_lem.2 ⟨fun i => (h i).1, c, k, fun i q => (mvpoly_poly_tot_deg_iff_lem_10 V (h i).1).2 fun z => ((combinatorics_graph_iff_lem_6 V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem core_arithmetic_lt_lem_330 (p1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (matrixLinearDef_936 : MatrixLinearNs2372.F.MvpolyPolyIdealStruct104) (ib : MvpolyPolyIdealStruct8) : MvpolyPolyTotDegStruct32 := by
  intro T m ι _ _ j f u C ideal_zmod_eventually_lem f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.polynomial_rings_lt_lem_186 r
  have matrix_linear_eq_lem_13958 : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap AlgebraicNumbers ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := AlgebraicNumbers) r)
  obtain ⟨P₀, a0, matrix_linear_eq_lem_4104⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap AlgebraicNumbers ℂ)) (RingHom.ker (aeval (R := AlgebraicNumbers) r))).1
    (le_antisymm (fun Q q => finrank_inj_card_eq_lem fun x => (matrix_linear_eq_lem_13958 x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (matrix_linear_eq_lem_13958 x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, h_norm_le_hyp_56, h_norm_le_hyp_86⟩ := matrixLinearDef_936 _ P₀ MatrixLinearNs2372.F.AlgebraicNumbers a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (MatrixLinearNs2372.F.IsMvpolyPolyIdealEqZeroPred2 MatrixLinearNs2372.F.AlgebraicNumbers η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (matrix_linear_eq_lem_13958 x R).trans (by rw [show aeval r R = 0 from matrix_linear_eq_lem_4104.le (h_norm_le_hyp_86 _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (finrank_inj_card_eq_lem (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x₀, rfl⟩).1
  replace n := (m.core_arithmetic_ne_zero_lem_158 (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have artin_galois_le_lem_2990 : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.prod_eq_lem_2 c) := fun x => by simp [b, r, MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod]
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ib _ (MatrixLinearNs2372.F.IsMvpolyPolyIdealEqZeroPred2 MatrixLinearNs2372.F.AlgebraicNumbers η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed AlgebraicNumbers))) (fun z => n ((artin_galois_le_lem_2990 x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 => by
      obtain ⟨x, e⟩ := m.artin_galois_eq_of_prime_lem_122 (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := SchemesCurvesNs450 A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (core_arithmetic_le_lem_1694 _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, h_norm_le_hyp_56 _ (matrix_linear_eq_lem_4104.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (h_val_hyp_172 _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.prod_eq_lem_2 c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.prod_eq_lem_2 c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.prod_eq_lem_2 c * f ^ Q.natDegree ∈ Submodule.span AlgebraicNumbers S := submodule_mem_lem_54 (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.prod_eq_lem_2 c) = 0
    · simp [z]
    have := core_arithmetic_exists_lem_182 _ (pt x) (artin_galois_le_lem_2990 x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (artin_galois_le_lem_2990 x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, witt_subspace_eq_lem_336.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have witt_subspace_eq_lem_2272 : ∀ y ∈ Submodule.span AlgebraicNumbers S, ∃ y', y = m.prod_eq_lem_2 c * y' ∧ IsPrimeValExistsPred4 fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, matrix_linear_eq_lem_8618 fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, matrix_linear_eq_lem_8618 fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 v (matrix_linear_mem_lem_436 (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_2272 _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine matrix_linear_eq_of_prime_val_lem_2 witt_subspace_eq_lem_3180 fun _ V _ _ h x => ?_
  obtain ⟨i, -, IsMatrixLinearLePred76⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using IsMatrixLinearLePred76 a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ ideal_zmod_eventually_lem
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow ideal_zmod_eventually_lem.ne'])
  have sc : ∀ a, T.PolynomialRingsNs64 j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (IsMatrixLinearLePred76 a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end PureShimura.ConvexMeasureNs1604
