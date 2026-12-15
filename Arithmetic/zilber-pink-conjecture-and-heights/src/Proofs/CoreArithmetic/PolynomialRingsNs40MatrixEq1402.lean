import Proofs.CoreArithmetic.PolynomialRingsNs40NormZmodIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.PolynomialRingsNs40
open ArtinGaloisNs880 Finset PolynomialRingsNs856
variable {p n : ℕ} [Fact p.Prime] {u u' : CoreArithmeticNs3786 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem matrix_eq_lem_1402 (a : ArtinGaloisNs2220 u e O) : ∃ J : ℚ_[p] →+* ℂ, (∀ c : ℤ_[p], J c ∈ e.range) ∧ ∀ c, ∃ m : ℕ, (p : ℂ) ^ m * J c ∈ e.range := by
  let z : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict _ fun c => (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le c.2⟩
  have i : Function.Injective (e.comp (PowerSeries.C.comp z)) := fun _ _ y =>
    Subtype.ext (u.j.injective (congrArg Subtype.val (PowerSeries.C_injective (a.inj y))))
  have k : ∀ c : ℤ_[p], IsFractionRing.lift i (c : ℚ_[p]) ∈ e.range := fun c => ⟨_, (IsFractionRing.lift_algebraMap i c).symm⟩
  refine ⟨_, k, fun c => ?_⟩
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  exact ⟨m, by simpa using k ⟨p ^ m * c, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ ((norm_nonneg c).trans_lt l)]; exact l.le⟩⟩
def CoreArithmeticNs3798 (O : Subring ℂ) {N : ℕ → Subgroup (PolynomialRingsNs1066 u e t)} (h : Antitone N) : Subring ℂ := CoreArithmeticNs112 p O ⊓
  { carrier := {x | ∃ m, ∀ g ∈ N m, g.1 x = x}
    one_mem' := ⟨0, fun _ _ => map_one _⟩
    zero_mem' := ⟨0, fun _ _ => map_zero _⟩
    neg_mem' := fun ⟨m, a⟩ => ⟨m, fun g v => by rw [map_neg, a g v]⟩
    mul_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_mul, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩
    add_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_add, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩ }

theorem core_arithmetic_lt_lem_564 : IsMatrixLinearEqPred1524 := fun cp convexMeasureDef_662 fr combinatoricsGraphDef_88 norm_sum_eq_lem_28 mvpoly_poly_le_of_submodule_lem sp matrix_linear_eq_lem_2184 p _ u e t O h2 a h n ρ u' s r g1 g2 => by
  classical
  have witt_subspace_eq_lem_336 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have q0 := one_pos.trans witt_subspace_eq_lem_336
  obtain ⟨N, matrix_linear_eq_lem_6810, hN⟩ := prime_exists_lem (⟨⟨fun g => ρ g.1, r.1.1⟩, fun g g' => r.1.2.1 _ g.2.1 _ g'.2.1⟩ : PolynomialRingsNs1066 u e t →* _) (artinGaloisDef_132 u e t)
  have nz : ∀ (m : ℕ) (g : PolynomialRingsNs1066 u e t), ‖(artinGaloisDef_132 u e t g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ↔ g.1 (hasDerivDef_8 p m) = hasDerivDef_8 p m := fun m g => by
    rw [← norm_zmod_iff_lem, map_sub, map_one, sub_eq_zero]; exact zmod_iff_lem_92
  choose b mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun m : ℕ => @sum_exists_lem_196 p n _ u e t O matrix_linear_eq_lem_2184 h2 a h ρ r _ (zpow_pos q0 _) (N m) (hN m).1 (hN m).2.1
    fun g v => (((hN m).2.2 g).1 v).1
  obtain ⟨J, ConvexMeasureNs1344, CoreArithmeticNs820⟩ := matrix_eq_lem_1402 a
  have sumZmodDef_10 : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  have logSuppCoeffDef : ∀ (g : LinearRecurrenceNs94) (m : ℕ) x, g (p ^ m * x) = p ^ m * g x := fun g m x => by rw [map_mul, map_pow, map_natCast]
  have CoreArithmeticNs2978 : ∀ (g : PolynomialRingsNs1066 u e t) c, g.1 (J c) = J c := fun g c => let ⟨m, f, y⟩ := CoreArithmeticNs820 c
    mul_left_cancel₀ (pow_ne_zero m poly_coeff_mem_of_mvpoly_lem) (by rw [← logSuppCoeffDef, ← y, g.2.1])
  letI : Algebra ℚ_[p] (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810) := (J.codRestrict (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810) fun c =>
    (⟨(CoreArithmeticNs820 c).imp fun _ y => sumZmodDef_10 y, 0, fun g _ => CoreArithmeticNs2978 g c⟩ : J c ∈ CoreArithmeticNs3798 O matrix_linear_eq_lem_6810)).toAlgebra
  have st : ∀ g : PolynomialRingsNs1066 u e t, ∀ x ∈ CoreArithmeticNs3798 O matrix_linear_eq_lem_6810, (PolynomialRingsNs1066 u e t).subtype g x ∈ CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 := fun g x ⟨⟨m, v⟩, m', v'⟩ =>
    ⟨⟨m, (logSuppCoeffDef g.1 m x ▸ combinatorics_graph_mem_lem_144 a g.2.1 v :)⟩, m', fun g' w => (congrArg (·.1 x) (show g' * g = g * (g⁻¹ * g' * g) by group)).trans
      (congrArg g.1 (v' _ ((hN m').1.conj_mem' _ w _)))⟩
  let α : PolynomialRingsNs1066 u e t →* CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 ≃ₐ[ℚ_[p]] CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 := .mk' (fun g => .ofRingEquiv (f := tensor_liouville_le_lem_2 _ _ st g) fun c => Subtype.ext (CoreArithmeticNs2978 g c))
    fun _ _ => AlgEquiv.ext fun _ => rfl
  let ν : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 → ℝ := fun x => ⨆ g : PolynomialRingsNs1066 u e t, u'.v.ν (s (g.1 x))
  have le : ∀ (x : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810) (g : PolynomialRingsNs1066 u e t), u'.v.ν (s (g.1 x)) ≤ ν x := fun x => le_ciSup (x.2.1.elim fun m v =>
    ⟨p ^ m, Set.forall_mem_range.2 fun g => by
      have := polynomial_rings_le_lem_132 a g1 (combinatorics_graph_mem_lem_144 a g.2.1 v)
      rwa [logSuppCoeffDef, map_mul, map_mul, map_pow, map_pow, map_natCast, u'.v.hp.2, inv_pow, inv_mul_le_one₀ (pow_pos q0 m)] at this⟩)
  have nn := u'.v.ν.nonneg
  have sj := artin_galois_eq_lem_82 (u := u') (s.comp J) fun c => polynomial_rings_le_lem_132 a g1 (sumZmodDef_10 (ConvexMeasureNs1344 c))
  have hν : IsSumEqPred14 (p := p) ν := ⟨fun x => (nn _).trans (le x 1), by simp [ν], fun x y => ciSup_le fun g => by
      rw [Subring.coe_add, map_add, map_add]; exact (u'.v.sum_le_lem_288 _ _).trans (max_le_max (le x g) (le y g)), fun x y => ciSup_le fun g => by
      rw [Subring.coe_mul, map_mul, map_mul, map_mul]; exact mul_le_mul (le x g) (le y g) (nn _) ((nn _).trans (le x g)),
    fun c x => ciSup_le fun g => by
      rw [show (c • x).1 = J c * x from rfl, map_mul, CoreArithmeticNs2978, map_mul, map_mul, show s (J c) = _ from sj c, (u'.hj c).2]
      exact mul_le_mul_of_nonneg_left (le x g) (norm_nonneg _),
    fun x z => Subtype.ext ((map_eq_zero s).1 (u'.v.ν.eq_zero.1 (((le x 1).trans_eq z).antisymm (nn _))))⟩
  have n1 : ∀ x : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810, ν x ≤ 1 ↔ x.1 ∈ O := fun x => ⟨fun l => x.2.1.elim fun m v => norm_sum_eq_lem_28 p u e t O h2 a h u' s x m g1 g2 v
    fun σ w => (le x ⟨σ, w⟩).trans l, fun v => ciSup_le fun g => polynomial_rings_le_lem_132 a g1 (combinatorics_graph_mem_lem_144 a g.2.1 v)⟩
  have supp_coeff_eq_lem_16 := (matrix_linear_exists_lem_22 combinatoricsGraphDef_88 fr mvpoly_poly_le_of_submodule_lem h2 a h).2
  have ext : ∀ (s₀ : O →+* ℂ) (s' : CoreArithmeticNs112 p O →+* ℂ), (∀ (x : CoreArithmeticNs112 p O) (m : ℕ) h, (p : ℂ) ^ m * s' x = s₀ ⟨p ^ m * x, h⟩) → ∀ (τ : LinearRecurrenceNs94)
      (g : PolynomialRingsNs1066 u e t), (∀ x x' : O, g.1 x = x' → τ (s₀ x) = s₀ x') → ∀ x x' : CoreArithmeticNs112 p O, g.1 x = x' → τ (s' x) = s' x' :=
    fun s₀ s' k τ g w x x' y => x.2.elim fun m v => mul_left_cancel₀ (pow_ne_zero m poly_coeff_mem_of_mvpoly_lem) (by
      have y' : g.1 (p ^ m * x) = p ^ m * x' := by rw [logSuppCoeffDef, y]
      rw [← logSuppCoeffDef, k x m v, k x' m (y' ▸ combinatorics_graph_mem_lem_144 a g.2.1 v)]
      exact w _ _ y')
  have on : ∀ z, ∃ g : PolynomialRingsNs1066 u e t, z = artinGaloisDef_132 u e t g ∧ ∀ x ∈ CoreArithmeticNs112 p O, u'.v.ν (s (g.1 x)) = u'.v.ν (s x) := fun z => by
    obtain ⟨τ, m, c⟩ := (convexMeasureDef_662 p u').2.1 z
    obtain ⟨g, c1, c2⟩ := supp_coeff_eq_lem_16 u' (s.comp O.subtype) (fun x v => (u'.hW _).2 ⟨v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ ((u'.hW _).1 (g1 f).1).1 :))
      fun ⟨j, y⟩ => (congrArg s y ▸ g2 j :), polynomial_rings_le_lem_132 a g1 x.2⟩) τ m
    exact ⟨g, c1 z c, fun x v => (congrArg _ (ext _ (s.comp (CoreArithmeticNs112 p O).subtype) (fun x m _ => by simp) τ g c2 ⟨x, v⟩
      ⟨_, v.imp fun m v => (logSuppCoeffDef g.1 m x ▸ combinatorics_graph_mem_lem_144 a g.2.1 v :)⟩ rfl).symm).trans (m.1 _)⟩
  have coeff_exists_lem_24 : ∀ j, hasDerivDef_8 p j ∈ O := fun j => combinatorics_graph_le_lem_1748 a h j (artin_galois_eq_lem_6646 j).pow_eq_one (Subring.subset_closure (.inr (.inr rfl)))
  let ζ : ℕ → CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 := fun j => ⟨hasDerivDef_8 p j, core_arithmetic_exists_lem_768 (coeff_exists_lem_24 j), j, fun g v => (nz j g).1 (((hN j).2.2 g).1 v).2⟩
  have matrix_linear_le_lem_2338 : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (p : ℝ) ^ (-m : ℤ) ≤ ε := fun ε y => (PadicInt.exists_pow_neg_lt p y).imp fun _ => le_of_lt
  have T : (coreArithmeticDef_920 hν α (artinGaloisDef_132 u e t) (Set.range N)).IsMatrixLinearEqPred1230 ζ ⊤ := by
    refine ⟨h2, fun g x => (Equiv.mulRight (G := PolynomialRingsNs1066 u e t) g).surjective.iSup_comp fun g => u'.v.ν (s (g.1 x.1)), ?_, fun ε y =>
      (matrix_linear_le_lem_2338 ε y).elim fun m l => ⟨_, ⟨m, rfl⟩, fun g v => (((hN m).2.2 g).1 v).2.trans l⟩, ⟨dense_univ, fun y _ => ⟨fun _ => trivial,
        y.2.2.elim fun m v => ⟨_, ⟨m, rfl⟩, fun g w => Subtype.ext (v g w)⟩⟩⟩, ?_, ⟨Subtype.ext (show hasDerivDef_8 p 0 = 1 by simpa using (artin_galois_eq_lem_6646 (p := p) 0).pow_eq_one),
      Subtype.ext ((map_sum (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810).subtype _ _).trans ((by simpa using artin_galois_eq_lem_6646 (p := p) 1 : IsPrimitiveRoot (hasDerivDef_8 p 1) p).geom_sum_eq_zero
        (Fact.out : p.Prime).one_lt)), fun j => ⟨Subtype.ext (core_arithmetic_eq_lem_7898 j), (n1 _).2 (coeff_exists_lem_24 j), fun g => Subtype.ext
          (polynomial_rings_prop_of_mvpoly_poly_lem_412 g.1 j _ (artin_galois_eq_lem_6646 j).pow_eq_one)⟩⟩, fun x _ f l => ?_⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, i, -⟩ := hN m
      refine ⟨‹_›, i, Set.forall_mem_range.2 fun m' => ⟨_, ⟨max m m', rfl⟩, le_inf (matrix_linear_eq_lem_6810 le_sup_left) (matrix_linear_eq_lem_6810 le_sup_right)⟩,
        (InjMvpolyPolyStruct (p := p) i.index_ne_zero).imp fun ε y => ⟨y.1, fun w l => ?_⟩⟩
      obtain ⟨v, rfl⟩ := y.2 w l
      obtain ⟨g, rfl, -⟩ := on v
      exact ⟨_, (N m).pow_index_mem g, map_pow (artinGaloisDef_132 u e t) _ _⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, _, i⟩ := hN m
      obtain ⟨j, k, x, y, c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_eq_of_mvpoly_poly_lem combinatoricsGraphDef_88 fr sp h2 a h g1 g2 (N m) (b m) (mvpoly_poly_eq_lem_1986 m) (matrix_linear_eq_lem_4104 m) (polynomial_rings_eq_lem_4406 m) fun g v w =>
        polynomial_rings_eq_lem_3516 m g fun z => w ((i g).2 ⟨z, (nz m g).2 (ideal_matrix_det_iff_lem.1 v m)⟩)
      have c0 : ∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 := fun w v => ⟨(c1 w v).1, max j m, fun g z => artin_galois_eq_lem_8188
        ((nz j g).1 (((hN j).2.2 g).1 (matrix_linear_eq_lem_6810 le_sup_left z)).2) (polynomial_rings_eq_lem_4406 m g (matrix_linear_eq_lem_6810 le_sup_right z)) (c1 w v).2.1⟩
      have combinatoricsGraphDef_634 : ∀ w : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810, (∃ i, w.1 = x i ∨ w.1 = y i) → (∀ g ∈ N m ⊓ (artinGaloisDef_132 u e t).ker, α g w = w) ∧ ν w ≤ p := fun w v =>
        ⟨fun g z => Subtype.ext (artin_galois_eq_lem_8188 (ideal_matrix_det_iff_lem.1 z.2 j) (polynomial_rings_eq_lem_4406 m g z.1) (c1 w v).2.1), ciSup_le fun g => by
          obtain ⟨g', d1, d2⟩ := on (artinGaloisDef_132 u e t g)
          rw [← mul_inv_cancel_left g' g]
          exact (d2 _ (st (g'⁻¹ * g) _ w.2).1).trans_le ((c1 w v).2.2 (g'⁻¹ * g) (by
            rw [MonoidHom.mem_ker, map_mul, map_inv, d1, inv_mul_cancel]))⟩
      refine ⟨_, fun i => ⟨x i, c0 _ ⟨i, .inl rfl⟩⟩, fun i => ⟨y i, c0 _ ⟨i, .inr rfl⟩⟩, ⟨y 0, c0 _ ⟨0, .inr rfl⟩⟩, fun w v => ⟨trivial,
        combinatoricsGraphDef_634 w (v.elim (fun z => ⟨0, .inr (congrArg Subtype.val z)⟩) (Exists.imp fun _ => Or.imp (congrArg Subtype.val)
          (congrArg Subtype.val)))⟩, fun g v => Subtype.ext (((map_sum (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810).subtype _ _).trans (c2 g v)).trans
            (apply_ite Subtype.val _ _ _).symm), Subtype.ext (((CoreArithmeticNs3798 O matrix_linear_eq_lem_6810).subtype.toAddMonoidHom.map_finsum
              (Set.toFinite (α := (artinGaloisDef_132 u e t).ker ⧸ (N m).subgroupOf (artinGaloisDef_132 u e t).ker) _)).trans matrix_linear_eq_lem_12938)⟩
    · obtain ⟨j, v⟩ := (artin_galois_eventually_lem_80 a h ∅ (x := x.1) fun g w _ => congrArg Subtype.val (f g w)).exists
      obtain ⟨P, y⟩ : x.1 ∈ (Polynomial.eval₂RingHom (PolynomialRingsNs1604 e (t j) 1).subtype (hasDerivDef_8 p j)).range := Subring.closure_le.2 (by
        rintro z (w | rfl | rfl)
        exacts [⟨.C ⟨z, Subring.subset_closure (.inl w)⟩, Polynomial.eval₂_C _ _⟩, ⟨.C ⟨_, Subring.subset_closure (.inr (.inl rfl))⟩,
          Polynomial.eval₂_C _ _⟩, ⟨.X, Polynomial.eval₂_X _ _⟩])
        (mvpoly_poly_abs_eq_lem combinatoricsGraphDef_88 fr h2 a h j (artin_galois_eq_lem_6646 j).pow_eq_one ((n1 x).1 l) (by simpa only [coe_empty, Set.union_empty, Subfield.closure_eq] using v))
      have c0 : ∀ (c : PolynomialRingsNs1604 e (t j) 1) (g : PolynomialRingsNs1066 u e t), g.1 c = c := fun c g =>
        (Subring.closure_le (t := g.1.toRingHom.eqLocus (RingHom.id ℂ))).2 (by
          rintro _ (⟨f, rfl⟩ | rfl | rfl)
          exacts [g.2.1 f, g.2.2 j, map_one g.1]) c.2
      have c1 := fun c : PolynomialRingsNs1604 e (t j) 1 => combinatorics_graph_le_lem_1748 a h j (one_pow _) c.2
      rw [show x = ∑ i ∈ range (P.natDegree + 1), (⟨_, core_arithmetic_exists_lem_768 (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ * ζ j ^ i : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810) from
        Subtype.ext ((map_sum (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810).subtype _ _).trans ((Polynomial.eval₂_eq_sum_range _ _).symm.trans y)).symm]
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨(⟨_, core_arithmetic_exists_lem_768 (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810), trivial, j, i,
        fun g _ => Subtype.ext (c0 _ g), ((n1 _).2 (c1 _)).trans witt_subspace_eq_lem_336.le, rfl⟩
  obtain ⟨S, ι, κ, c1, T', c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := cp p _ _ T
  have mk : ∀ N' : Subgroup S.G, ∀ g, κ.symm g ∈ N' ↔ g ∈ N'.map κ.toMonoidHom := fun _ _ => Subgroup.mem_map_equiv.symm
  refine ⟨S, (PolynomialRingsNs1066 u e t).subtype.comp κ.toMonoidHom, ⟨_, _, T'⟩, c1, Set.ext fun σ => ⟨fun ⟨g, y⟩ => y ▸ (κ g).2, fun v =>
    ⟨κ.symm ⟨σ, v⟩, congrArg Subtype.val (κ.apply_symm_apply _)⟩⟩, fun ε y => (matrix_linear_le_lem_2338 ε y).elim fun m l => ⟨(N m).comap κ.toMonoidHom,
      (combinatoricsGraphDef_634 _).2 ⟨m, (Subgroup.map_comap_eq_self_of_surjective κ.surjective _).symm⟩, fun g v i j => by
        rw [← PureShimura.MatrixLinearNs1454.J.matrix_mem_lem_112]; exact ((((hN m).2.2 _).1 v).1 i j).trans l⟩, fun u₀ S₀ ι₀ k₀ s₀ M w => ?_⟩
  obtain ⟨s', k⟩ := core_arithmetic_eq_lem_2952 (p := p) s₀
  have linear_recurrence_eq_lem_476 : ∀ (x : CoreArithmeticNs112 p O) v, s' x = s₀ ⟨x, v⟩ := fun x v => by simpa using k x 0 (by simpa using v)
  have linear_recurrence_eq_lem_486 := core_arithmetic_le_lem_2186 a s₀ fun x v => w x (.inl v)
  let φ : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810 →+* ℂ := s'.comp (Subring.inclusion inf_le_left)
  have linear_recurrence_eq_lem_320 : ∀ x : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810, x.1 ∈ O → u₀.v.ν (φ x) ≤ 1 := fun x v => (congrArg _ (linear_recurrence_eq_lem_476 ⟨x, x.2.1⟩ v)).trans_le (linear_recurrence_eq_lem_486 _)
  have linear_recurrence_eq_lem_500 := artin_galois_eq_lem_82 (u := u₀) (φ.comp (algebraMap _ _)) fun c => linear_recurrence_eq_lem_320 _ (sumZmodDef_10 (ConvexMeasureNs1344 c))
  obtain ⟨f, f1, f2⟩ := combinatoricsGraphDef_290 S₀ ⟨ι₀.toRingHom.comp φ, fun c => (congrArg ι₀ (linear_recurrence_eq_lem_500 c)).trans (M.cp.2.2 c).symm⟩ M.cp.1 fun x =>
    (M.cp.2.1 _).trans_le (not_lt.1 fun l => by
      obtain ⟨d, i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := abelian_heights_eq_lem_3072 (p := p) (norm_nonneg _) l
      have := linear_recurrence_eq_lem_320 _ ((n1 _).1 (((norm_smul ((p : ℚ_[p]) ^ i) (x ^ d)).trans_le (by
        rw [Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos q0 _)]; exact (norm_pow_le x d).trans core_arithmetic_le_lem_4728))))
      change u₀.v.ν (φ (algebraMap ℚ_[p] (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810) _ * @id (CoreArithmeticNs3798 O matrix_linear_eq_lem_6810) x ^ d)) ≤ 1 at this
      rw [map_mul, map_mul, map_pow, map_pow, show φ _ = _ from linear_recurrence_eq_lem_500 _, (u₀.hj _).2, Padic.norm_p_zpow, zpow_neg,
        inv_mul_le_one₀ (zpow_pos q0 _)] at this
      exact core_arithmetic_le_lem_2850.not_ge this)
  replace f1 : ∀ x : CoreArithmeticNs3798 O matrix_linear_eq_lem_6810, f (ι x) = ι₀ (φ x) := fun x => DFunLike.congr_fun f1 x
  have convex_measure_eq_lem_6468 : ∀ g, k₀ g ∈ u₀.G ∅ := fun g => M.galois_mem_lem_4.2.1 ▸ ⟨g, rfl⟩
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => (one_mul ‖x‖).symm ▸ f2 x
  refine ⟨f, f2, fun N' v => ?_, fun y y' x z => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)⟩
  · obtain ⟨m, q⟩ := (combinatoricsGraphDef_634 _).1 v
    refine (M.val_lt_lem_294.2 (insert (hasDerivDef_8 p m) ((b m).attach.image fun x : b m => s₀ ⟨x.1, matrix_linear_eq_lem_4104 m _ x.2⟩)) ((forall_mem_insert _ _ _).2
      ⟨(IsIntegral.of_pow (pp (p := p) m) (by rw [(artin_galois_eq_lem_6646 m).pow_eq_one]; exact isIntegral_one)).isAlgebraic, forall_mem_image.2 fun x _ => ?_⟩)).imp
      fun N₀ v₀ => ⟨v₀.1, fun σ z => ?_⟩
    · letI := (Subring.inclusion sumZmodDef_10).toAlgebra
      exact (((isIntegral_algHom_iff (⟨O.subtype, fun _ => rfl⟩ : O →ₐ[e.range] ℂ) O.subtype_injective).1
        ((a.int _).1 (matrix_linear_eq_lem_4104 m _ x.2))).map_of_comp_eq ((s₀.comp (Subring.inclusion sumZmodDef_10)).codRestrict u₀.K fun y =>
          ((u₀.hW _).1 (w _ (.inl y.2))).1) s₀ rfl).isAlgebraic
    obtain ⟨g, d1, d2⟩ := supp_coeff_eq_lem_16 u₀ s₀ w _ (convex_measure_eq_lem_6468 σ)
    have d3 := (v₀.2 σ z).2.2
    have IsCoreArithmeticLePred110 : κ (κ.symm g) = g := κ.apply_symm_apply g
    refine ⟨κ.symm g, (mk _ _).2 (q ▸ ((hN m).2.2 g).2 ⟨by_contra fun y => ?_, by
      rw [← d1 _ (polynomial_rings_prop_of_mvpoly_poly_lem_412 _), ← norm_zmod_iff_lem, map_sub, map_one, sub_eq_zero]; exact zmod_iff_lem_92.2 (d3 _ (mem_insert_self _ _))⟩),
      (d1 _ (M.galois_mem_lem_4.2.2 σ).1).trans (((matrix_linear_eq_lem_12938 _).1.trans (congrArg _ IsCoreArithmeticLePred110)).symm), fun x x' y => d2 x x' ((congrArg (·.1 x.1) IsCoreArithmeticLePred110).symm.trans y), fun x => congrFun
        (DenseRange.equalizer (f := ι) T'.matrix_linear_le_lem_2338.1 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.comp (AddMonoidHomClass.isometry_of_norm _ (T'.iso _)).continuous)
          ((AddMonoidHomClass.isometry_of_norm (S₀.a σ) (ι₀.surjective.forall.2 fun x => by
            rw [(M.galois_mem_lem_4.2.2 σ).2, M.cp.2.1, M.cp.2.1, (convex_measure_eq_lem_6468 σ).1])).continuous.comp linear_recurrence_eq_zero_of_submodule_matrix_lem_4) (funext fun x => ?_)) x⟩
    · obtain ⟨l, d, x, x', v1, v2⟩ := polynomial_rings_eq_lem_3516 m g y
      have := congrArg s₀ (show ∑ i, (⟨_, matrix_linear_eq_lem_4104 m _ (v1 i).1⟩ : O) * (⟨_, combinatorics_graph_mem_lem_144 a g.2.1 (matrix_linear_eq_lem_4104 m _ (v1 i).2)⟩ - ⟨_, matrix_linear_eq_lem_4104 m _ (v1 i).2⟩) = p ^ l from
        Subtype.ext ((map_sum O.subtype _ _).trans (v2.trans (by simp))))
      rw [map_sum, map_pow, map_natCast] at this
      exact pow_ne_zero l poly_coeff_mem_of_mvpoly_lem (this.symm.trans (sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, ← d2 ⟨_, matrix_linear_eq_lem_4104 m _ (v1 i).2⟩ ⟨_, combinatorics_graph_mem_lem_144 a g.2.1 (matrix_linear_eq_lem_4104 m _ (v1 i).2)⟩ rfl,
          d3 _ (mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ ⟨_, (v1 i).2⟩))),
          sub_self, mul_zero]))
    · change f (S.a _ (ι x)) = S₀.a σ (f (ι x))
      erw [(matrix_linear_eq_lem_12938 _).2, IsCoreArithmeticLePred110, f1, f1, (M.galois_mem_lem_4.2.2 σ).2]
      exact congrArg ι₀ (ext s₀ s' k _ g d2 _ _ rfl).symm
  · subst y
    obtain ⟨_, ⟨y, rfl⟩, d⟩ := T'.matrix_linear_le_lem_2338.1.exists_dist_lt x ε0
    rw [dist_eq_norm] at d
    rw [zero_add, ← sub_add_cancel x (ι y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d.le ((c2 y).trans_le (ciSup_le fun g => ?_)))
    have := (f2 _).trans (((T'.iso (κ.symm g) _).trans_lt d).le)
    erw [map_sub, map_sub, z, zero_sub, norm_neg, (matrix_linear_eq_lem_12938 _).2, κ.apply_symm_apply, f1, M.cp.2.1] at this
    refine le_of_eq_of_le (congrArg _ ((α g y).2.1.elim fun m v => mul_left_cancel₀ (pow_ne_zero m (poly_coeff_mem_of_mvpoly_lem (p := p))) ?_)) this
    exact Eq.symm ((k _ m v).trans ((y' _).trans (by rw [map_mul, map_pow, map_natCast]; rfl)))

end PureShimura.MatrixLinearNs1454.PolynomialRingsNs40
