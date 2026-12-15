import Proofs.CoreArithmetic.MatrixLinearNs2616SumExistsCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open MvPowerSeries IsLocalRing PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : LinearRecurrenceNs94 T} {x y : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem core_arithmetic_prop_of_val_lem {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : PolynomialRingsNs1006 V E) (u : V.valuation (constantCoeff E) = 1) (k : PolynomialRingsNs1006 V (E * F)) :
    PolynomialRingsNs1006 V F := abs_exists_lem_488 (val_sum_ne_zero_lem u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact polynomial_rings_mem_lem_66 (polynomial_rings_eq_lem_476 a h) k, u⟩
theorem core_arithmetic_mem_lem_346 {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ IsMvpolyPolyExistsPred176 V σ') {F : MvPowerSeries σ ℂ}
    (k : PolynomialRingsNs1006 V F) : subst a F ∈ IsMvpolyPolyExistsPred176 V σ' := ⟨(polynomial_rings_prop_lem_1916 s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact artin_galois_le_of_matrix_prime_lem (k n) ((prod_mem (S := IsMvpolyPolyExistsPred176 V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem InjValStruct2 {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => mvpoly_poly_val_iff_lem_6 _⟩
theorem CoreArithmeticStruct46 {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem core_arithmetic_mem_lem_582 (G : ArtinGaloisNs636 m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.polynomial_rings_exists_lem m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.core_arithmetic_eq_lem_90 a (matrix_linear_iff_lem_1272.1 h)
theorem core_arithmetic_eq_lem_8728 (G : ArtinGaloisNs636 m V p) (u : m.PolynomialRingsNs106 V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  exact TensorLiouvilleNs16.T.schemes_curves_prop_of_poly_coeff_lem _ a (fun n => G.convex_measure_mem_lem_12 u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem core_arithmetic_eq_lem_14208 {q : CoreArithmeticNs816 m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure CoreArithmeticNs82 : Prop where
  subsetLogPrice : m.PolynomialRingsNs106 V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.PolynomialRingsNs64 k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem CoreArithmeticNs518.sum_exists_lem_6 (d : CoreArithmeticNs518 m V w A) (u : m.PolynomialRingsNs106 V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, CoreArithmeticNs82 m V e w A := by
  classical
  have := matrix_linear_eq_lem_9368 (m := m) le_rfl o
  have := Fintype.ofFinite (CoreArithmeticNs816 m.Γ A)
  choose k θ a b c l using fun q : CoreArithmeticNs816 m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.PolynomialRingsNs64 k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using matrix_linear_mem_lem_526 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => mvpoly_poly_val_lt_lem_4 (val_lt_lem_206 u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, sum_prod_mem_lem_208 _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : CoreArithmeticNs816 m.Γ A)), map_mul, map_mul]
  refine small (matrix_linear_eq_lem_9332 (m.val_exists_lem_148.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (val_lt_lem_206 u (IsAbsLtPred30 r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace CoreArithmeticNs82
variable (S : CoreArithmeticNs82 m V e w A) (G : ArtinGaloisNs636 m V p)
include S G
theorem tensorPower (matrixDef_726 : cardSumZmodDef) (a : f ∈ T.polynomial_rings_exists_lem A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((matrixDef_726 T m V p G).2.1 e).2.2 (m.val_exists_lem_148.1 S.mem).2
  obtain ⟨n, r⟩ := ((matrixDef_726 T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.polynomial_rings_exists_lem A := (SchemesCurvesNs450 A).mul_mem ((SchemesCurvesNs450 A).pow_mem (m.val_exists_lem_148.1 S.mem).1 _) a
  refine ⟨N * n, m.val_exists_lem_148.2 ⟨b, core_arithmetic_eq_lem_8728 G S.subsetLogPrice fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (val_mem_lem_6 S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine val_iff_lem_326.1 ?_
  convert mul_mem (pow_mem (val_iff_lem_160 ((map_pow (matrixLinearDef_962 (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (polynomial_rings_mem_lem_330 S.subsetLogPrice l) (val_iff_lem_276.2 (S.off γ l c))))) n) ((polynomial_rings_mem_lem_330 S.subsetLogPrice l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem IsConvexMeasureExistsPred2 (k : m.ArtinGaloisNs1088 V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← val_mem_lem_64 u, ← map_mul]
  refine witt_subspace_exists_lem_2 G S.subsetLogPrice (mul_mem (constantZero S.mem) (IsAbsLtPred30 l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← artin_galois_exists_lem_764]
  by_cases c : a ∈ A
  exacts [artin_galois_le_of_matrix_prime_lem (val_lt_lem_206 S.subsetLogPrice (IsAbsLtPred30 b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (val_lt_lem_206 S.subsetLogPrice (IsAbsLtPred30 (mul_mem b l) S.mem))]
theorem polynomial_rings_eq_lem_4404 (matrixDef_726 : cardSumZmodDef) (mvpolyPolyAbsDef_78 : AbsStruct34) (c : IsMvpolyPolyPropPred34 m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.polynomial_rings_exists_lem A) (h : T.ι f ∈ w) :
    PolynomialRingsNs1006 V (τ f) ∧ (w.valuation (T.ι f) < 1 → CoreArithmeticNs3798 V (τ f)) := by
  classical
  have := matrix_linear_eq_lem_9368 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (CoreArithmeticNs816 m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → PolynomialRingsNs1006 V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine abs_exists_lem_488 (t _ ▸ val_mem_lem_6 v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : CoreArithmeticNs816 m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← matrix_linear_mem_lem_1998 (H := m.Γ) (m.val_exists_lem_148.1 b).1, matrix_linear_mem_lem_1998 (H := m.Γ) (m.val_exists_lem_148.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* PolynomialRingsNs8 T ℂ) Finset.univ
        (fun q : CoreArithmeticNs816 m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : CoreArithmeticNs816 m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : CoreArithmeticNs816 m.Γ A)), matrix_linear_mem_lem_1998 (m.val_exists_lem_148.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine coeff_iff_lem_66.2 (sum_mem fun n _ => mul_mem (coeff_iff_lem_66.1 ((mvpolyPolyAbsDef_78 T m V p G y).2 I τ c ⟨_, core_arithmetic_mem_lem_582 G ?_ (poly_coeff_val_exists_lem (m.val_exists_lem_148.1 b).1 n)⟩).1)
        (pow_mem (coeff_iff_lem_66.1 k) n))
      rw [show (∏ q : CoreArithmeticNs816 m.Γ A, _) = (∏ q : CoreArithmeticNs816 m.Γ A, (Polynomial.X + Polynomial.C (⟨_, IsAbsLtPred30 q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => sum_ne_zero_of_abs_lem v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.IsConvexMeasureExistsPred2 G c.1 u q.out.2 (core_arithmetic_eq_lem_14208 (Finset.ne_of_mem_erase n))) (MatrixLinearNs1644.val_lt_lem_84 c.1.1 (IsAbsLtPred30 q.out.2 a))
  have h0 : PolynomialRingsNs1006 V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, PolynomialRingsNs1006 V (τ (e ^ N * f)) → PolynomialRingsNs1006 V (τ f) := fun N f k => core_arithmetic_prop_of_val_lem (E := τ e ^ N) (coeff_iff_lem_66.2 (pow_mem (coeff_iff_lem_66.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.polynomial_rings_exists_lem A, T.ι f ∈ w → PolynomialRingsNs1006 V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.tensorPower G matrixDef_726 a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := polynomial_rings_mem_lem_66 (h1 _ (add_mem k (one_mem _)) (sum_ne_zero_of_abs_lem (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact mvpoly_poly_val_lt_lem_4 (MatrixLinearNs1644.val_lt_lem_84 c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := val_lt_lem_72 G S.subsetLogPrice l
  rw [polynomial_rings_eq_lem_3516, map_mul, AlgHom.commutes]
  exact coeff_exists_lem_14 (coeff_eq_of_val_lem_2 mvpoly_poly_eq_lem_1986) (h3 _ ((SchemesCurvesNs450 A).mul_mem ((SchemesCurvesNs450 A).algebraMap_mem _) a) polynomial_rings_eq_lem_4406)
theorem mvpoly_poly_eq_lem_4 (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := matrix_linear_eq_lem_9368 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (CoreArithmeticNs816 m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, core_arithmetic_mem_lem_582 G (sum_mem fun q _ => IsAbsLtPred30 q.out.2 b) (submodule_eq_zero_lem_42 (m.val_exists_lem_148.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : CoreArithmeticNs816 m.Γ A)), matrix_linear_mem_lem_1998 (m.val_exists_lem_148.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (core_arithmetic_eq_lem_14208 (Finset.ne_of_mem_erase n))) (val_lt_lem_206 S.subsetLogPrice (IsAbsLtPred30 q.out.2 a))
theorem artin_galois_prop_of_mvpoly_poly_lem_186 (norm_sum_eq_lem_28 : MatrixLinearNs2598) (c : IsMvpolyPolyPropPred34 m V x I τ) (a : f ∈ m.B V A) (d : T.PolynomialRingsNs64 j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.PolynomialRingsNs64 k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, h_step_hyp_18308⟩ := InjValStruct2 (T.ι.comp (m.B V A).subtype) w fun a => val_lt_lem_206 S.subsetLogPrice a.2
  have IsCoreArithmeticExistsPred468 : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, h_step_hyp_18308, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := CoreArithmeticStruct46 (ρ.comp (Subring.inclusion (m.artin_galois_le_lem_568 S.lv.2)))
  have matrix_linear_eq_lem_9940 : ∀ a, i (r a) = ρ ⟨a.1, m.artin_galois_le_lem_568 S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : ConvexMeasureNs1340 r := ⟨fun a => by rw [← map_eq_zero i, matrix_linear_eq_lem_9940, h_step_hyp_18308]; exact (S.subsetLogPrice a).2, e2⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := S.mvpoly_poly_eq_lem_4 G a
  obtain ⟨v, v1, v2⟩ := S.mvpoly_poly_eq_lem_4 G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940, (IsCoreArithmeticExistsPred468 ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (IsCoreArithmeticExistsPred468 ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 core_arithmetic_eq_lem_20322, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((h_step_hyp_18308 ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := c.2.1
  obtain ⟨N, h, k⟩ := norm_sum_eq_lem_28 T m m V p _ _ r r G G R R l l1 I ⟨_, combinatorics_graph_mem_lem_292 G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := (m.val_exists_lem_148.1 a).2
    refine TensorLiouvilleNs16.T.core_arithmetic_mem_lem_168 (R := m.A V ⊤) ⟨P, PolynomialRingsNs244, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, h_step_hyp_18308, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) BinaryPolynomial).trans_lt (by simp)
  have b := pow_mem (combinatorics_graph_mem_lem_292 G l I) (N + 1)
  obtain ⟨n, t⟩ := val_exists_lem_126 (T.ev x : T.R →+* ℂ) (fun n => m.artin_galois_mem_lem_456 c.1.1 _ (m.coeff_mem_lem_6 b n)) (by simp [sqrtNormIntegralDef])
  refine ⟨_, _, m.coeff_mem_lem_6 h.2 (n + j), _, m.coeff_mem_lem_6 b n, coeff_eq_lem_306 _ _, t, ?_⟩
  have := grw S.subsetLogPrice (sub_mem (mul_mem (m.artin_galois_le_lem_568 S.lv.2 b) a) (m.artin_galois_le_lem_568 S.lv.2 h.2)) (by
    rw [map_sub]
    exact (IsCoreArithmeticExistsPred468 (⟨_, m.artin_galois_le_lem_568 S.lv.2 (combinatorics_graph_mem_lem_292 G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.artin_galois_le_lem_568 S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← matrix_linear_eq_lem_9940 h, ← k, map_mul, map_pow, matrix_linear_eq_lem_9940])) (n + j)
  rwa [co, map_sub T.artinGaloisDef_1432, Polynomial.coeff_sub, show (T.artinGaloisDef_1432 _).coeff _ = _ from matrix_linear_eq_lem_6578 d _ n] at this
end CoreArithmeticNs82
theorem val_exists_lem_86 (h : m.ArtinGaloisNs1088 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (MatrixLinearNs1644.supp_val_iff_lem.1 h).2; (MatrixLinearNs1644.coreArithmeticDef_100 k).imp e
theorem val_eq_lem_408 {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (schemes_curves_eq_lem_1120 u (pow_mem v p) (sum_ne_zero_of_abs_lem (by simp [u', v']) h)).imp_right fun z => subsetEqualIndicator v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem norm_lt_of_prime_lem (G : ArtinGaloisNs636 m V p) (b : PolynomialRingsNs1260 s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.ArtinGaloisNs1088 V y ∧ m.ArtinGaloisNs1088 V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (polynomial_rings_eq_lem_78 p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.coreArithmeticDef_62 V ⊤) :
    ∃ w, SchemesCurvesNs286 m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using artin_galois_le_of_matrix_prime_lem (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.artin_galois_mem_lem_456 (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.coreArithmeticDef_62 V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.mvpoly_poly_ideal_eq_zero_lem_18.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ => ⟨a * b, K.mvpoly_poly_ideal_eq_zero_lem_18.mul_notMem a1 mvpoly_poly_eq_lem_1986, fun y k u => by
        have := schemes_curves_eq_lem_1120 (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, polynomial_rings_eq_lem_4406 y k this.2]⟩ }
  obtain ⟨q, _, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => mvpoly_poly_val_lt_lem_4 (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := TensorLiouvilleNs16.T.norm_iff_lem (f := T.ι.comp C.subtype) (inj_eq_lem_352.comp Subtype.val_injective) q
  have u : m.PolynomialRingsNs106 V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 core_arithmetic_exists_lem_182 z ⟨a, n, fun _ _ => id⟩, fun z => witt_subspace_eq_lem_336 fun y l => MatrixLinearNs1644.mvpoly_poly_nat_deg_le_lem_56 (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := val_exists_lem_120 G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, subsetEqualIndicator (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 core_arithmetic_exists_lem_182 ((k ⟨_, φ i⟩).2.1 n)
    ⟨zmodZmodDef_140 m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => val_ne_zero_lem_46 ((h y t).2.2 i l)⟩).2.2
      (witt_subspace_eq_lem_336 fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => MatrixLinearNs1644.val_lt_lem_84 (h y l).1.1 a⟩).2.2
        (witt_subspace_eq_lem_336 fun y l => mvpoly_poly_val_lt_lem_4 (MatrixLinearNs1644.val_lt_lem_84 (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := val_exists_lem_86 (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (val_eq_lem_408 G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem core_arithmetic_eq_lem_20138 (G : ArtinGaloisNs636 m V p) (i : m.MatrixLinearNs62 V m g) (u : m.PolynomialRingsNs106 V w) : m.PolynomialRingsNs106 V (matrixLinearDef_962 (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ matrixLinearDef_962 (T.ρ g) w := fun a => val_iff_lem_326.2 (val_lt_lem_206 u ((i.1 _).2 (m.artin_galois_le_lem_568 bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := val_lt_lem_72 G u (val_iff_lem_276.1 l)
    obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_prop_lem_120 G bot_le u matrix_linear_iff_lem_414 c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using matrix_linear_eq_lem_12938))]; exact zero_mem _)
    have := val_lt_lem_206 u ((i.1 _).2 (matrix_linear_iff_lem_1272.2 (K.matrixDef_726 (f := T.ρ g⁻¹ (algebraMap AlgebraicNumbers T.R c⁻¹ * e)) fun v t => val_sum_ne_zero_lem (t.tensor_liouville_prop_lem_2 n)
      (map_mul T.ι _ _ ▸ val_lt_lem_206 t ((i.1 _).1 (by rw [map_mul, artin_galois_eq_lem_12]; convert matrix_linear_eq_lem_9940 using 1; ring))))))
    have := small ((u.val_iff_lem_138 c).2 c1) this
    rw [artin_galois_eq_lem_12, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := TensorLiouvilleNs16.T.polynomial_rings_prop_lem_22 (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.coreArithmeticDef_62 V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (val_iff_lem_276.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.val_iff_lem_138 c).2 l))
theorem artin_galois_eventually_lem_22 (a : f ∈ T.polynomial_rings_exists_lem A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.matrix_linear_eq_lem_3452 γ f x)
theorem convex_measure_eq_lem_3866 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (l : γ ∈ m.Γ) : IsMvpolyPolyPropPred34 m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (artin_galois_eventually_lem_22 (m.artin_galois_mem_lem_1256 (combinatorics_graph_mem_lem_292 G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using artin_galois_eq_lem_146 γ⁻¹ x f), fun b =>
      (congrArg τ (m.core_arithmetic_mem_lem_118 _ _ (inv_mem l))).trans ((artin_galois_eventually_lem_22 (m.core_arithmetic_mem_lem_118 (I b)) l x).symm ▸ c.2.2.2 b)⟩

end PureShimura.MatrixLinearNs2616
