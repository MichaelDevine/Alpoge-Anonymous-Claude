import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs2182

variable {F : Type} [Field F] {M : ℕ}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem polynomial_rings_iff_of_mvpoly_poly_lem_34 [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with h_step_hyp_38540
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, h_step_hyp_38540,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [h_step_hyp_38540, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def mvpolyPolyIdealDef_162 (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_90 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ mvpolyPolyIdealDef_162 Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [mvpolyPolyIdealDef_162, Submodule.mem_iInf, RingHom.mem_ker]

theorem polynomial_rings_iff_of_mvpoly_poly_lem_70 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ mvpolyPolyIdealDef_162 Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_90]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hg, h x hx, mul_zero]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_34 [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ mvpolyPolyIdealDef_162 Q) (d : ℕ) : homogeneousComponent d p ∈ mvpolyPolyIdealDef_162 Q := by
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_70 (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (polynomial_rings_iff_of_mvpoly_poly_lem_34 p x.rep).1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_90.1 hp x hx) d

theorem polynomial_rings_le_lem_1034 {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    mvpolyPolyIdealDef_162 Q ≤ mvpolyPolyIdealDef_162 Q' := fun _ hp =>
  polynomial_rings_eq_zero_of_mvpoly_poly_lem_90.2 fun x hx c => polynomial_rings_eq_zero_of_mvpoly_poly_lem_90.1 hp x (h hx) c

theorem polynomial_rings_prop_lem_8 {P : Set (Projectivization F (Fin (M + 1) → F))}
    (hP : P.Infinite) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite (Projectivization F (Fin (M + 1) → F)) :=
    Finite.of_injective (fun x => x.rep) fun x y h => by
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul]; exact h.symm⟩
        _ = y := Projectivization.mk_rep y
  exact hP (Set.toFinite P)

theorem combinatorics_graph_exists_of_matrix_lem (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → mvpolyPolyIdealDef_162 Q' = mvpolyPolyIdealDef_162 Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = mvpolyPolyIdealDef_162 Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (polynomial_rings_le_lem_1034 hQ') (Ne.symm coeff_ne_zero_of_val_lem))

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_160 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → mvpolyPolyIdealDef_162 Q' = mvpolyPolyIdealDef_162 Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ mvpolyPolyIdealDef_162 {x ∈ Q | aeval x.rep g = 0} :=
    (polynomial_rings_iff_of_mvpoly_poly_lem_70 hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (polynomial_rings_iff_of_mvpoly_poly_lem_70 hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem prime_prop_lem_18 [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → mvpolyPolyIdealDef_162 Q' = mvpolyPolyIdealDef_162 Q) :
    (mvpolyPolyIdealDef_162 Q).IsPrime := by
  have hhom : (mvpolyPolyIdealDef_162 Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_34 hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ mvpolyPolyIdealDef_162 Q := htop ▸ Submodule.mem_top
    simpa using (polynomial_rings_iff_of_mvpoly_poly_lem_70 (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have core_arithmetic_eq_lem_15176 := (polynomial_rings_iff_of_mvpoly_poly_lem_70 (ha.mul hb)).1 hab
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_70 ha, polynomial_rings_iff_of_mvpoly_poly_lem_70 hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (polynomial_rings_eq_zero_of_mvpoly_poly_lem_160 hmax ha hA)
    · refine Or.inr (polynomial_rings_eq_zero_of_mvpoly_poly_lem_160 hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := core_arithmetic_eq_lem_15176 x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def IsMvpolyPolySuppLePred16 (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem artin_galois_prop_of_mvpoly_poly_lem_372 (q : Polynomial F) (i b : Fin (M + 1)) :
    (IsMvpolyPolySuppLePred16 q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_304 {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (IsMvpolyPolySuppLePred16 q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [IsMvpolyPolySuppLePred16, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem mvpoly_poly_mem_lem_88 (V : PolynomialRingsNs1224 F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.artinGaloisDef_50 p = algebraMap _ V.MvpolyPolyStruct28 (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.artinGaloisDef_50 : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.MvpolyPolyStruct28) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.MvpolyPolyStruct28).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [PolynomialRingsNs1224.artinGaloisDef_50]
  rw [this]
  rfl

theorem polynomial_rings_iff_of_mvpoly_poly_lem_6 (V : PolynomialRingsNs1224 F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.artinGaloisDef_50 p = 0 := by
  rw [mvpoly_poly_mem_lem_88, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev primeDef_94 (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (mvpolyPolyIdealDef_162 Q).IsPrime)
    (hh : ∀ p ∈ mvpolyPolyIdealDef_162 Q, ∀ d, homogeneousComponent d p ∈ mvpolyPolyIdealDef_162 Q) (b : Fin (M + 1))
    (hb : X b ∉ mvpolyPolyIdealDef_162 Q) : PolynomialRingsNs1224 F where
  M := M
  ideal := mvpolyPolyIdealDef_162 Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem abs_exists_lem_144 (V : PolynomialRingsNs1224 F) : V.SchemesCurvesStruct8.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.artinGaloisDef_50 i / V.artinGaloisDef_50 j}.Finite :=
    (Set.finite_range fun mvpolyPolyAbsDef_78 : Fin (V.M + 1) × Fin (V.M + 1) => V.artinGaloisDef_50 mvpolyPolyAbsDef_78.1 / V.artinGaloisDef_50 mvpolyPolyAbsDef_78.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem polynomial_rings_exists_lem_840 (V : PolynomialRingsNs1224 F) : ∃ n, HasTrdeg F V.SchemesCurvesStruct8 n ∧
    (n = 0 → Algebra.IsAlgebraic F V.SchemesCurvesStruct8) := by
  have : Algebra.EssFiniteType F V.SchemesCurvesStruct8 :=
    IntermediateField.essFiniteType_iff.2 (abs_exists_lem_144 V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.SchemesCurvesStruct8
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem polynomial_rings_finite_of_prime_abs_lem {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (mvpolyPolyIdealDef_162 Q).IsPrime) (hh : ∀ p ∈ mvpolyPolyIdealDef_162 Q, ∀ d, homogeneousComponent d p ∈ mvpolyPolyIdealDef_162 Q)
    (b : Fin (M + 1)) (hb : X b ∉ mvpolyPolyIdealDef_162 Q) (h_step_hyp_51056 : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (primeDef_94 Q hp hh b hb).SchemesCurvesStruct8) : Q.Finite := by
  classical
  have hcb : (primeDef_94 Q hp hh b hb).artinGaloisDef_50 b ≠ 0 := by
    simpa using (polynomial_rings_iff_of_mvpoly_poly_lem_6 (primeDef_94 Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (primeDef_94 Q hp hh b hb).SchemesCurvesStruct8 := fun i =>
    ⟨(primeDef_94 Q hp hh b hb).artinGaloisDef_50 i / (primeDef_94 Q hp hh b hb).artinGaloisDef_50 b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q polynomial_rings_eq_lem_1442 hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, IsMvpolyPolySuppLePred16 (q i) i b ∈ mvpolyPolyIdealDef_162 Q := by
    intro i
    have h := congrArg (IntermediateField.val (primeDef_94 Q hp hh b hb).SchemesCurvesStruct8) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (polynomial_rings_iff_of_mvpoly_poly_lem_6 (primeDef_94 Q hp hh b hb) (IsMvpolyPolySuppLePred16 (q i) i b)).2 ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_304 _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (polynomial_rings_iff_of_mvpoly_poly_lem_70 (artin_galois_prop_of_mvpoly_poly_lem_372 _ _ _)).1 (hG i) x hx
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_304 _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (polynomial_rings_eq_lem_1442 i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact witt_subspace_prop_of_mvpoly_poly_lem_138 x hx hxb i
    · rintro x ⟨_, hxb⟩ y ⟨_, hyb⟩ hxy
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero := by
          refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            ⟨x.rep b / y.rep b, funext fun i => ?_⟩
          have h := congrFun hxy i
          simp only at h
          rw [div_eq_div_iff hxb hyb] at h
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hyb]
          linear_combination -h
        _ = y := Projectivization.mk_rep y
  refine (h_step_hyp_51056.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end Arithmetic2.Hyperbolic.PolynomialRingsNs2182

namespace Arithmetic2.Hyperbolic

open PolynomialRingsNs2182

theorem polynomial_rings_eq_lem_932 : MvpolyPolyAbsStruct2 := by
  intro F _ M P hP
  have := polynomial_rings_prop_lem_8 hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := combinatorics_graph_exists_of_matrix_lem P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have h_le_hyp_11880 : X b ∉ mvpolyPolyIdealDef_162 Q := fun h => hb (by
    simpa using (polynomial_rings_iff_of_mvpoly_poly_lem_70 (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := prime_prop_lem_18 hQ hmax
  have hh : ∀ p ∈ mvpolyPolyIdealDef_162 Q, ∀ d, homogeneousComponent d p ∈ mvpolyPolyIdealDef_162 Q :=
    fun _ hp d => polynomial_rings_mem_of_mvpoly_poly_lem_34 hp d
  have h_step_hyp_51056 : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine h_le_hyp_11880 ((polynomial_rings_iff_of_mvpoly_poly_lem_70 (isHomogeneous_X F b)).2 ?_)
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_160 hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, matrix_linear_mem_lem_1702, h0⟩ := polynomial_rings_exists_lem_840 (primeDef_94 Q hp hh b h_le_hyp_11880)
  refine ⟨primeDef_94 Q hp hh b h_le_hyp_11880, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (polynomial_rings_finite_of_prime_abs_lem hp hh b h_le_hyp_11880 h_step_hyp_51056 (h0 hn)), matrix_linear_mem_lem_1702, hQP,
    fun g e hg => ⟨?_, polynomial_rings_eq_zero_of_mvpoly_poly_lem_160 hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ mvpolyPolyIdealDef_162 Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (polynomial_rings_iff_of_mvpoly_poly_lem_70 hg).symm

end Arithmetic2.Hyperbolic
