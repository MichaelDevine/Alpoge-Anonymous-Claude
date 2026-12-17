import Proofs.General.AuxLemmas303

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.IntermediateFieldMvpolyNs64

variable {F : Type} [Field F] {M : ℕ}

theorem aeval_eq_of_mvpoly_lem_114 {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have aux_sym_8921 : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_iff_of_mvpoly_lem_8 [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with h_step_34025
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, h_step_34025,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [h_step_34025, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def aux_decl_849 (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem aeval_iff_of_mvpoly_lem_15 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ aux_decl_849 Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [aux_decl_849, Submodule.mem_iInf, RingHom.mem_ker]

theorem aeval_iff_of_mvpoly_lem_20 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ aux_decl_849 Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [aeval_iff_of_mvpoly_lem_15]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [aeval_eq_of_mvpoly_lem_114 hg, h x hx, mul_zero]

theorem mem_of_mvpoly_lem_22 [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ aux_decl_849 Q) (d : ℕ) : homogeneousComponent d p ∈ aux_decl_849 Q := by
  rw [aeval_iff_of_mvpoly_lem_20 (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (aeval_iff_of_mvpoly_lem_8 p x.rep).1 (aeval_iff_of_mvpoly_lem_15.1 hp x hx) d

theorem aux_le_lem_5677 {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    aux_decl_849 Q ≤ aux_decl_849 Q' := fun _ hp =>
  aeval_iff_of_mvpoly_lem_15.2 fun x hx c => aeval_iff_of_mvpoly_lem_15.1 hp x (h hx) c

theorem aux_lem_234 {P : Set (Projectivization F (Fin (M + 1) → F))}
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

theorem aux_lem_48 (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → aux_decl_849 Q' = aux_decl_849 Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = aux_decl_849 Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra aux_sym_8036
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (aux_le_lem_5677 hQ') (Ne.symm aux_sym_8036))

theorem aeval_eq_zero_of_mvpoly_lem_33 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → aux_decl_849 Q' = aux_decl_849 Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ aux_decl_849 {x ∈ Q | aeval x.rep g = 0} :=
    (aeval_iff_of_mvpoly_lem_20 hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (aeval_iff_of_mvpoly_lem_20 hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem aux_lem_12349 [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → aux_decl_849 Q' = aux_decl_849 Q) :
    (aux_decl_849 Q).IsPrime := by
  have hhom : (aux_decl_849 Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact mem_of_mvpoly_lem_22 hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ aux_decl_849 Q := htop ▸ Submodule.mem_top
    simpa using (aeval_iff_of_mvpoly_lem_20 (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have aux_sym_6589 := (aeval_iff_of_mvpoly_lem_20 (ha.mul hb)).1 hab
    rw [aeval_iff_of_mvpoly_lem_20 ha, aeval_iff_of_mvpoly_lem_20 hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (aeval_eq_zero_of_mvpoly_lem_33 hmax ha hA)
    · refine Or.inr (aeval_eq_zero_of_mvpoly_lem_33 hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := aux_sym_6589 x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def aux_sym_5556 (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem aux_lem_26993 (q : Polynomial F) (i b : Fin (M + 1)) :
    (aux_sym_5556 q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem aeval_eq_lem_34 {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (aux_sym_5556 q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [aux_sym_5556, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem aeval_eq_lem_44 (V : ProjVarietyInternal F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.aux_sym_271 p = algebraMap _ V.mvpolyLocalizationDef_2 (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.aux_sym_271 : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.mvpolyLocalizationDef_2) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.mvpolyLocalizationDef_2).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [ProjVarietyInternal.aux_sym_271]
  rw [this]
  rfl

theorem aeval_iff_of_mvpoly_lem_2 (V : ProjVarietyInternal F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.aux_sym_271 p = 0 := by
  rw [aeval_eq_lem_44, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev auxDef_4777 (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (aux_decl_849 Q).IsPrime)
    (hh : ∀ p ∈ aux_decl_849 Q, ∀ d, homogeneousComponent d p ∈ aux_decl_849 Q) (b : Fin (M + 1))
    (hb : X b ∉ aux_decl_849 Q) : ProjVarietyInternal F where
  M := M
  ideal := aux_decl_849 Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem aux_lem_9257 (V : ProjVarietyInternal F) : V.auxDef_212.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.aux_sym_271 i / V.aux_sym_271 j}.Finite :=
    (Set.finite_range fun aux_sym_9412 : Fin (V.M + 1) × Fin (V.M + 1) => V.aux_sym_271 aux_sym_9412.1 / V.aux_sym_271 aux_sym_9412.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem aux_lem_33230 (V : ProjVarietyInternal F) : ∃ n, HasTrdeg2 F V.auxDef_212 n ∧
    (n = 0 → Algebra.IsAlgebraic F V.auxDef_212) := by
  have : Algebra.EssFiniteType F V.auxDef_212 :=
    IntermediateField.essFiniteType_iff.2 (aux_lem_9257 V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.auxDef_212
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem aux_lem_27633 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (aux_decl_849 Q).IsPrime) (hh : ∀ p ∈ aux_decl_849 Q, ∀ d, homogeneousComponent d p ∈ aux_decl_849 Q)
    (b : Fin (M + 1)) (hb : X b ∉ aux_decl_849 Q) (h_step_45212 : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (auxDef_4777 Q hp hh b hb).auxDef_212) : Q.Finite := by
  classical
  have hcb : (auxDef_4777 Q hp hh b hb).aux_sym_271 b ≠ 0 := by
    simpa using (aeval_iff_of_mvpoly_lem_2 (auxDef_4777 Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (auxDef_4777 Q hp hh b hb).auxDef_212 := fun i =>
    ⟨(auxDef_4777 Q hp hh b hb).aux_sym_271 i / (auxDef_4777 Q hp hh b hb).aux_sym_271 b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q aux_sym_2439 hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, aux_sym_5556 (q i) i b ∈ aux_decl_849 Q := by
    intro i
    have h := congrArg (IntermediateField.val (auxDef_4777 Q hp hh b hb).auxDef_212) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (aeval_iff_of_mvpoly_lem_2 (auxDef_4777 Q hp hh b hb) (aux_sym_5556 (q i) i b)).2 ?_
    rw [aeval_eq_lem_34 _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have aux_sym_5102 : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (aeval_iff_of_mvpoly_lem_20 (aux_lem_26993 _ _ _)).1 (hG i) x hx
    rw [aeval_eq_lem_34 _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (aux_sym_2439 i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact aux_sym_5102 x hx hxb i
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
  refine (h_step_45212.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end aux_sym_5167.AuxNs5459.IntermediateFieldMvpolyNs64

namespace aux_sym_5167.AuxNs5459

open IntermediateFieldMvpolyNs64

theorem aux_lem_4527 : auxDef_128 := by
  intro F _ M P hP
  have := aux_lem_234 hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := aux_lem_48 P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have h_step_42629 : X b ∉ aux_decl_849 Q := fun h => hb (by
    simpa using (aeval_iff_of_mvpoly_lem_20 (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := aux_lem_12349 hQ hmax
  have hh : ∀ p ∈ aux_decl_849 Q, ∀ d, homogeneousComponent d p ∈ aux_decl_849 Q :=
    fun _ hp d => mem_of_mvpoly_lem_22 hp d
  have h_step_45212 : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine h_step_42629 ((aeval_iff_of_mvpoly_lem_20 (isHomogeneous_X F b)).2 ?_)
    exact aeval_eq_zero_of_mvpoly_lem_33 hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, aux_sym_6778, h0⟩ := aux_lem_33230 (auxDef_4777 Q hp hh b h_step_42629)
  refine ⟨auxDef_4777 Q hp hh b h_step_42629, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (aux_lem_27633 hp hh b h_step_42629 h_step_45212 (h0 hn)), aux_sym_6778, hQP,
    fun g e hg => ⟨?_, aeval_eq_zero_of_mvpoly_lem_33 hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ aux_decl_849 Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (aeval_iff_of_mvpoly_lem_20 hg).symm

end aux_sym_5167.AuxNs5459
