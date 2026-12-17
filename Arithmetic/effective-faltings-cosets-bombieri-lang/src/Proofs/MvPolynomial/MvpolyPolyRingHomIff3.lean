module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly84

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2887
open MvPolynomial AuxNs3590
variable (S : AuxNs1802)

private theorem aeval_iff_of_mvpoly_lem_7 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.AuxStruct13 M}
    {x y : Fin (S.r + 1) → M} (hx : P.AuxNs346 x) (hy : P.AuxNs346 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.aux_lem_11091 hy
  rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aeval_eq_zero_of_mvpoly_alg_hom_lem_5 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.AuxStruct13 S.E)} {δ : S.G.AuxStruct13 M} (hδ : S.mvpolyAevalDef_87 H δ) {x : Fin (S.r + 1) → M} (hx : δ.AuxNs346 x)
    {Ψ : MvPolynomial (Fin (S.r + 1)) M} {d : ℕ} (hΨ : Ψ.IsHomogeneous d)
    (hH : ∀ h ∈ H, aeval (fun l => algebraMap S.E M (h.1.rep l)) Ψ = 0) : aeval x Ψ = 0 := by
  classical
  let b := Module.Free.chooseBasis S.E M
  let part : Module.Free.ChooseBasisIndex S.E M → MvPolynomial (Fin (S.r + 1)) S.E := fun β =>
    ∑ m ∈ Ψ.support, monomial m (b.repr (Ψ.coeff m) β)
  have hcoeff : ∀ β m, (part β).coeff m = b.repr (Ψ.coeff m) β := by
    intro β m
    simp only [part, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]
      simp
  let T := Ψ.support.biUnion fun m => (b.repr (Ψ.coeff m)).support
  have hsplit : Ψ = ∑ β ∈ T, C (b β) * map (algebraMap S.E M) (part β) := by
    ext m
    simp only [coeff_sum, coeff_C_mul, coeff_map, hcoeff]
    by_cases hm : m ∈ Ψ.support
    · conv_lhs => rw [← b.linearCombination_repr (Ψ.coeff m), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset (b.repr (Ψ.coeff m))
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (Ψ.coeff m)).support) hm) (fun β a => a • b β)
        fun β _ => zero_smul S.E (b β)]
      exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
    · simp [notMem_support_iff.1 hm]
  have aux_sym_398 : ∀ z : Fin (S.r + 1) → M, aeval z Ψ = ∑ β ∈ T, b β * aeval z (part β) := by
    intro z
    conv_lhs => rw [hsplit]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  have aux_sym_11019 : ∀ β, (part β).IsHomogeneous d := by
    intro β m hm
    apply hΨ
    intro h0
    apply hm
    rw [hcoeff, h0]
    simp
  have h_step_17180 : ∀ β ∈ T, ∀ h ∈ H, aeval h.1.rep (part β) = 0 := by
    intro β hβ h hh
    have h0 := hH h hh
    rw [aux_sym_398] at h0
    have li := (linearIndependent_iff'.1 b.linearIndependent) T (fun β => aeval h.1.rep (part β)) ?_ β hβ
    · exact li
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId S.E M) h.1.rep (part β)
    simp only [Algebra.ofId_apply] at e
    rw [e, Algebra.smul_def, mul_comm]
  rw [aux_sym_398]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [(aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 δ) hx (aux_sym_11019 β)).1 (hδ _ d (aux_sym_11019 β) (h_step_17180 β hβ)), mul_zero]

private theorem aeval_eq_zero_of_mvpoly_alg_hom_lem_3 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.AuxStruct13 S.E)} {δ : S.G.AuxStruct13 M} (hδ : S.mvpolyAevalDef_87 H δ) {x : Fin (S.r + 1) → M} (hx : δ.AuxNs346 x)
    (Ψ : MvPolynomial (Fin (S.r + 1)) M)
    (hH : ∀ h ∈ H, ∀ t : S.E, t ≠ 0 → aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ = 0) :
    aeval x Ψ = 0 := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  rw [← sum_homogeneousComponent Ψ, map_sum]
  refine Finset.sum_eq_zero fun d hd =>
    aeval_eq_zero_of_mvpoly_alg_hom_lem_5 S hδ hx (homogeneousComponent_isHomogeneous d Ψ) fun h hh => ?_
  set y : Fin (S.r + 1) → M := fun l => algebraMap S.E M (h.1.rep l) with hy
  set F : Polynomial M := ∑ d ∈ Finset.range (Ψ.totalDegree + 1),
    Polynomial.C (aeval y (homogeneousComponent d Ψ)) * Polynomial.X ^ d with h_step_29193
  have hF : ∀ t : S.E, F.eval (algebraMap S.E M t) = aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ := by
    intro t
    have e : (fun l => algebraMap S.E M (t * h.1.rep l)) = algebraMap S.E M t • y := by
      funext l
      simp [hy, smul_eq_mul]
    rw [e]
    simp only [h_step_29193, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    conv_rhs => rw [← sum_homogeneousComponent Ψ, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous d Ψ)]
    ring
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((algebraMap S.E M) '' ({0}ᶜ : Set S.E)).Infinite :=
      Set.Infinite.image (algebraMap S.E M).injective.injOn (Set.finite_singleton 0).infinite_compl
    refine hinf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact hH h hh t ht
  have := congrArg (fun q : Polynomial M => q.coeff d) hF0
  simp only [h_step_29193, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range] at this
  simpa [Finset.mem_range.1 hd] using this

private theorem aeval_of_mvpoly_lem_99 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (z : Fin (S.r + 1) → N) (g : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) N) (j : Fin S.G.n)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval z (aeval (fun l => aeval g (S.G.law j l)) q) =
      aeval (fun l => aeval (fun s => aeval z (g s)) (S.G.law j l)) q := by
  have e1 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 ((aeval z).restrictScalars S.E) (fun l => aeval g (S.G.law j l)) q
  simp only [AlgHom.restrictScalars_apply] at e1
  rw [← e1]
  refine congrArg (fun v => aeval v q) (funext fun l => ?_)
  have e2 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 ((aeval z).restrictScalars S.k) g (S.G.law j l)
  simp only [AlgHom.restrictScalars_apply] at e2
  exact e2.symm

private theorem alg_hom_lem_55 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (c : S.G.AuxStruct13 S.E) {t : S.E} (ht : t ≠ 0) : (S.const N c).AuxNs346 fun l => algebraMap S.E N (t * c.1.rep l) := by
  have h1 : (S.const N c).AuxNs346 fun l => algebraMap S.E N (c.1.rep l) := by
    have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E N) (AuxStruct13.aux_lem_21389 c)
    simpa [AuxNs1802.const] using this
  convert h1.smul ((map_ne_zero (algebraMap S.E N)).2 ht) using 1
  funext l
  simp [smul_eq_mul]

private theorem aux_lem_5266 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : Set (S.G.AuxStruct13 S.E)} {c : S.G.AuxStruct13 S.E} (hc : c ∈ H) : S.mvpolyAevalDef_87 H (S.const N c) := by
  intro q e hq h_step_17180
  rw [aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) (alg_hom_lem_55 S c one_ne_zero) hq]
  have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId S.E N) c.1.rep q
  simp only [Algebra.ofId_apply] at this
  simp only [one_mul]
  rw [this, h_step_17180 c hc, map_zero]

private theorem of_alg_hom_lem_128 {K N : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N] (f : K →ₐ[S.E] N) {H : Set (S.G.AuxStruct13 S.E)} {δ : S.G.AuxStruct13 K} (hδ : S.mvpolyAevalDef_87 H δ) :
    S.mvpolyAevalDef_87 H (S.G.map S.homogeneous (f.restrictScalars S.k) δ) := by
  intro q e hq h_step_17180
  have hy := S.G.aux_lem_17408 S.homogeneous (f.restrictScalars S.k) (AuxStruct13.aux_lem_21389 δ)
  rw [aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hy hq]
  show aeval (fun l => f (δ.1.rep l)) q = 0
  rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 f, hδ q e hq h_step_17180, map_zero]

private theorem aeval_eq_zero_of_mvpoly_lem_17 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : AddSubgroup (S.G.AuxStruct13 S.E)} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h_step_17180 : ∀ p ∈ (H : Set (S.G.AuxStruct13 S.E)), aeval p.1.rep q = 0) {A B : S.G.AuxStruct13 N}
    {a b : Fin (S.r + 1) → N} (ha : A.AuxNs346 a) (hb : B.AuxNs346 b) (hAB : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (A - B))
    (j : Fin S.G.n) : aeval (fun l => aeval (Sum.elim a b) (S.G.law j l)) q = 0 := by
  by_cases h0 : (fun l => aeval (Sum.elim a b) (S.G.law j l)) = 0
  · rw [h0]
    have e0 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId S.E N) (0 : S.G.AuxStruct13 S.E).1.rep q
    rw [h_step_17180 0 H.zero_mem, map_zero] at e0
    have h1 := AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq (0 : N)
      (fun l => Algebra.ofId S.E N ((0 : S.G.AuxStruct13 S.E).1.rep l))
    rw [zero_smul, e0, mul_zero] at h1
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs := S.G.sound N A B a b ha hb j l hl
    exact (aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hs hq).1 (hAB q e hq h_step_17180)

private theorem aux_lem_31734 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (H : AddSubgroup (S.G.AuxStruct13 S.E)) {δ δ' : S.G.AuxStruct13 M} (hδ : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) δ)
    (aux_sym_5513 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) δ') : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (δ - δ') := by
  intro q e hq h_step_17180
  have hX : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim X (fun m => C (w m)) s)) = Sum.elim z w := by
    intro w z
    funext s
    cases s <;> simp
  have hY : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim (fun m => C (w m)) X s)) = Sum.elim w z := by
    intro w z
    funext s
    cases s <;> simp
  have h_step_8391 : ∀ {x : Fin (S.r + 1) → M}, δ.AuxNs346 x → ∀ h' ∈ H, ∀ t : S.E, t ≠ 0 → ∀ j,
      aeval (fun l => aeval (Sum.elim x fun m => algebraMap S.E M (t * h'.1.rep m)) (S.G.law j l)) q = 0 := by
    intro x hx h' hh' t ht j
    have hΨ := fun z => aeval_of_mvpoly_lem_99 S z
      (Sum.elim X fun m => C (algebraMap S.E M (t * h'.1.rep m))) j q
    simp only [hX] at hΨ
    rw [← hΨ]
    refine aeval_eq_zero_of_mvpoly_alg_hom_lem_3 S hδ hx _ fun h hh s hs => ?_
    rw [hΨ]
    refine aeval_eq_zero_of_mvpoly_lem_17 S hq h_step_17180 (alg_hom_lem_55 S h hs) (alg_hom_lem_55 S h' ht) ?_ j
    rw [← map_sub]
    exact aux_lem_5266 S (H.sub_mem hh hh')
  have h_step_30262 : ∀ {x x' : Fin (S.r + 1) → M}, δ.AuxNs346 x → δ'.AuxNs346 x' → ∀ j,
      aeval (fun l => aeval (Sum.elim x x') (S.G.law j l)) q = 0 := by
    intro x x' hx hx' j
    have hΨ := fun z => aeval_of_mvpoly_lem_99 S z (Sum.elim (fun m => C (x m)) X) j q
    simp only [hY] at hΨ
    rw [← hΨ]
    refine aeval_eq_zero_of_mvpoly_alg_hom_lem_3 S aux_sym_5513 hx' _ fun h hh s hs => ?_
    rw [hΨ]
    exact h_step_8391 hx h hh s hs j
  obtain ⟨j, l, hjl⟩ := S.G.complete M δ δ' _ _ (AuxStruct13.aux_lem_21389 δ) (AuxStruct13.aux_lem_21389 δ')
  have hs := S.G.sound M δ δ' _ _ (AuxStruct13.aux_lem_21389 δ) (AuxStruct13.aux_lem_21389 δ') j l hjl
  exact (aeval_iff_of_mvpoly_lem_7 S hs (AuxStruct13.aux_lem_21389 _) hq).1 (h_step_30262 (AuxStruct13.aux_lem_21389 δ) (AuxStruct13.aux_lem_21389 δ') j)

theorem of_alg_hom_lem_17 (H : AddSubgroup (S.G.AuxStruct13 S.E)) {K K' K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K'] [Field K₂]
    [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂] (i : K →ₐ[S.E] K₂) (i' : K' →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : S.G.AuxStruct13 K} {P' : S.G.AuxStruct13 K'}
    (hP : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) P) (hP' : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) P') :
    S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E))
      (S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P') :=
  aux_lem_31734 S H (of_alg_hom_lem_128 S i hP) (of_alg_hom_lem_128 S i' hP')

theorem aux_lem_31185 (H : AddSubgroup (S.G.AuxStruct13 S.E)) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.AuxStruct13 K} (hP : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) P) {c : S.G.AuxStruct13 S.E}
    (hc : c ∈ H) : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (P + S.const K c) := by
  have := aux_lem_31734 S H hP (aux_lem_5266 S (N := K) (H.neg_mem hc))
  rwa [map_neg, sub_neg_eq_add] at this

end AuxNs3019.AuxNs3294.AuxNs2887
