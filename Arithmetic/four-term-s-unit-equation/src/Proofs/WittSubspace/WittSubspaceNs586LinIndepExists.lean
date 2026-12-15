module
public import Proofs.WittSubspace.WittSubspaceNs586WittSubspaceNs764

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def lin_indep_exists_lem {t : CombinatoricsGraphNs4 dep →₀ E} (ht : MatrixLinearCommNs p K t) (f : A →ₐ[K] E) : ConvexMeasureNs1988 K A (ι → ℕ) where
  G S := (abs_exists_lem_108 p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [witt_subspace_eq_zero_lem_90], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.matrix_linear_mem_lem_20 h hx hy

theorem witt_subspace_iff_lem_64 {t : CombinatoricsGraphNs4 dep →₀ E} (ht : MatrixLinearCommNs p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (lin_indep_exists_lem ht f).G S ↔ f x ∈ abs_exists_lem_108 p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E} {f : A →ₐ[K] E}

theorem core_arithmetic_ne_zero_lem_424 (hc : WittWittStruct p c) (ht : MatrixLinearCommNs p K t)
    (h_eq_hyp_4572 : ∀ I (β : ConvexMeasureNs106 dep), p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β → t I = 0) (hf : Function.Injective f)
    {T : CoreArithmeticNs16 A (convexMeasureDef_112 dep)} (hT : WittSubspaceFacNs p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (zmodDef_48 : ∀ y : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K, f (ev A (convexMeasureDef_112 dep) (ArtinGaloisNs1088.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, WittSubspaceNs122 p (lin_indep_exists_lem ht f) D n ∧ (∀ β : ConvexMeasureNs106 dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : ConvexMeasureNs106 dep → ℤ, val t (wittDef_82 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : ConvexMeasureNs106 dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.prod_eq_zero_of_coeff_lem hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_eq_hyp_4572 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : IsSubmoduleCoeffAbsExistsPred2 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (witt_subspace_iff_lem_64 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : abs_exists_lem_108 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_eq_hyp_4572 I β hI
    rw [map_zero]
    exact hb ((witt_subspace_iff_lem_64 ht).1 hx)
  · rw [← zmodDef_48, ArtinGaloisNs1088.witt_eq_lem_34, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => witt_eq_lem_82 (prime_eq_zero_lem_26 K) z β i _

omit [CharP K p] in
theorem abs_mem_lem_282 {ht : MatrixLinearCommNs p K t} {S : CombinatoricsGraphNs4 dep → Prop} {x : A}
    (hx : x ∈ ((lin_indep_exists_lem ht f).tensorLiouvilleDef_10 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, IsSubmoduleEqPred6 p K D t s := by
  refine (Submodule.span_le.2 ?_ : abs_exists_lem_108 p K t _ ≤ _) ((witt_subspace_iff_lem_64 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => IsSubmoduleEqPred6 p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem witt_subspace_eq_of_witt_prod_lem (hc : WittWittStruct p c) {ht : MatrixLinearCommNs p K t} {n : ConvexMeasureNs106 dep → ℕ → A} (h : WittSubspaceNs122 p (lin_indep_exists_lem ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : WittSubspaceNs764 p c (lin_indep_exists_lem ht f) D n M' ν) {M : ℕ} (hM : ∀ β : ConvexMeasureNs106 dep, D + β.1.2 + 1 ≤ M)
    (zmodDef_48 : ∀ z : ConvexMeasureNs106 dep → ℤ, val t (wittDef_82 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (prodDef_148 p dep c K) (f.comp (aeval fun β : ConvexMeasureNs106 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  convex_measure_eq_zero_lem_1016 β := by
    refine (witt_subspace_iff_lem_64 ht).1 ((lin_indep_exists_lem ht f).mono ?_ (h.witt_subspace_mem_lem_612 β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact abs_mem_lem_282 (g.lead h hc a)
  point z := by
    have hR : MatrixLinearStruct30 fun u w : ConvexMeasureNs106 dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, IsWittProdEqZeroPred p c D n β (z β.1.1)), (witt_subspace_iff_lem_64 ht).1 ?_, ?_⟩
    · have := (lin_indep_exists_lem ht f).sum_prod_mem_of_witt_lem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => IsWittProdEqZeroPred p c D n β (z β.1.1)) fun β _ => (lin_indep_exists_lem ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.witt_subspace_eq_zero_lem_244 hc β _)
      rwa [Finset.univ_sum_single fun β : ConvexMeasureNs106 dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : ConvexMeasureNs106 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (prodDef_148 p dep c K z) =
          ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [prodDef_148, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, witt_eq_lem_118, wittDef_82, map_intCast, RingHom.coe_coe, aeval_X]
      rw [zmodDef_48, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.witt_prod_mem_lem hc β (z β.1.1) (hM β)]
      exact (witt_subspace_iff_lem_64 ht).1 (g.core_arithmetic_nonempty_lem h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.witt_poly_coeff_mem_lem hc β
    refine ⟨f (IsWittProdEqZeroPred p c D n β ((p : ℤ) ^ β.1.2)), (witt_subspace_iff_lem_64 ht).1 (h.witt_subspace_eq_zero_lem_244 hc β _), q, hq, ?_⟩
    rw [zmodDef_48, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.witt_prod_mem_lem hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => witt_coeff_eq_lem_76 hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
