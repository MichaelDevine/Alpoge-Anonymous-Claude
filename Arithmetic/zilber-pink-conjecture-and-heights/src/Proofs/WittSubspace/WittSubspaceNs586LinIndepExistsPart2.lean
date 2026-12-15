module
public import Proofs.WittSubspace.WittSubspaceNs586WittSubspaceNs764Part2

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
    (zmodDef_48 : ∀ y : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K,
      f (ev A (convexMeasureDef_112 dep) (ArtinGaloisNs1088.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, WittSubspaceNs122 p (lin_indep_exists_lem ht f) D n ∧ (∀ β : ConvexMeasureNs106 dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : ConvexMeasureNs106 dep → ℤ, val t (wittDef_82 p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := prime_eq_zero_lem_26 (p := p) K (A := A)
  obtain ⟨M, hM, val_fld_2864⟩ := witt_subspace_exists_lem_6 (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := WittSubspaceFacNs.prod_eq_zero_of_coeff_lem hc K hT (D + M) fun I β h =>
    val_fld_2864 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (lin_indep_exists_lem ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : abs_exists_lem_108 p K t _ ≤ ⊥) ((witt_subspace_iff_lem_64 ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact h_eq_hyp_4572 I β hI
  · rw [← zmodDef_48, show ArtinGaloisNs1088.map (algebraMap K A) (wittDef_82 p K z) = wittDef_82 p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, witt_eq_lem_82 hp]
    rfl
omit [CharP K p] in
theorem abs_mem_lem_282 {ht : MatrixLinearCommNs p K t} {S : CombinatoricsGraphNs4 dep → Prop} {x : A}
    (hx : x ∈ ((lin_indep_exists_lem ht f).tensorLiouvilleDef_10 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, IsSubmoduleEqPred6 p K D t s := by
  refine (Submodule.span_le.2 ?_ : abs_exists_lem_108 p K t _ ≤ _) ((witt_subspace_iff_lem_64 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => IsSubmoduleEqPred6 p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem witt_subspace_eq_of_witt_prod_lem (hc : WittWittStruct p c) {ht : MatrixLinearCommNs p K t} {n : ConvexMeasureNs106 dep → ℕ → A}
    (h : WittSubspaceNs122 p (lin_indep_exists_lem ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : WittSubspaceNs764 p c (lin_indep_exists_lem ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : ConvexMeasureNs106 dep, D + β.1.2 + 1 ≤ M)
    (zmodDef_48 : ∀ z : ConvexMeasureNs106 dep → ℤ, val t (wittDef_82 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (prodDef_148 p dep c K) (f.comp (aeval fun β : ConvexMeasureNs106 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (witt_subspace_iff_lem_64 ht).1 ((lin_indep_exists_lem ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.witt_subspace_mem_lem_612 β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact abs_mem_lem_282 (g.lead h hc a)
  · refine ⟨f (∏ β, IsWittProdEqZeroPred p c D n β (z β.1.1)), (witt_subspace_iff_lem_64 ht).1 ((lin_indep_exists_lem ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((lin_indep_exists_lem ht f).sum_prod_mem_of_witt_lem (R := fun a w : ConvexMeasureNs106 dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (lin_indep_exists_lem ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.witt_subspace_eq_zero_lem_244 hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, prodDef_148, map_prod, zmodDef_48, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.witt_prod_mem_lem hc β (z β.1.1) (hM β), ← map_sub]
    convert (witt_subspace_iff_lem_64 ht).1 (g.core_arithmetic_nonempty_lem h hc z) using 5
    exact (witt_eq_lem_118 c _ (aeval (R := K) fun β : ConvexMeasureNs106 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [wittDef_82])
  · obtain ⟨q, polynomial_rings_eq_lem_1442, hq⟩ := h.witt_poly_coeff_mem_lem hc β
    refine ⟨f (IsWittProdEqZeroPred p c D n β ((p : ℤ) ^ β.1.2)), (witt_subspace_iff_lem_64 ht).1 (h.witt_subspace_eq_zero_lem_244 hc β _), q, polynomial_rings_eq_lem_1442, ?_⟩
    rw [zmodDef_48, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.witt_prod_mem_lem hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
