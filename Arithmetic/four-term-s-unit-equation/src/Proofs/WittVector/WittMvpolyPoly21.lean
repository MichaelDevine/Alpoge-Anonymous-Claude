module
public import Proofs.WittVector.WittMvpolyPrimeDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def aux_sym_425 {t : aux_sym_87 dep →₀ E} (ht : AuxNs5071 p K t) (f : A →ₐ[K] E) : AuxStruct302 K A (ι → ℕ) where
  G S := (aux_sym_2433 p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [aux_lem_9788], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.aux_mem_lem_20 h hx hy

theorem iff_of_alg_hom_lem_17 {t : aux_sym_87 dep →₀ E} (ht : AuxNs5071 p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (aux_sym_425 ht f).G S ↔ f x ∈ aux_sym_2433 p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : aux_sym_87 (auxDef_1572 dep) →₀ E} {f : A →ₐ[K] E}

theorem aux_lem_17258 (hc : WittStruct2 p c) (ht : AuxNs5071 p K t)
    (h_step_26491 : ∀ I (β : aux_sym_384 dep), p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β → t I = 0) (hf : Function.Injective f)
    {T : AuxStruct4 A (auxDef_1572 dep)} (hT : AuxNs1793 p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (aux_sym_1515 : ∀ y : aux_sym_3628 p (aux_sym_384 dep) K, f (ev A (auxDef_1572 dep) (aux_sym_3628.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, aux_sym_788 p (aux_sym_425 ht f) D n ∧ (∀ β : aux_sym_384 dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : aux_sym_384 dep → ℤ, val t (wittDef_21 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : aux_sym_384 dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.aux_lem_7490 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_step_26491 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : submoduleCoeffDef p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iff_of_alg_hom_lem_17 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : aux_sym_2433 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_step_26491 I β hI
    rw [map_zero]
    exact hb ((iff_of_alg_hom_lem_17 ht).1 hx)
  · rw [← aux_sym_1515, aux_sym_3628.eq_of_ring_hom_lem_69, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => witt_eq_lem_11 (aux_eq_zero_lem_915 K) z β i _

omit [CharP K p] in
theorem i_sup_mem_lem_6 {ht : AuxNs5071 p K t} {S : aux_sym_87 dep → Prop} {x : A}
    (hx : x ∈ ((aux_sym_425 ht f).aux_sym_254 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, submoduleDef_61 p K D t s := by
  refine (Submodule.span_le.2 ?_ : aux_sym_2433 p K t _ ≤ _) ((iff_of_alg_hom_lem_17 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => submoduleDef_61 p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem aeval_of_witt_finset_lem (hc : WittStruct2 p c) {ht : AuxNs5071 p K t} {n : aux_sym_384 dep → ℕ → A} (h : aux_sym_788 p (aux_sym_425 ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : AuxNs4472 p c (aux_sym_425 ht f) D n M' ν) {M : ℕ} (hM : ∀ β : aux_sym_384 dep, D + β.1.2 + 1 ≤ M)
    (aux_sym_1515 : ∀ z : aux_sym_384 dep → ℤ, val t (wittDef_21 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (prodDef_70 p dep c K) (f.comp (aeval fun β : aux_sym_384 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  aux_sym_9694 β := by
    refine (iff_of_alg_hom_lem_17 ht).1 ((aux_sym_425 ht f).mono ?_ (h.finsupp_eq_lem_171 β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact i_sup_mem_lem_6 (g.lead h hc a)
  point z := by
    have hR : AuxStruct45 fun u w : aux_sym_384 dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, aux_decl_489 p c D n β (z β.1.1)), (iff_of_alg_hom_lem_17 ht).1 ?_, ?_⟩
    · have := (aux_sym_425 ht f).prod_mem_lem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => aux_decl_489 p c D n β (z β.1.1)) fun β _ => (aux_sym_425 ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.aux_eq_zero_lem_1983 hc β _)
      rwa [Finset.univ_sum_single fun β : aux_sym_384 dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : aux_sym_384 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (prodDef_70 p dep c K z) =
          ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [prodDef_70, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, witt_eq_of_ring_hom_lem_11, wittDef_21, map_intCast, RingHom.coe_coe, aeval_X]
      rw [aux_sym_1515, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.witt_finset_mem_lem hc β (z β.1.1) (hM β)]
      exact (iff_of_alg_hom_lem_17 ht).1 (g.aux_sym_296 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.witt_poly_eq_lem hc β
    refine ⟨f (aux_decl_489 p c D n β ((p : ℤ) ^ β.1.2)), (iff_of_alg_hom_lem_17 ht).1 (h.aux_eq_zero_lem_1983 hc β _), q, hq, ?_⟩
    rw [aux_sym_1515, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.witt_finset_mem_lem hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => witt_eq_lem_27 hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
