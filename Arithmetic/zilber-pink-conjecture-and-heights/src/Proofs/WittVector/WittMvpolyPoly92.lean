module
public import Proofs.WittVector.WittMvpolyPrimeDefs2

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
    (aux_sym_1515 : ∀ y : aux_sym_3628 p (aux_sym_384 dep) K,
      f (ev A (auxDef_1572 dep) (aux_sym_3628.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, aux_sym_788 p (aux_sym_425 ht f) D n ∧ (∀ β : aux_sym_384 dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : aux_sym_384 dep → ℤ, val t (wittDef_21 p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := aux_eq_zero_lem_915 (p := p) K (A := A)
  obtain ⟨M, hM, aux_sym_4786⟩ := aux_sym_385 (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := AuxNs1793.aux_lem_7490 hc K hT (D + M) fun I β h =>
    aux_sym_4786 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (aux_sym_425 ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : aux_sym_2433 p K t _ ≤ ⊥) ((iff_of_alg_hom_lem_17 ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact h_step_26491 I β hI
  · rw [← aux_sym_1515, show aux_sym_3628.map (algebraMap K A) (wittDef_21 p K z) = wittDef_21 p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, witt_eq_lem_11 hp]
    rfl
omit [CharP K p] in
theorem i_sup_mem_lem_6 {ht : AuxNs5071 p K t} {S : aux_sym_87 dep → Prop} {x : A}
    (hx : x ∈ ((aux_sym_425 ht f).aux_sym_254 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, submoduleDef_61 p K D t s := by
  refine (Submodule.span_le.2 ?_ : aux_sym_2433 p K t _ ≤ _) ((iff_of_alg_hom_lem_17 ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => submoduleDef_61 p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem aeval_of_witt_finset_lem (hc : WittStruct2 p c) {ht : AuxNs5071 p K t} {n : aux_sym_384 dep → ℕ → A}
    (h : aux_sym_788 p (aux_sym_425 ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : AuxNs4472 p c (aux_sym_425 ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : aux_sym_384 dep, D + β.1.2 + 1 ≤ M)
    (aux_sym_1515 : ∀ z : aux_sym_384 dep → ℤ, val t (wittDef_21 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (prodDef_70 p dep c K) (f.comp (aeval fun β : aux_sym_384 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (iff_of_alg_hom_lem_17 ht).1 ((aux_sym_425 ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.finsupp_eq_lem_171 β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact i_sup_mem_lem_6 (g.lead h hc a)
  · refine ⟨f (∏ β, aux_decl_489 p c D n β (z β.1.1)), (iff_of_alg_hom_lem_17 ht).1 ((aux_sym_425 ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((aux_sym_425 ht f).prod_mem_lem (R := fun a w : aux_sym_384 dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (aux_sym_425 ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.aux_eq_zero_lem_1983 hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, prodDef_70, map_prod, aux_sym_1515, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.witt_finset_mem_lem hc β (z β.1.1) (hM β), ← map_sub]
    convert (iff_of_alg_hom_lem_17 ht).1 (g.aux_sym_296 h hc z) using 5
    exact (witt_eq_of_ring_hom_lem_11 c _ (aeval (R := K) fun β : aux_sym_384 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [wittDef_21])
  · obtain ⟨q, aux_sym_2439, hq⟩ := h.witt_poly_eq_lem hc β
    refine ⟨f (aux_decl_489 p c D n β ((p : ℤ) ^ β.1.2)), (iff_of_alg_hom_lem_17 ht).1 (h.aux_eq_zero_lem_1983 hc β _), q, aux_sym_2439, ?_⟩
    rw [aux_sym_1515, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.witt_finset_mem_lem hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
