import Proofs.Galois.GaloisIntermediateFieldValuationExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.aux_sym_9015
open MvPolynomial IntermediateField AuxNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} {a b : Ω}

theorem aux_iff_lem_1021 (O : ValuationSubring Ω) (hb : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hb))]
theorem comap_lem_5 {E : Type} [Field E] (f : E →+* Ω) (a b : E) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases h : b = 0
  · simp [h]
  · rw [aux_iff_lem_1021 _ h, aux_iff_lem_1021 _ ((map_ne_zero f).2 h), ValuationSubring.mem_comap, map_div₀]
theorem comap_iff_of_ring_hom_lem_22 {E : Type} [Field E] (f : E →+* Ω) (a : E) : (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  have := comap_lem_5 (O := O) f 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]
theorem aux_sym_8037 (hO : Over k O) {y : ι → Ω} (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem aeval_eq_of_mvpoly_lem_4 {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : ι → E) (P : MvPolynomial ι k) :
    aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply (f := y) φ P).symm
theorem aux_lem_29514 {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : ι → E) : aux_sym_407 k (φ ∘ y) = aux_sym_407 k y := by
  ext P
  show aeval _ P = 0 ↔ aeval _ P = 0
  rw [aeval_eq_of_mvpoly_lem_4, map_eq_zero]
theorem ring_hom_comap_iff_of_mvpoly_lem {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : ι → E) (D : Ideal (MvPolynomial ι k)) :
    auxDef_1495 (O.comap (φ : E →+* Ω)) y D ↔ auxDef_1495 O (φ ∘ y) D := by
  refine and_congr (forall_congr' fun c => ?_) (and_congr Iff.rfl (forall_congr' fun P => ?_))
  · show φ (algebraMap k E c) ∈ O ↔ _
    rw [φ.commutes]
  · rw [comap_iff_of_ring_hom_lem_22, aeval_eq_of_mvpoly_lem_4]; rfl
theorem eq_of_alg_hom_lem_51 (S : AuxStruct217 k) {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) (l : ℕ) :
    S.aux_sym_387^[l] (φ ∘ y) = φ ∘ S.aux_sym_387^[l] y :=
  (Function.Semiconj.iterate_right (f := fun y : S.ι → E => φ ∘ y) (ga := S.aux_sym_387) (gb := S.aux_sym_387)
    (fun y => funext fun i => (aeval_eq_of_mvpoly_lem_4 φ y (S.F i)).symm) l y).symm
theorem of_ideal_lem_71 (S : AuxStruct217 k) {y : S.ι → Ω} {P : Ideal S.R} (h : auxDef_1495 O y P) (i : ℕ) :
    auxDef_1495 O (S.aux_sym_387^[i] y) (S.push^[i] P) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun j => aux_sym_8037 ih.1 ih.2.1 _, fun Q => (ih.2.2 (bind₁ S.F Q)).trans ?_⟩
    rw [aeval_bind₁]
    rfl
theorem aux_lem_6805 (S : AuxStruct217 k) (l : ℕ) : ∃ G : S.ι → S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.aux_sym_387^[l] y := by
  induction l with
  | zero => exact ⟨X, fun Ω _ _ y => by funext i; rw [aeval_X, Function.iterate_zero_apply]⟩
  | succ l ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ S.F (G i), fun Ω _ _ y => ?_⟩
    rw [Function.iterate_succ_apply, ← hG Ω (S.aux_sym_387 y)]
    funext i
    rw [aeval_bind₁]
    rfl
def aux_decl_44 (k : Type) [Field k] [Algebra k Ω] (y : ι → Ω) (i : ι) : adjoin k (Set.range y) := ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩
theorem aux_eq_lem_132 (y : ι → Ω) : adjoin k (Set.range (aux_decl_44 k y)) = ⊤ := by
  apply map_injective (adjoin k (Set.range y)).val
  rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl
theorem aux_eq_lem_2370 (y : ι → Ω) : aux_sym_407 k (aux_decl_44 k y) = aux_sym_407 k y := (aux_lem_29514 (adjoin k (Set.range y)).val (aux_decl_44 k y)).symm
theorem aux_eq_lem_6709 {E : Type} [Field E] [Algebra k E] (φ φ' : E →ₐ[k] Ω) {y : ι → E} (hy : φ ∘ y = φ' ∘ y) :
    ∀ x ∈ adjoin k (Set.range y), φ x = φ' x := fun x hx => by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff k y x).1 hx
  rw [map_div₀, map_div₀, ← aeval_eq_of_mvpoly_lem_4, ← aeval_eq_of_mvpoly_lem_4, ← aeval_eq_of_mvpoly_lem_4, ← aeval_eq_of_mvpoly_lem_4, hy]
theorem mvpoly_aeval_eq_lem_35 {y : ι → Ω} (hn : IsIntegrallyClosed (MvPolynomial ι k ⧸ aux_sym_407 k y)) (ht : adjoin k (Set.range y) = ⊤)
    (h : IsIntegral (Algebra.adjoin k (Set.range y)) a) : ∃ P : MvPolynomial ι k, aeval y P = a := by
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range y)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact hn.of_equiv (Ideal.quotientKerEquivRange (aeval y : MvPolynomial ι k →ₐ[k] Ω)).toRingEquiv
  have : IsFractionRing (Algebra.adjoin k (Set.range y)) Ω := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 (ht.ge (mem_top (x := z)))
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, e⟩
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact (Algebra.adjoin_range_eq_range_aeval k y).le r.2
theorem aux_iff_lem_1606 (v : aux_sym_9762 k Ω) : (aux_sym_8634 v).valuation a < 1 ↔ v.val a < 1 :=
  (v.val.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
theorem mvpoly_aeval_iff_of_ideal_lem [Fintype ι] {y : ι → Ω} (hn : IsIntegrallyClosed (MvPolynomial ι k ⧸ aux_sym_407 k y))
    (ht : adjoin k (Set.range y) = ⊤) {D : Ideal (MvPolynomial ι k)} (h : auxDef_1495 O y D)
    (hD : Algebra.trdeg k (MvPolynomial ι k ⧸ D) + 1 = Algebra.trdeg k Ω) :
    (∃ w : aux_sym_9762 k Ω, aux_sym_8634 w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : MvPolynomial ι k, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  have : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    rw [ht]; exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; exact one_pos)
  obtain ⟨w, rfl, hw⟩ := eq_of_mvpoly_ideal_lem_16 y O D h hD
  refine ⟨⟨w, rfl⟩, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_eq_lem_3036 y hw (w.aux_iff_lem_68.2 ha)
    obtain ⟨Q, rfl⟩ := mvpoly_aeval_eq_lem_35 hn ht s2
    obtain ⟨P, hP⟩ := mvpoly_aeval_eq_lem_35 hn ht aux_sym_7098
    refine ⟨P, Q, fun e => ((aux_iff_lem_1606 w).1 ((h.2.2 Q).1 e)).ne s1, ?_⟩
    rw [hP, mul_div_cancel_left₀ _ fun e => by simp [e] at s1]
  · rintro ⟨P, Q, hQ, rfl⟩
    have h1 := not_lt.1 (mt (h.2.2 Q).2 hQ)
    exact (aux_iff_lem_1021 _ fun e => by simp [e] at h1).1
      ((((aux_sym_8634 w).valuation_le_one_iff _).2 (aux_sym_8037 h.1 h.2.1 P)).trans h1)
theorem aux_eq_lem_13729 {α β : Type} {X : Set α} {Y : Set β} (hX : X.Finite) (hY : Y.Finite) (π : α → β) (h : Set.MapsTo π X Y)
    (e : ℕ) (he : ∀ b ∈ Y, {a | a ∈ X ∧ π a = b}.ncard = e) : X.ncard = e * Y.ncard := by
  classical
  lift X to Finset α using hX
  lift Y to Finset β using hY
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise h, mul_comm]
  refine Finset.sum_const_nat fun b hb => ?_
  rw [← he b hb, ← Set.ncard_coe_finset, Finset.coe_filter]
  rfl
structure AuxNs3959 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) {K : Type} [Field K] [Algebra k K]
    (r : Ω → K) : Prop where
  add : ∀ a ∈ O, ∀ b ∈ O, r (a + b) = r a + r b
  mul : ∀ a ∈ O, ∀ b ∈ O, r (a * b) = r a * r b
  const : ∀ c, r (algebraMap k Ω c) = algebraMap k K c
  zero : ∀ a ∈ O, r a = 0 ↔ O.valuation a < 1
theorem of_ring_hom_alg_hom_lem_35 {K : Type} [Field K] [Algebra k K] (hO : Over k O) (ρ : O →+* K)
    (h2 : ∀ c, ρ ⟨_, hO c⟩ = algebraMap k K c) (h3 : ∀ a : O, ρ a = 0 ↔ O.valuation a < 1) {r : Ω → K}
    (hr : ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩) : AuxNs3959 k O r where
  add a ha b hb := by rw [hr a ha, hr b hb, hr _ (add_mem ha hb), ← map_add]; rfl
  mul a ha b hb := by rw [hr a ha, hr b hb, hr _ (mul_mem ha hb), ← map_mul]; rfl
  const c := (hr _ (hO c)).trans (h2 c)
  zero a ha := by rw [hr a ha]; exact h3 ⟨a, ha⟩
theorem aux_eq_lem_833 (w : aux_sym_9762 k Ω) (b : AuxNs451 w) : ∃ a ∈ aux_sym_8634 w, aux_sym_27 w a = b := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
  exact ⟨a, a.2, dite_eq_left a.2⟩
theorem aux_lem_20377 (w : aux_sym_9762 k Ω) : AuxNs3959 k (aux_sym_8634 w) (aux_sym_27 w) :=
  of_ring_hom_alg_hom_lem_35 (aux_sym_5914 w) (IsLocalRing.residue (aux_sym_8634 w)) (fun _ => rfl)
    (fun a => (IsLocalRing.residue_eq_zero_iff a).trans ((aux_sym_8634 w).valuation_lt_one_iff a)) fun _ ha => dite_eq_left ha
variable {K : Type} [Field K] [Algebra k K] {r : Ω → K}
theorem AuxNs3959.aeval (h : AuxNs3959 k O r) (hO : Over k O) {y : ι → Ω} (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) :
    aeval (r ∘ y) P = r (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, h.const]
  | add p q hp hq => rw [map_add, map_add, h.add _ (aux_sym_8037 hO hy p) _ (aux_sym_8037 hO hy q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, h.mul _ (aux_sym_8037 hO hy p) _ (hy i), hp]; rfl
theorem AuxNs3959.aux_iff_lem_34 (h : AuxNs3959 k O r) (ha : a ∈ O) (hb : b ∈ O) : r a = r b ↔ O.valuation (a - b) < 1 := by
  have := h.add _ (sub_mem ha hb) _ hb
  rw [sub_add_cancel] at this
  rw [← h.zero _ (sub_mem ha hb), this, add_eq_right]
theorem AuxNs3959.aux_sym_2728 (h : AuxNs3959 k O r) (hO : Over k O) {y : ι → Ω} (hy : ∀ i, y i ∈ O) : auxDef_1495 O y (aux_sym_407 k (r ∘ y)) :=
  ⟨hO, hy, fun P => by rw [← h.zero _ (aux_sym_8037 hO hy P), ← h.aeval hO hy]; rfl⟩
theorem AuxNs3959.aux_eq_lem_12931 (h : AuxNs3959 k O r) {y : ι → Ω} {D : Ideal (MvPolynomial ι k)} (hc : auxDef_1495 O y D) : aux_sym_407 k (r ∘ y) = D :=
  Ideal.ext fun P => ((h.aux_sym_2728 hc.1 hc.2.1).2.2 P).trans (hc.2.2 P).symm
theorem AuxNs3959.aux_sym_387 (h : AuxNs3959 k O r) (hO : Over k O) (S : AuxStruct217 k) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (l : ℕ) :
    S.aux_sym_387^[l] (r ∘ y) = r ∘ S.aux_sym_387^[l] y ∧ ∀ i, S.aux_sym_387^[l] y i ∈ O := by
  obtain ⟨G, hG⟩ := aux_lem_6805 S l
  rw [← hG, ← hG]
  exact ⟨funext fun i => h.aeval hO hy _, fun i => aux_sym_8037 hO hy _⟩
theorem AuxNs3959.top (h : AuxNs3959 k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) {y : ι → Ω} {D : Ideal (MvPolynomial ι k)} (hc : auxDef_1495 O y D)
    (hl : ∀ a, a ∈ O ↔ ∃ P Q : MvPolynomial ι k, Q ∉ D ∧ a = MvPolynomial.aeval y P / MvPolynomial.aeval y Q) :
    adjoin k (Set.range (r ∘ y)) = ⊤ := top_unique fun b _ => by
  obtain ⟨a, ha, rfl⟩ := hs b
  obtain ⟨P, Q, hQ, e⟩ := (hl a).1 ha
  have h1 := aux_sym_8037 hc.1 hc.2.1 Q
  have h2 := mt (hc.2.2 Q).2 hQ
  refine (mem_adjoin_range_iff k _ _).2 ⟨P, Q, ?_⟩
  rw [h.aeval hc.1 hc.2.1, h.aeval hc.1 hc.2.1, eq_div_iff (mt (h.zero _ h1).1 h2), ← h.mul _ ha _ h1, e,
    div_mul_cancel₀ _ fun e => h2 (by simp [e])]

end
end aux_sym_10583.aux_sym_9015
