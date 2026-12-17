import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace aux_sym_10644
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def aux_sym_2058 (W : ValuationSubring K) : W →+* aux_sym_5292 W := residue W
theorem aux_eq_lem_9865 (h : a ∈ W) : aux_sym_4713 W a = aux_sym_2058 W ⟨a, h⟩ := dif_pos h
theorem aux_eq_lem_2952 (a : W) : aux_sym_4713 W a = aux_sym_2058 W a := dif_pos a.2
theorem aux_eq_zero_lem_2051 (h : a ∉ W) : aux_sym_4713 W a = 0 := dif_neg h
theorem aux_lem_12473 : aux_sym_4713 W 0 = 0 := (aux_eq_lem_2952 0).trans (map_zero _)
theorem aux_eq_lem_8509 : aux_sym_4713 W 1 = 1 := (aux_eq_lem_2952 1).trans (map_one _)
theorem aux_eq_lem_9732 (h : a ∈ W) (k : b ∈ W) : aux_sym_4713 W (a + b) = aux_sym_4713 W a + aux_sym_4713 W b :=
  (aux_eq_lem_2952 ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, aux_eq_lem_9865 h, aux_eq_lem_9865 k])
theorem aux_eq_lem_5745 (h : a ∈ W) (k : b ∈ W) : aux_sym_4713 W (a - b) = aux_sym_4713 W a - aux_sym_4713 W b :=
  (aux_eq_lem_2952 ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, aux_eq_lem_9865 h, aux_eq_lem_9865 k])
theorem aux_eq_lem_8291 (h : a ∈ W) (k : b ∈ W) : aux_sym_4713 W (a * b) = aux_sym_4713 W a * aux_sym_4713 W b :=
  (aux_eq_lem_2952 ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, aux_eq_lem_9865 h, aux_eq_lem_9865 k])
theorem aux_eq_lem_10324 (h : a ∈ W) (n : ℕ) : aux_sym_4713 W (a ^ n) = aux_sym_4713 W a ^ n := (aux_eq_lem_2952 ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, aux_eq_lem_9865 h])
theorem sum_eq_lem_433 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : aux_sym_4713 W (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_4713 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_lem_12473
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, aux_eq_lem_9732 (h a) (sum_mem fun i _ => h i), ih]
theorem prod_eq_lem_56 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : aux_sym_4713 W (∏ i ∈ s, f i) = ∏ i ∈ s, aux_sym_4713 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_eq_lem_8509
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, aux_eq_lem_8291 (h a) (prod_mem fun i _ => h i), ih]
theorem aux_lem_27184 (x : aux_sym_5292 W) : ∃ a ∈ W, aux_sym_4713 W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (aux_eq_lem_2952 a).trans e⟩
theorem aux_iff_lem_892 (h : a ∈ W) : aux_sym_4713 W a = 0 ↔ W.valuation a < 1 := by
  rw [aux_eq_lem_9865 h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem aux_iff_lem_1374 (h : a ∈ W) : aux_sym_4713 W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (aux_iff_lem_892 h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem aux_eq_lem_12961 (a : K) : aux_sym_4713 W a⁻¹ = (aux_sym_4713 W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, aux_lem_12473]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← aux_eq_lem_8291 k h, inv_mul_cancel₀ z, aux_eq_lem_8509])
  · rw [aux_eq_zero_lem_2051 k, (aux_iff_lem_1374 h).2 (.inr k), inv_zero]
  · rw [aux_eq_zero_lem_2051 h, (aux_iff_lem_1374 k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem aux_sym_3853 {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (aux_sym_5292 W) p] : PerfectField (aux_sym_5292 W) := by
  let := ZMod.algebra (aux_sym_5292 W) p
  have : Algebra.IsAlgebraic (ZMod p) (aux_sym_5292 W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := aux_lem_27184 x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, aux_eq_lem_9865 h, RingHom.ext_int (RingHom.comp _ _) ((aux_sym_2058 W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem exists_of_ring_hom_comap_lem {α : K →+* K'} (e : W'.comap α = W) : ∃ β, aux_sym_1872 W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((aux_sym_2058 W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (aux_eq_lem_9865 (W := W') (a := α a) a.2).symm.trans ((aux_iff_lem_1374 (W := W') (a := α a) a.2).2 (((aux_iff_lem_1374 a.2).1 ((aux_eq_lem_2952 a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [aux_eq_lem_9865 h, aux_eq_lem_9865 (show α a ∈ W' from h)]; rfl
  · rw [aux_eq_zero_lem_2051 h, aux_eq_zero_lem_2051 (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : aux_sym_9773 W W'] {g : K'} {U : Submodule K K'}
theorem alg_hom_iff_lem_34 : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.aux_sym_2756.1]; rfl
theorem alg_hom_eq_lem_114 (a : K) : aux_sym_4713 W' (algebraMap K K' a) = algebraMap (aux_sym_5292 W) (aux_sym_5292 W') (aux_sym_4713 W a) := (o.aux_sym_2756.2 a).symm
theorem aux_lem_8408 (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (alg_hom_iff_lem_34.2 h) k
theorem aux_eq_lem_14947 (h : a ∈ W) (k : g ∈ W') : aux_sym_4713 W' (a • g) = aux_sym_4713 W a • aux_sym_4713 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, aux_eq_lem_8291 (alg_hom_iff_lem_34.2 h) k, alg_hom_eq_lem_114 (W := W)]
theorem aux_iff_lem_1205 {x : aux_sym_5292 W'} : x ∈ aux_sym_2528 W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ aux_sym_4713 W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, aux_lem_12473.trans (aux_eq_zero_lem_2051 k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, aux_lem_12473⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, aux_eq_lem_9732 c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := aux_lem_27184 c
    exact ⟨_, U.smul_mem t a, aux_lem_8408 d b, aux_eq_lem_14947 d b⟩
variable {ι : Type} {f : ι → K'}
theorem sum_eq_of_finset_lem_69 (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ aux_sym_4713 W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, aux_sym_4713 W (c i) • aux_sym_4713 W' (f i) :=
  ⟨sum_mem fun i _ => aux_lem_8408 (k i) (h i), (sum_eq_lem_433 s fun i => aux_lem_8408 (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => aux_eq_lem_14947 (k i) (h i))⟩
theorem aux_sym_1319 [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ aux_sym_4713 W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have aux_sym_3336 : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, aux_sym_3336, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((sum_eq_of_finset_lem_69 _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ aux_sym_3336, aux_eq_lem_8509] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (aux_sym_4713 W' (∑ i, c i • f i) = 0 → ∀ i, aux_sym_4713 W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((sum_eq_of_finset_lem_69 _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, aux_sym_3336, a, b⟩ := aux_sym_1319 h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [aux_eq_lem_14947 ((W.mem_or_inv_mem _).resolve_left n) k, aux_eq_lem_12961, aux_eq_zero_lem_2051 n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ aux_sym_3336 (c i) ▸ mul_mem this (a i)
theorem le_of_lin_indep_lem_2 [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ f)) :
    aux_sym_2528 W W' (span K (Set.range f)) ≤ span _ (Set.range (aux_sym_4713 W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := aux_iff_lem_1205.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(sum_eq_of_finset_lem_69 _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem aux_sym_5818 (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    aux_sym_4713 W' g ∈ adjoin (aux_sym_5292 W) (Set.range (aux_sym_4713 W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ aux_sym_4713 W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => aux_sym_4713 W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (prod_eq_lem_56 _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => aux_eq_lem_10324 (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', aux_sym_4713 W' u ≠ 0 ∧ aux_sym_4713 W' u ∈ adjoin (aux_sym_5292 W) (Set.range (aux_sym_4713 W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, aux_eq_lem_8509 (W := W') ▸ one_ne_zero, aux_eq_lem_8509 (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, aux_sym_3336, a, b⟩ := aux_sym_1319 (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (aux_sym_5292 W)).linearIndependent.map' (MvPolynomial.aeval (aux_sym_4713 W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := sum_eq_of_finset_lem_69 Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ aux_sym_3336, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, aux_sym_8753, aux_sym_10939, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : aux_sym_4713 W' u ≠ 0) => not_or.1 (mt (aux_iff_lem_1374 a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [aux_eq_lem_8291 n (mul_mem u1 (not_not.1 (i v1 v2).2)), aux_eq_lem_8291 u1 (not_not.1 (i v1 v2).2), aux_eq_lem_12961, alg_hom_eq_lem_114 (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem aux_sym_10939 (inv_mem v3))
  · rw [aux_eq_zero_lem_2051 fun z => n (by
      have := (i u1 aux_sym_8753).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 aux_sym_8753).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem aux_sym_425 (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance aux_lem_17346 : aux_sym_7723 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem of_intermediate_field_lem_10 {K : Type} [Field K] [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : aux_sym_7723 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (aux_sym_7723.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem aux_decl_210 (K : Type) [Field K] [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := aux_sym_7723.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 aux_sym_7723.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem aux_decl_50 : ∀ᶠ p in aux_sym_8188, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : aux_sym_7879 𝕜} (r : aux_sym_22 W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] [Algebra 𝕜 K'] [aux_sym_7723 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem aux_sym_7136 : ∀ᶠ p in aux_sym_8188, Nonempty (aux_sym_9773 (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := exists_of_ring_hom_comap_lem e; ⟨β, h⟩
theorem aux_sym_1312 {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in aux_sym_8188, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem aux_sym_6144 : ∀ᶠ p in aux_sym_8188, CharP (aux_sym_5292 (W K p)) p ∧ PerfectField (aux_sym_5292 (W 𝕜 p)) := by
  filter_upwards [aux_decl_50, r.aux_sym_6144, aux_sym_7136 r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : aux_sym_5292 (W 𝕜 p)) = 0 := (map_natCast (aux_sym_2058 _) p).symm.trans ((aux_eq_lem_2952 _).symm.trans ((aux_iff_lem_892 (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), aux_sym_3853 (p := p)⟩
theorem eventually_eq_lem_42 {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (span K s) = span _ (aux_sym_4713 _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [aux_sym_1312 r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((le_of_lin_indep_lem_2 m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem aux_decl_76 {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_4713 (W K' p) a ∈ adjoin (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (alg_hom_eq_lem_114 (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [aux_eq_lem_9732 c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [aux_eq_lem_12961]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [aux_eq_lem_8291 c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in aux_sym_8188, ∀ F : Subfield (aux_sym_5292 (W K' p)), (∀ i, aux_sym_4713 _ (f i) ∈ F) →
    (∀ c, aux_sym_4713 _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := aux_decl_210 (𝕜 := 𝕜) K'
  have := of_intermediate_field_lem_10 (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [aux_sym_7136 r 𝕜 K', aux_sym_7136 r (adjoin 𝕜 (Set.range z)) K', aux_sym_1312 r z, aux_sym_1312 r b, r.aux_sym_5818 K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := aux_lem_27184 x
  rw [← b.sum_repr x] at k ⊢
  rw [(sum_eq_of_finset_lem_69 _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← alg_hom_eq_lem_114]
  refine mul_mem ((adjoin_le_iff (S := Set.range (aux_sym_4713 (W K' p) ∘ z)) (T := F.toIntermediateField fun c : aux_sym_5292 (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (aux_sym_5818 m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := aux_lem_27184 c
  exact (o.aux_sym_2756.2 c).symm ▸ h' c
theorem aux_sym_378 {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in aux_sym_8188, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (aux_sym_4713 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ aux_sym_4713 (W K' p) g' = aux_sym_4713 _ g)) ∧ (aux_sym_4713 (W K' p) g = 0 → aux_sym_4713 (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := aux_sym_425 (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := aux_sym_425 h
  filter_upwards [aux_sym_7136 r K K', aux_sym_1312 r a, aux_sym_1312 r (T ∘ a), aux_sym_1312 r b, aux_sym_1312 r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := sum_eq_of_finset_lem_69 Finset.univ aux_sym_1112 t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co aux_sym_9946 i' (q' ▸ t'.1)
  have s' := sum_eq_of_finset_lem_69 Finset.univ aux_sym_3185 s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [aux_eq_lem_5745 v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem aux_le_lem_8866 {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) U ≤ aux_sym_2528 _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := aux_sym_425 h
  filter_upwards [aux_sym_1312 r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (le_of_lin_indep_lem_2 m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end aux_sym_10644
open aux_sym_10644

theorem aux_sym_6199 : auxDef_10206 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(aux_sym_7136 r K K').and (aux_sym_6144 r), fun _ _ _ _ => aux_iff_lem_1205, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (aux_sym_378 r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [eventually_eq_lem_42 (K := K) r h, k, eventually_all.2 fun i => aux_decl_76 r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.aux_sym_2756.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [eventually_eq_lem_42 (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := aux_le_lem_8866 r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, eventually_eq_lem_42 (K := K) r a, eventually_eq_lem_42 (K := K) r b, eventually_eq_lem_42 (K := K) r (a.mul b), eventually_eq_lem_42 (K := K) r (a.union b),
    aux_sym_1312 r ((↑) : s → K'), aux_sym_1312 r ((↑) : t → K')] with p k e1 e2 aux_sym_7858 aux_sym_755 m m' o
  refine ⟨?_, by rw [← span_union, aux_sym_755, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, aux_sym_7858, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => aux_eq_lem_8291 (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem aux_sym_23 : AuxNs4361 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, aux_sym_378 r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), aux_sym_378 r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, aux_sym_9368⟩ := a C k j n i v g h
  obtain ⟨y, aux_sym_2778, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, aux_lem_12473.trans z.symm⟩
  have aux_sym_9616 : x ∈ W L p := by_contra fun w => z (aux_sym_9368.symm.trans (aux_eq_zero_lem_2051 w))
  have h_step_28263 : y ∈ W L p := by_contra fun w => z (y2.symm.trans (aux_eq_zero_lem_2051 w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right aux_sym_2778)) (sub_mem aux_sym_9616 h_step_28263)).2 (by rw [aux_eq_lem_5745 aux_sym_9616 h_step_28263, aux_sym_9368, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 aux_sym_2778)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := (d x x1 aux_sym_9616).1.2 this
  exact ⟨w, ⟨aux_sym_3055, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ aux_sym_2416).trans (map_zero _)))⟩, aux_sym_9490.trans aux_sym_9368⟩

end
end AuxNs5267.aux_sym_9203
