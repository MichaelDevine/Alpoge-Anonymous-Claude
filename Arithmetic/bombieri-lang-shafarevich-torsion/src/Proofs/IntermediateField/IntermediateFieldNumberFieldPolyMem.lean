import Proofs.Polynomial.PolyMatrixLinearMap
import Proofs.Polynomial.PolyRingHomFinsetDefs
import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe3
import Proofs.NumberField.NumberFieldPlaceMvpolyMem

namespace AuxNs4304.AuxNs2639

open SchemeGaloisNs AuxNs2741 Finset Polynomial IntermediateField Filter

theorem eventually_filter_mem_lem_6 {s : ℕ} {f : Fin (s + 1) → ℤ} (x : aux_sym_5890 f) :
    ∀ᶠ B in atTop, x ∈ finsetSumDef_4 f (finsetDef_325 B) := by
  have one (q : ℚ) : ∀ᶠ B in atTop, q ∈ finsetDef_325 B := by
    filter_upwards [eventually_ge_atTop q.num.natAbs, eventually_ge_atTop q.den] with B a b
    exact aux_mem_lem_2047 (p := q.num) (q := q.den) (by simp) (by simp) (by rw [Int.abs_eq_natAbs]; omega) (by simpa)
  filter_upwards [eventually_all.2 fun i => one (x.1 i 0)] with B h
  exact mem_image.2 ⟨_, Fintype.mem_piFinset.2 h, aux_eq_lem_4250 x⟩

theorem aux_sym_6540 {R L : Type} [CommRing R] [Algebra ℚ R] [Field L] [NumberField L] {m : ℕ}
    (b : Module.Basis (Fin m) ℚ R) {ψ : R →ₐ[ℚ] L} (h : Function.Surjective ψ) (e : m = Module.finrank ℚ L) :
    Function.Bijective ψ :=
  have := Module.Finite.of_basis b
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap)
    (by rwa [Module.finrank_eq_card_basis b, Fintype.card_fin])).2 h, h⟩

theorem alg_hom_eventually_eq_of_number_field_lem (L : Type) [Field L] [NumberField L] [Normal ℚ L] :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (_ : aux_sym_5890 f ≃ₐ[ℚ] L), ∀ᶠ B in atTop, #(aux_decl_108 f B) = s + 1 := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨d, d₀, -, int⟩ := NumberField.exists_nat_le_mulHeight₁ α
  have top : ℚ⟮d * α⟯ = ⊤ := top_unique (hα ▸ adjoin_simple_le_iff.2 (by
    simpa [d₀] using div_mem (mem_adjoin_simple_self ℚ (d * α)) (_root_.natCast_mem _ d)))
  generalize d * α = θ at int top
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).1 top
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (minpoly.natDegree_pos int).ne'
  have aux_sym_10888 : (minpoly ℚ θ).natDegree = s + 1 := by rw [eq, (minpoly.monic int).natDegree_map, hs]
  have zero (r : L) : r ^ (s + 1) = ∑ i : Fin (s + 1), -(minpoly ℤ θ).coeff i • r ^ i.1 ↔ aeval r (minpoly ℚ θ) = 0 := by
    rw [eq, aeval_map_algebraMap, aeval_eq_sum_range, sum_range_succ, (minpoly.monic int).coeff_natDegree, hs,
      one_smul, Finset.sum_range, add_comm (∑ _, _), add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
    simp only [neg_smul]
  obtain ⟨ψ, hψ, -⟩ := alg_hom_eq_lem_17 ((zero θ).2 (minpoly.aeval ℚ θ))
  obtain ⟨b, -⟩ := aux_lem_44 (f := fun i : Fin (s + 1) => -(minpoly ℤ θ).coeff i)
  have aux_sym_625 : Function.Surjective ψ := (AlgHom.range_eq_top ψ).1 (top_unique (by
    rw [← top_toSubalgebra, ← top, adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ)]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨_, hψ⟩)))
  obtain ⟨φ⟩ := Nonempty.intro (AlgEquiv.ofBijective ψ (aux_sym_6540 b aux_sym_625 (aux_sym_10888.symm.trans deg)))
  refine ⟨s, _, φ, ?_⟩
  filter_upwards [eventually_all.2 fun r : (minpoly ℚ θ).rootSet L => eventually_filter_mem_lem_6 (φ.symm r)] with B h
  have mem (x) : x ^ (s + 1) = ∑ i : Fin (s + 1), -(minpoly ℤ θ).coeff i • x ^ i.1 ↔ φ x ∈ (minpoly ℚ θ).rootSet L := by
    rw [(minpoly.monic int.tower_top).mem_rootSet, ← zero, ← φ.injective.eq_iff]
    simp only [map_pow, map_sum, map_zsmul]
  refine Eq.trans ?_ ((card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable ℚ θ) (Normal.splits ‹_› θ)).trans aux_sym_10888)
  rw [← Set.toFinset_card]
  refine card_equiv φ.toEquiv fun x => mem_filter.trans ?_
  rw [mem, Set.mem_toFinset]
  exact and_iff_right_of_imp fun k => by simpa using h ⟨_, k⟩

theorem sum_prod_eq_of_alg_hom_lem_2 {L : Type} [Field L] [Algebra ℚ L] {d : ℕ} {P : Fin (d + 1) → ℤ} (P₀ : P (Fin.last d) ≠ 0)
    (h : ((ofFn (d + 1) fun i => (P i : ℚ)).map (algebraMap ℚ L)).Splits) :
    ∃ r : Fin d → L, ∀ x : L, ∑ i, P i * x ^ i.1 = P (Fin.last d) * ∏ i, (x - r i) := by
  have top : (ofFn (d + 1) fun i => (P i : ℚ)).coeff d = P (Fin.last d) := ofFn_coeff_eq_val_of_lt _ d.lt_succ_self
  have deg : (ofFn (d + 1) fun i => (P i : ℚ)).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (Nat.lt_succ_iff.1 (ofFn_natDegree_lt le_add_self _)) (top ▸ Int.cast_ne_zero.2 P₀)
  obtain ⟨l, hl⟩ := Quot.exists_rep ((ofFn (d + 1) fun i => (P i : ℚ)).map (algebraMap ℚ L)).roots
  obtain rfl : l.length = d := by rw [← deg, ← natDegree_map (algebraMap ℚ L), h.natDegree_eq_card_roots, ← hl]; rfl
  refine ⟨l.get, fun x => ?_⟩
  have := h.eval_eq_prod_roots x
  rw [← hl, leadingCoeff_map, leadingCoeff, deg, top, ofFn_eq_sum_monomial] at this
  simpa [Polynomial.map_sum, eval_finsetSum, ← List.prod_ofFn, List.ofFn_getElem_eq_map] using this

theorem aux_lem_14067 (K : Type) [Field K] [NumberField K] (S : Finset ℚ[X]) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Normal ℚ L) (_ : K →ₐ[ℚ] L),
      ∀ p ∈ S, (p.map (algebraMap ℚ L)).Splits := by
  obtain ⟨pb⟩ := Nonempty.intro (Field.powerBasisOfFiniteOfSeparable ℚ K)
  obtain ⟨q, ne, h₁, h₂⟩ : ∃ q ≠ 0, minpoly ℚ pb.gen ∣ q ∧ ∀ p ∈ S, p ≠ 0 → p ∣ q :=
    ⟨_, mul_ne_zero (minpoly.ne_zero pb.isIntegral_gen) (prod_ne_zero_iff.2 fun p => ne_of_mem_erase), dvd_mul_right _ _,
      fun p hp o => (dvd_prod_of_mem (fun p => p) (mem_erase.2 ⟨o, hp⟩)).mul_left _⟩
  have split {p : ℚ[X]} (h : p ∣ q) : (p.map (algebraMap ℚ q.SplittingField)).Splits :=
    (SplittingField.splits _).of_dvd (Polynomial.map_ne_zero ne) (Polynomial.map_dvd _ h)
  obtain ⟨y, hy⟩ := (split h₁).exists_eval_eq_zero
    (by rw [degree_map]; exact (minpoly.degree_pos pb.isIntegral_gen).ne')
  exact ⟨q.SplittingField, inferInstance, {}, Normal.of_isSplittingField q,
    pb.lift y (by rwa [eval_map_algebraMap] at hy), fun p hp => (eq_or_ne p 0).elim (by rintro rfl; simp)
      fun o => split (h₂ p hp o)⟩

variable {n : ℕ} {K : AuxStruct297} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem aux_lem_15580 (H : ℕ) : ∃ B, ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => finsetSumDef_4 f (finsetDef_325 B), AuxNs55 T H B κ := by
  obtain ⟨L, _, _, _, ι, split⟩ := aux_lem_14067 K ((range (H + 1)).biUnion fun d =>
    (Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H).image fun P => ofFn (d + 1) fun i => (P i : ℚ))
  obtain ⟨s, f, φ, zero⟩ := alg_hom_eventually_eq_of_number_field_lem L
  replace ι := φ.symm.toAlgHom.comp ι
  have := φ.toEquiv.nontrivial
  have all : ∀ᶠ B in atTop, ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H,
      P (Fin.last d) ≠ 0 → ∃ r ∈ Fintype.piFinset fun _ : Fin d => finsetSumDef_4 f (finsetDef_325 B), ∀ j ∈ range (d + 1),
        ((∑ i, P i * j ^ i.1 : ℤ) : aux_sym_5890 f) = P (Fin.last d) * ∏ i, (j - r i) :=
    (eventually_all_finset _).2 fun d hd => (eventually_all_finset _).2 fun P hP => eventually_all.2 fun P₀ => by
      obtain ⟨r, hr⟩ := sum_prod_eq_of_alg_hom_lem_2 P₀ (split _ (mem_biUnion.2 ⟨d, hd, mem_image_of_mem _ hP⟩))
      filter_upwards [eventually_all.2 fun i => eventually_filter_mem_lem_6 (φ.symm (r i))] with B h
      exact ⟨_, Fintype.mem_piFinset.2 h, fun j _ => φ.injective (by simpa [map_intCast φ] using hr j)⟩
  obtain ⟨B, h₁, h₂, h₃, h₄, h₅⟩ := ((eventually_gt_atTop s).and ((eventually_all.2 fun i =>
    eventually_ge_atTop (f i).natAbs).and ((eventually_all.2 fun i => eventually_filter_mem_lem_6 (ι (β i))).and
      (zero.and all)))).exists
  refine ⟨B, s, mem_range.2 h₁, f, Fintype.mem_piFinset.2 fun i => mem_Icc.2 (by have := h₂ i; omega), _,
    Fintype.mem_piFinset.2 h₃, fun x _ => or_iff_not_imp_left.2 fun x₀ => ?_, h₄,
    ⟨β.index_nonempty.elim fun i => ⟨i, (map_ne_zero ι).2 (β.ne_zero i)⟩, fun i j => by
      rw [← map_mul, table, map_sum]
      simp only [map_zsmul]⟩, h₅⟩
  have : x * φ.symm (φ x)⁻¹ = 1 := φ.injective (by simp [x₀])
  exact Matrix.det_ne_zero_of_right_inverse (congrArg Subtype.val this)

theorem mem_of_sum_lem {H : ℕ} {v : Fin n → ℚ} (h : AuxNs6547 H (∑ i, v i • β i : K)) :
    v ∈ box T ((H + 1) ^ (3 * n)) := by
  obtain ⟨P, P₀, -, size, zero⟩ := h
  obtain ⟨d, d₀, le, int, conj⟩ := aux_sym_9224.AuxNs3433.ring_hom_complex_ne_zero_of_poly_lem_2 (z := ∑ i, v i • β i) P₀ size
    ((algebraMap K aux_sym_4014).injective (((aeval_algebraMap_apply aux_sym_4014 _ P).symm.trans zero).trans (map_zero _).symm))
  refine aux_lem_582 table ((aux_sym_9224.finrank_le_of_ring_hom_complex_lem d₀ (by exact_mod_cast H.succ_pos) (by exact_mod_cast le.trans H.le_succ)
    int conj).trans_eq ?_)
  rw [Module.finrank_eq_card_basis β, Fintype.card_fin, Nat.cast_pow]

end AuxNs4304.AuxNs2639
