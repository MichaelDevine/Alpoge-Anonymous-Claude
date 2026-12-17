import Proofs.Norm.ComplexNormComputable
import Proofs.Galois.GaloisPolyAlgHomEq
import Proofs.Polynomial.PolyRingHomAlgHomExists

namespace aux_sym_9224

open Complex aux_sym_9224.aux_sym_7783 aux_sym_9224.AuxNs3469 Polynomial Filter Topology

def AuxNs5312 (u : aux_sym_4014) (ρ : ℂ) (n : ℕ) : Prop :=
  ∃ f : List ℤ, (∃ a ∈ f, a ≠ 0) ∧
    (∀ y : aux_sym_4014, ev (f.map fun a : ℤ => (a : aux_sym_4014)) y = 0 → ∃ g : RingAut aux_sym_4014, g u = y) ∧
    ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ < ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖

theorem complex_finset_eq_of_list_lem (f : List ℤ) (ρ : ℂ) :
    aeval ρ (AuxNs3469.aux_sym_5331 f) = ∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i := by
  simp [AuxNs3469.aux_sym_5331, aeval_monomial]

theorem aeval_eq_of_poly_ring_hom_lem_5 (e : aux_sym_4014 →+* ℂ) (g : ℤ[X]) (z : aux_sym_4014) : e (aeval z g) = aeval (e z) g := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem aeval_eq_zero_of_poly_ring_hom_lem (e : aux_sym_4014 →+* ℂ) {g : ℤ[X]} (h0 : g ≠ 0) {w : ℂ} (h : aeval w g = 0) :
    ∃ z : aux_sym_4014, aeval z g = 0 ∧ e z = w := by
  have h1 : g.map (algebraMap ℤ aux_sym_4014) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ aux_sym_4014).injective_int).2 h0
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (algebraMap ℤ aux_sym_4014))).mem_range_of_isRoot h1
    (i := e) (x := w) (by
      rw [IsRoot, Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), eval_map,
        ← aeval_def, h])
  exact ⟨z, e.injective (by rw [aeval_eq_of_poly_ring_hom_lem_5, hz, h, map_zero]), hz⟩

theorem ring_hom_complex_nonempty_lem_5 : Nonempty (aux_sym_4014 →+* ℂ) :=
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom⟩

theorem eq_of_ring_hom_complex_lem_45 (e e' : aux_sym_4014 →+* ℂ) : ∃ σ : RingAut aux_sym_4014, ∀ z, e' z = e (σ z) := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  let _ : Algebra aux_sym_4014 ℂ := e.toAlgebra
  have : IsScalarTower ℚ aux_sym_4014 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : aux_sym_4014 →ₐ[ℚ] ℂ := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' aux_sym_4014).toRingEquiv, fun z => (φ.restrictNormal_commutes aux_sym_4014 z).symm⟩

theorem AuxNs5312.sound {u : aux_sym_4014} {ρ : ℂ} {n : ℕ} (h : AuxNs5312 u ρ n) :
    ∃ e : aux_sym_4014 →+* ℂ, ‖e u - ρ‖ < 1 / 2 ^ n := by
  obtain ⟨f, h0, h1, h2⟩ := h
  obtain ⟨e⟩ := ring_hom_complex_nonempty_lem_5
  by_contra hc
  push Not at hc
  have aux_sym_6713 := aux_lem_23658.2 h0
  have g1 : (AuxNs3469.aux_sym_5331 f).map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 aux_sym_6713
  rw [← complex_finset_eq_of_list_lem, ← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int] at h2
  have a1 : (1 : ℝ) ≤ ‖algebraMap ℤ ℂ (AuxNs3469.aux_sym_5331 f).leadingCoeff‖ := by
    rw [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 aux_sym_6713)
  have a2 : ∀ s : Multiset ℂ, (∀ w ∈ s, 1 / 2 ^ n ≤ ‖ρ - w‖) →
      (1 / 2 ^ n : ℝ) ^ s.card ≤ ‖(s.map (ρ - ·)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs w (by simp)) (ih fun x hx => hs x (by simp [hx])) (by positivity)
        (norm_nonneg _)
  have a3 := a2 ((AuxNs3469.aux_sym_5331 f).map (algebraMap ℤ ℂ)).roots fun w hw => by
    have := (mem_roots g1).1 hw
    rw [IsRoot, eval_map_algebraMap] at this
    obtain ⟨y, aux_sym_2778, y2⟩ := aeval_eq_zero_of_poly_ring_hom_lem e aux_sym_6713 this
    obtain ⟨σ, hσ⟩ := h1 y ((aeval_lem_42 f y).symm.trans aux_sym_2778)
    have := hc (e.comp (σ : aux_sym_4014 →+* aux_sym_4014))
    rw [norm_sub_rev, ← y2, ← hσ]
    exact this
  have aux_sym_6438 : ((AuxNs3469.aux_sym_5331 f).map (algebraMap ℤ ℂ)).roots.card ≤ f.length :=
    (card_roots' _).trans (natDegree_map_le.trans ((poly_le_of_list_lem f).trans (by omega)))
  have aux_sym_6135 : (1 / 2 ^ n : ℝ) ^ f.length ≤ (1 / 2 ^ n : ℝ) ^ _ :=
    pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) aux_sym_6438
  have aux_sym_1912 : ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ = (1 / 2 ^ n : ℝ) ^ f.length := by simp
  rw [aux_sym_1912] at h2
  nlinarith [norm_nonneg (Multiset.map (ρ - ·) ((AuxNs3469.aux_sym_5331 f).map (algebraMap ℤ ℂ)).roots).prod]

theorem AuxNs5312.aux_sym_3679 (e : aux_sym_4014 →+* ℂ) (u : aux_sym_4014) (n : ℕ) : ∀ᶠ ρ in 𝓝 (e u), AuxNs5312 u ρ n := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  have hu : IsAlgebraic ℚ u := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic u
  obtain ⟨g, aux_sym_6713, hg⟩ : ∃ g : ℤ[X], g ≠ 0 ∧ ∀ y : aux_sym_4014, aeval y g = 0 ↔ aeval y (minpoly ℚ u) = 0 := by
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ u),
      fun h => minpoly.ne_zero hu.isIntegral (IsFractionRing.integerNormalization_eq_zero_iff.1 h),
      fun y => ?_⟩
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ u)
    rw [← aeval_map_algebraMap ℚ, h]
    have := nonZeroDivisors.ne_zero hb
    simp [this]
  obtain ⟨f, rfl⟩ : ∃ f, AuxNs3469.aux_sym_5331 f = g := by
    refine ⟨(List.range (g.natDegree + 1)).map g.coeff, ?_⟩
    ext i
    rw [coeff_lem_57]
    by_cases hi : i < g.natDegree + 1
    · simp [hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc : Continuous fun ρ : ℂ =>
      ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ := by fun_prop
  have h0 : ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * e u ^ i‖ <
      ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ := by
    rw [← complex_finset_eq_of_list_lem, ← aeval_eq_of_poly_ring_hom_lem_5, (hg u).2 (minpoly.aeval ℚ u), map_zero, norm_zero]
    simp
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with ρ hρ
  refine ⟨f, aux_lem_23658.1 aux_sym_6713, fun y hy => ?_, hρ⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hu ((hg y).1 ((aeval_lem_42 f y).trans hy))
  exact ⟨σ.toRingEquiv, hσ⟩

theorem complex_of_computable_lem {A : Type} [Primcodable A] {n : A → ℕ} (hn : Computable n) :
    AuxStruct232 fun a => (2 : ℂ)⁻¹ ^ n a :=
  AuxStruct232.pow (f := fun _ => (2 : ℂ)⁻¹)
    (((AuxStruct232.aux_sym_121 (Computable.const 2)).aux_decl_130 fun _ => by norm_num).aux_lem_439 fun _ => by simp) hn

theorem AuxNs5312.aux_sym_152 [Primcodable aux_sym_4014] [ComputableClass] {A : Type} [Primcodable A] {u : A → aux_sym_4014} {ρ : A → ℂ}
    {n : A → ℕ} (hu : Computable u) (hρ : AuxStruct232 ρ) (hn : Computable n) :
    REPred fun a => AuxNs5312 (u a) (ρ a) (n a) := by
  obtain ⟨R, r1, r2⟩ := computable_list_iff_lem_6
  have h1 : ComputablePred fun x : A × List ℤ => (∃ a ∈ x.2, a ≠ 0) ∧
      ∀ y ∈ R (x.2.map fun a : ℤ => (a : aux_sym_4014)), ∃ g : RingAut aux_sym_4014, [u x.1].map g = [y] :=
    aux_lem_30575 (aux_lem_10112 (r := fun _ (a : ℤ) => a ≠ 0) (aux_eq_lem_7371 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (mem_of_computable_list_lem (r := fun (x : A × List ℤ) y => ∃ g : RingAut aux_sym_4014, [u x.1].map g = [y])
        (AuxNs810.eq_of_computable_list_lem aux_lem_26308 (by fun_prop) (by fun_prop)) (by fun_prop))
  have h2 : AuxStruct232 fun x : A × List ℤ =>
      ∑ i ∈ Finset.range x.2.length, ((x.2.getD i 0 : ℤ) : ℂ) * ρ x.1 ^ i :=
    AuxStruct232.finset_sum_mem_of_computable_lem (s := fun y : (A × List ℤ) × ℕ => ((y.1.2.getD y.2 0 : ℤ) : ℂ) * ρ y.1.1 ^ y.2)
      ((AuxStruct232.int (by fun_prop)).mul ((hρ.comp (by fun_prop)).pow Computable.snd)) (by fun_prop)
  have h3 : AuxStruct232 fun x : A × List ℤ => ((2 : ℂ)⁻¹ ^ n x.1) ^ x.2.length :=
    (complex_of_computable_lem (by fun_prop)).pow (by fun_prop)
  refine (AuxNs3469.aux_exists_lem_63 (AuxNs3469.aux_lem_24742 h1.to_re (h2.aux_sym_117 h3))).of_eq fun a => exists_congr fun f => ?_
  rw [and_assoc]
  refine and_congr_right fun ⟨c, hc, c0⟩ => and_congr_left' (forall_congr' fun y => ?_)
  rw [r2 _ ⟨c, List.mem_map.2 ⟨c, hc, rfl⟩, by simpa using c0⟩]
  simp

theorem norm_lt_of_complex_list_lem {k : ℕ} {T : Type} (L : List T) (v : T → Fin k → ℂ) {ε : ℝ}
    (h : ∀ l : Fin k → Fin (L.length + 1), ∃ t ∈ L, ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2) :
    ∃ t ∈ L, ∀ j, ‖v t j‖ < ε := by
  classical
  by_contra hc
  push Not at hc
  let B : T → Finset (Fin k → Fin (L.length + 1)) := fun t =>
    Finset.univ.filter fun l => ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2
  have h1 : ∀ t ∈ L.toFinset, (B t).card * (L.length + 1) ≤
      Fintype.card (Fin k → Fin (L.length + 1)) := by
    intro t ht
    obtain ⟨j, hj⟩ := hc t (List.mem_toFinset.1 ht)
    have : Function.Injective fun x : B t × Fin (L.length + 1) => Function.update x.1.1 j x.2 := by
      rintro ⟨⟨l, hl⟩, m⟩ ⟨⟨l', hl'⟩, m'⟩ hh
      have e1 : m = m' := by simpa using congrFun hh j
      have e2 : ∀ i, i ≠ j → l i = l' i := fun i hi => by simpa [hi] using congrFun hh i
      have aux_sym_7858 : l j = l' j := by
        by_contra aux_sym_7858
        have a1 := (Finset.mem_filter.1 hl).2
        have a2 := (Finset.mem_filter.1 hl').2
        have a3 : ∑ i, (l i : ℂ) * v t i - ∑ i, (l' i : ℂ) * v t i =
            (((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) * v t j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun i _ hi => by rw [e2 i hi, sub_self]) (by simp)]
          push_cast; ring
        have aux_sym_6438 := norm_sub_le (∑ i, (l i : ℂ) * v t i) (∑ i, (l' i : ℂ) * v t i)
        rw [a3, norm_mul, Complex.norm_intCast] at aux_sym_6438
        have aux_sym_6135 : (1 : ℝ) ≤ |((((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) : ℝ)| := by
          have : ((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) ≠ 0 := fun h0 => aux_sym_7858 (Fin.ext (by omega))
          exact_mod_cast Int.one_le_abs this
        nlinarith [norm_nonneg (v t j)]
      have : l = l' := funext fun i => by
        by_cases hi : i = j
        · rw [hi, aux_sym_7858]
        · exact e2 i hi
      subst this e1
      rfl
    simpa using Fintype.card_le_of_injective _ this
  have h2 : (Finset.univ : Finset (Fin k → Fin (L.length + 1))) ⊆ L.toFinset.biUnion B :=
    fun l _ => by
      obtain ⟨t, ht, h3⟩ := h l
      exact Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, by simpa [B] using h3⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h4 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [← Finset.sum_mul, smul_eq_mul] at h4
  rw [Finset.card_univ] at h3
  have h5 := List.toFinset_card_le L
  have aux_sym_10106 : 0 < Fintype.card (Fin k → Fin (L.length + 1)) := Fintype.card_pos
  nlinarith

end aux_sym_9224
