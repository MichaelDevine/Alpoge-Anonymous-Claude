import Proofs.LinearRecurrence.LinearRecurrenceNs142CoreArithmeticNs2664
import Proofs.ArtinGalois.LinearRecurrenceNs24ArtinGaloisExists
import Proofs.TensorLiouville.TensorLiouvilleNs198TensorLiouvilleExists

namespace LinearRecurrenceNs142

open Complex LinearRecurrenceNs142.LinearRecurrenceNatNs8 LinearRecurrenceNs142.ArtinGaloisNs1542 Polynomial Filter Topology

def CombinatoricsGraphNs834 (u : AlgebraicNumbers) (ρ : ℂ) (n : ℕ) : Prop :=
  ∃ f : List ℤ, (∃ a ∈ f, a ≠ 0) ∧
    (∀ y : AlgebraicNumbers, ev (f.map fun a : ℤ => (a : AlgebraicNumbers)) y = 0 → ∃ g : RingAut AlgebraicNumbers, g u = y) ∧
    ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ < ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖

theorem sum_mem_lem_1132 (f : List ℤ) (ρ : ℂ) :
    aeval ρ (ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f) = ∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i := by
  simp [ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274, aeval_monomial]

theorem combinatorics_graph_exists_lem_432 (e : AlgebraicNumbers →+* ℂ) (g : ℤ[X]) (z : AlgebraicNumbers) : e (aeval z g) = aeval (e z) g := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem combinatorics_graph_eq_zero_lem_26 (e : AlgebraicNumbers →+* ℂ) {g : ℤ[X]} (h0 : g ≠ 0) {w : ℂ} (h : aeval w g = 0) :
    ∃ z : AlgebraicNumbers, aeval z g = 0 ∧ e z = w := by
  have h1 : g.map (algebraMap ℤ AlgebraicNumbers) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ AlgebraicNumbers).injective_int).2 h0
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (algebraMap ℤ AlgebraicNumbers))).mem_range_of_isRoot h1
    (i := e) (x := w) (by
      rw [IsRoot, Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), eval_map,
        ← aeval_def, h])
  exact ⟨z, e.injective (by rw [combinatorics_graph_exists_lem_432, hz, h, map_zero]), hz⟩

theorem combinatorics_graph_eq_lem_5284 : Nonempty (AlgebraicNumbers →+* ℂ) :=
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩

theorem combinatorics_graph_eq_lem_2664 (e e' : AlgebraicNumbers →+* ℂ) : ∃ σ : RingAut AlgebraicNumbers, ∀ z, e' z = e (σ z) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgebraicNumbers →ₐ[ℚ] ℂ := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' AlgebraicNumbers).toRingEquiv, fun z => (φ.restrictNormal_commutes AlgebraicNumbers z).symm⟩

theorem CombinatoricsGraphNs834.sound {u : AlgebraicNumbers} {ρ : ℂ} {n : ℕ} (h : CombinatoricsGraphNs834 u ρ n) :
    ∃ e : AlgebraicNumbers →+* ℂ, ‖e u - ρ‖ < 1 / 2 ^ n := by
  obtain ⟨f, h0, h1, h2⟩ := h
  obtain ⟨e⟩ := combinatorics_graph_eq_lem_5284
  by_contra hc
  push Not at hc
  have matrixLinearDef_936 := artin_galois_iff_lem_594.2 h0
  have g1 : (ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f).map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 matrixLinearDef_936
  rw [← sum_mem_lem_1132, ← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int] at h2
  have a1 : (1 : ℝ) ≤ ‖algebraMap ℤ ℂ (ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f).leadingCoeff‖ := by
    rw [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 matrixLinearDef_936)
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
  have a3 := a2 ((ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f).map (algebraMap ℤ ℂ)).roots fun w hw => by
    have := (mem_roots g1).1 hw
    rw [IsRoot, eval_map_algebraMap] at this
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := combinatorics_graph_eq_zero_lem_26 e matrixLinearDef_936 this
    obtain ⟨σ, hσ⟩ := h1 y ((artin_galois_eq_lem_5718 f y).symm.trans core_arithmetic_le_lem_1694)
    have := hc (e.comp (σ : AlgebraicNumbers →+* AlgebraicNumbers))
    rw [norm_sub_rev, ← y2, ← hσ]
    exact this
  have polynomial_rings_le_lem_1128 : ((ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f).map (algebraMap ℤ ℂ)).roots.card ≤ f.length :=
    (card_roots' _).trans (natDegree_map_le.trans ((coeff_nat_deg_iff_lem_8 f).trans (by omega)))
  have polynomial_rings_le_lem_1056 : (1 / 2 ^ n : ℝ) ^ f.length ≤ (1 / 2 ^ n : ℝ) ^ _ :=
    pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) polynomial_rings_le_lem_1128
  have polynomial_rings_exists_lem_148 : ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ = (1 / 2 ^ n : ℝ) ^ f.length := by simp
  rw [polynomial_rings_exists_lem_148] at h2
  nlinarith [norm_nonneg (Multiset.map (ρ - ·) ((ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f).map (algebraMap ℤ ℂ)).roots).prod]

theorem CombinatoricsGraphNs834.sum_ne_zero_of_abs_lem (e : AlgebraicNumbers →+* ℂ) (u : AlgebraicNumbers) (n : ℕ) : ∀ᶠ ρ in 𝓝 (e u), CombinatoricsGraphNs834 u ρ n := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  have hu : IsAlgebraic ℚ u := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic u
  obtain ⟨g, matrixLinearDef_936, hg⟩ : ∃ g : ℤ[X], g ≠ 0 ∧ ∀ y : AlgebraicNumbers, aeval y g = 0 ↔ aeval y (minpoly ℚ u) = 0 := by
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ u),
      fun h => minpoly.ne_zero hu.isIntegral (IsFractionRing.integerNormalization_eq_zero_iff.1 h),
      fun y => ?_⟩
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ u)
    rw [← aeval_map_algebraMap ℚ, h]
    have := nonZeroDivisors.ne_zero hb
    simp [this]
  obtain ⟨f, rfl⟩ : ∃ f, ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 f = g := by
    refine ⟨(List.range (g.natDegree + 1)).map g.coeff, ?_⟩
    ext i
    rw [coeff_nat_deg_le_lem_106]
    by_cases hi : i < g.natDegree + 1
    · simp [hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc : Continuous fun ρ : ℂ =>
      ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ := by fun_prop
  have h0 : ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * e u ^ i‖ <
      ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ := by
    rw [← sum_mem_lem_1132, ← combinatorics_graph_exists_lem_432, (hg u).2 (minpoly.aeval ℚ u), map_zero, norm_zero]
    simp
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with ρ hρ
  refine ⟨f, artin_galois_iff_lem_594.1 matrixLinearDef_936, fun y hy => ?_, hρ⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hu ((hg y).1 ((artin_galois_eq_lem_5718 f y).trans hy))
  exact ⟨σ.toRingEquiv, hσ⟩

theorem combinatorics_graph_eq_of_computable_lem {A : Type} [Primcodable A] {n : A → ℕ} (hn : Computable n) :
    CoreArithmeticNs2664 fun a => (2 : ℂ)⁻¹ ^ n a :=
  CoreArithmeticNs2664.pow (f := fun _ => (2 : ℂ)⁻¹)
    (((CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 2)).core_arithmetic_eq_lem_90 fun _ => by norm_num).core_arithmetic_eq_lem_216 fun _ => by simp) hn

theorem CombinatoricsGraphNs834.linear_recurrence_eq_of_computable_lem [Primcodable AlgebraicNumbers] [ComputableTypeclass] {A : Type} [Primcodable A] {u : A → AlgebraicNumbers} {ρ : A → ℂ}
    {n : A → ℕ} (hu : Computable u) (hρ : CoreArithmeticNs2664 ρ) (hn : Computable n) :
    REPred fun a => CombinatoricsGraphNs834 (u a) (ρ a) (n a) := by
  obtain ⟨R, r1, r2⟩ := computable_iff_lem_16
  have h1 : ComputablePred fun x : A × List ℤ => (∃ a ∈ x.2, a ≠ 0) ∧
      ∀ y ∈ R (x.2.map fun a : ℤ => (a : AlgebraicNumbers)), ∃ g : RingAut AlgebraicNumbers, [u x.1].map g = [y] :=
    computable_eq_lem_1214 (computable_exists_lem_16 (r := fun _ (a : ℤ) => a ≠ 0) (computable_eq_lem_590 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (computable_mem_lem_4 (r := fun (x : A × List ℤ) y => ∃ g : RingAut AlgebraicNumbers, [u x.1].map g = [y])
        (LinearRecurrenceNs24.linear_recurrence_eq_of_computable_lem_18 artin_galois_eq_lem_8308 (by fun_prop) (by fun_prop)) (by fun_prop))
  have h2 : CoreArithmeticNs2664 fun x : A × List ℤ =>
      ∑ i ∈ Finset.range x.2.length, ((x.2.getD i 0 : ℤ) : ℂ) * ρ x.1 ^ i :=
    CoreArithmeticNs2664.sum_mem_of_computable_lem (s := fun y : (A × List ℤ) × ℕ => ((y.1.2.getD y.2 0 : ℤ) : ℂ) * ρ y.1.1 ^ y.2)
      ((CoreArithmeticNs2664.int (by fun_prop)).mul ((hρ.comp (by fun_prop)).pow Computable.snd)) (by fun_prop)
  have h3 : CoreArithmeticNs2664 fun x : A × List ℤ => ((2 : ℂ)⁻¹ ^ n x.1) ^ x.2.length :=
    (combinatorics_graph_eq_of_computable_lem (by fun_prop)).pow (by fun_prop)
  refine (ArtinGaloisNs1542.linear_recurrence_exists_lem_22 (ArtinGaloisNs1542.linear_recurrence_eq_lem_754 h1.to_re (h2.core_arithmetic_le_lem_36 h3))).of_eq fun a => exists_congr fun f => ?_
  rw [and_assoc]
  refine and_congr_right fun ⟨c, hc, c0⟩ => and_congr_left' (forall_congr' fun y => ?_)
  rw [r2 _ ⟨c, List.mem_map.2 ⟨c, hc, rfl⟩, by simpa using c0⟩]
  simp

theorem norm_exists_of_sum_lem {k : ℕ} {T : Type} (L : List T) (v : T → Fin k → ℂ) {ε : ℝ}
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
      have matrix_linear_eq_lem_9940 : l j = l' j := by
        by_contra matrix_linear_eq_lem_9940
        have a1 := (Finset.mem_filter.1 hl).2
        have a2 := (Finset.mem_filter.1 hl').2
        have a3 : ∑ i, (l i : ℂ) * v t i - ∑ i, (l' i : ℂ) * v t i =
            (((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) * v t j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun i _ hi => by rw [e2 i hi, sub_self]) (by simp)]
          push_cast; ring
        have polynomial_rings_le_lem_1128 := norm_sub_le (∑ i, (l i : ℂ) * v t i) (∑ i, (l' i : ℂ) * v t i)
        rw [a3, norm_mul, Complex.norm_intCast] at polynomial_rings_le_lem_1128
        have polynomial_rings_le_lem_1056 : (1 : ℝ) ≤ |((((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) : ℝ)| := by
          have : ((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) ≠ 0 := fun h0 => matrix_linear_eq_lem_9940 (Fin.ext (by omega))
          exact_mod_cast Int.one_le_abs this
        nlinarith [norm_nonneg (v t j)]
      have : l = l' := funext fun i => by
        by_cases hi : i = j
        · rw [hi, matrix_linear_eq_lem_9940]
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
  have core_arithmetic_eq_lem_23628 : 0 < Fintype.card (Fin k → Fin (L.length + 1)) := Fintype.card_pos
  nlinarith

end LinearRecurrenceNs142
