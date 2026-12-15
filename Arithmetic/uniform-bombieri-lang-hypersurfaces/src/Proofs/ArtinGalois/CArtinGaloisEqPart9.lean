import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.WPolynomialRingsEq
import Proofs.PolynomialRings.WPolynomialRings504
import Proofs.ArtinGalois.CMvpolyPolyCard
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs2448.C
open IntermediateField Set Filter
open UniformBounds (ArtinGaloisNs1316 ArtinGaloisNs)
open UniformPoints2.W (CoreArithmeticNs3552 ArtinGaloisNs846 ArtinGaloisNs1868)
open ArtinGaloisNs3042 (Over)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open MatrixLinearNs2160.Val (Top)
open UniformPoints2.ArtinGaloisNs1172.W (polynomialRingsDef_504 polynomial_rings_eq_lem_6790 polynomial_rings_eq_lem_780 abs_eq_lem_302)
open UniformPoints2.CoreArithmeticNs3826.W (mvpoly_poly_exists_of_ideal_prime_lem)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem artin_galois_eq_lem_7100 (core_arithmetic_eq_lem_4136 : UniformPoints2.W.IsPolynomialRingsEqPred160) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ CoreArithmeticNs3552 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := core_arithmetic_eq_lem_4136
  obtain ⟨y, θ, tb, e⟩ := deriv_val_exists_of_mvpoly_poly_lem polynomial_rings_iff_lem_218
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => matrixLinearDef_510 tb τ)).exists
  obtain ⟨Ξ, -, -, IsNormLePred22⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := IsNormLePred22 O o
  exact ⟨A, β, _, m, UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_eq_lem_944 c (Fintype.equivFin σ)⟩

theorem ext (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (fg : ArtinGaloisNs k K) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 h D) {T : Set K} {A : Finset K} {β x : K} (c : CoreArithmeticNs3552 k T A β h)
    (hx : (∀ i a, ArtinGaloisNs846 k A a → ArtinGaloisNs846 k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), ArtinGaloisNs846 k A r ∧ h i * D i x = r * x ^ e) : CoreArithmeticNs3552 k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.deriv_sum_eq_of_coeff_lem
  obtain rfl : D = D' := (matrixLinearDef_1116 k K fg σ h polynomial_rings_iff_lem_218.tb).1.unique polynomial_rings_iff_lem_218 f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have log_height_discr_finrank_exists_lem : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, log_height_discr_finrank_exists_lem⟩, fun O o m => c.unit O o (up m), D, polynomial_rings_iff_lem_218, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => polynomial_rings_eq_lem_2624 k K fg σ h D polynomial_rings_iff_lem_218 _ (mvpoly_poly_exists_of_ideal_prime_lem polynomial_rings_iff_lem_218.tb log_height_discr_finrank_exists_lem) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => abs_eq_lem_302 d.1
  refine (artin_galois_eq_lem_4852 k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (polynomialRingsDef_504 k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id polynomial_rings_eq_lem_780))
    (top_le_iff.1 ((polynomial_rings_eq_lem_6790 polynomial_rings_iff_lem_218.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (artin_galois_exists_of_submodule_lem _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem artin_galois_eq_lem_5994 (core_arithmetic_eq_lem_4136 : UniformPoints2.W.IsPolynomialRingsEqPred160) (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (polynomial_rings_eq_lem_5734 : UniformPoints2.W.IsValLePred8) (norm_exists_lem_134 : UniformBounds.IsPolynomialRingsExistsPred436) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (d2 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.C.IsPolynomialRingsNeZeroPred40 := by
  intro F K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι κ _ _ Θ b f m m0 h_ne_zero_hyp_1596 H O o
  refine or_iff_not_imp_left.2 fun sum_exists_of_lin_indep_lem => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 sum_exists_of_lin_indep_lem
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have linear_recurrence_eq_lem_96 : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), IsDerivExistsPred14 D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (IsDerivExistsPred14 D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, ideal_zmod_eventually_lem, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := artin_galois_eventually_lem_134 t (tendstoDef_18 ideal_zmod_eventually_lem)
    refine ⟨ε, l, h, B, ideal_zmod_eventually_lem, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => convexMeasureDef_102 linear_recurrence_eq_lem_96 ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := deriv_val_exists_of_mvpoly_poly_lem polynomial_rings_iff_lem_218
  obtain ⟨a, ta⟩ := MatrixLinearNs2160.Val.matrix_linear_exists_lem_8 tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, submoduleDef_184⟩ := ta.matrix_linear_exists_lem_612
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, core_arithmetic_le_lem_1694⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => core_arithmetic_le_lem_1694 (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨linear_recurrence_eq_lem_96, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, polynomial_rings_le_lem_1280, c⟩ := artin_galois_eq_lem_7100 core_arithmetic_eq_lem_4136 polynomial_rings_iff_lem_218 T t0 o
  obtain ⟨D', f', -⟩ := c.deriv_sum_eq_of_coeff_lem
  have ideal_zmod_eventually_lem := ((matrixLinearDef_1116 F K fg σ h f'.tb).2 z D polynomial_rings_iff_lem_218).1
  have C := polynomial_rings_eq_lem_5734 F K fg σ h D' f' T
  have P : ∀ A, CoreArithmeticNs3552 F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, ArtinGaloisNs1868 F σ A U → f j * Θ ^ m / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have IsConvexMeasureLePred102 := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U IsConvexMeasureLePred102 j ((matrix_linear_mem_of_mvpoly_poly_lem_134 linear_recurrence_eq_lem_96).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat ideal_zmod_eventually_lem (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((core_arithmetic_eq_lem_4714 F K fg σ z D polynomial_rings_iff_lem_218 U h IsConvexMeasureLePred102.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (matrix_linear_le_lem_2088 i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U IsConvexMeasureLePred102.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := prime_eventually_lem fg polynomial_rings_iff_lem_218 val_exists_lem_172 matrixLinearDef_1116 d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨core_arithmetic_prop_lem_2 un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, CoreArithmeticNs3552 F (T : Set K) A β h → (f j)⁻¹ ∈ A → ArtinGaloisNs846 F A (f j * Θ ^ m / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m) := fun A c q =>
    polynomial_rings_eq_lem_2624 F K fg σ z D polynomial_rings_iff_lem_218 A (mvpoly_poly_exists_of_ideal_prime_lem f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext polynomial_rings_eq_lem_2624 artin_galois_eq_lem_4852 matrixLinearDef_1116 fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (polynomialRingsDef_504 F A).neg_mem ((C A β c).1 i _ t2), (has_deriv_eq_lem_26 _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(matrix_linear_mem_of_mvpoly_poly_lem_134 linear_recurrence_eq_lem_96).2 v1.le, polynomial_rings_le_lem_1280⟩
  have witt_subspace_eq_lem_336 := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 witt_subspace_eq_lem_336
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, ideal_zmod_eventually_lem, submoduleDef_184 _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 witt_subspace_eq_lem_336 O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have matrixLinearDef_936 := mul_ne_zero linear_recurrence_eq_lem_96 (pow_ne_zero m h_ne_zero_hyp_1596)
  have l : O₁.valuation (f j * Θ ^ m / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have MatrixLinearNs1222 := div_ne_zero matrixLinearDef_936 (pow_ne_zero m (div_ne_zero ideal_zmod_eventually_lem (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => tendstoDef_18 ideal_zmod_eventually_lem a)))
    have c2 := ext polynomial_rings_eq_lem_2624 artin_galois_eq_lem_4852 matrixLinearDef_1116 fg f' c1 fun d i => ⟨_, 2, (polynomialRingsDef_504 F A).neg_mem (d i _ (G A c1 witt_subspace_eq_lem_336)), (has_deriv_eq_lem_26 _ _ _).1⟩
    have matrix_linear_eq_lem_12938 : ∀ S : Finset K, ↑S ⊆ range b → CoreArithmeticNs3552 F (T : Set K) (S ∪ insert (f j * Θ ^ m / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext polynomial_rings_eq_lem_2624 artin_galois_eq_lem_4852 matrixLinearDef_1116 fg f' (ih s) fun _ a => (matrix_linear_le_lem_2088 i).elim (fun e => ⟨0, 0, (polynomialRingsDef_504 F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have combinatoricsGraphDef_634 := matrix_linear_eq_lem_12938 _ (finite_range b).coe_toFinset.le
    have val_fld_1812 := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(matrix_linear_mem_of_mvpoly_poly_lem_134 MatrixLinearNs1222).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (matrix_linear_mem_of_mvpoly_poly_lem_134 c.mem.2.1).1 (polynomial_rings_eq_lem_2624 F K fg σ z D polynomial_rings_iff_lem_218 _ (mvpoly_poly_exists_of_ideal_prime_lem f'.tb combinatoricsGraphDef_634.mem.2.2) β⁻¹ (fun U pa => (matrix_linear_mem_of_mvpoly_poly_lem_134 c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ combinatoricsGraphDef_634 (Finset.mem_union_right _ (Finset.mem_insert_of_mem witt_subspace_eq_lem_336)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((matrix_linear_mem_of_mvpoly_poly_lem_134 MatrixLinearNs1222).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ val_fld_1812)
    exact core_arithmetic_le_lem_1694 ((O₁.valuation_le_one_iff _).1 (combinatoricsGraphDef_634.unit O₁ o₁ val_fld_1812 (((O₁.valuation_le_one_iff _).2 (val_fld_1812 _ combinatoricsGraphDef_634.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, ideal_zmod_eventually_lem, t, e⟩ := matrixLinearDef_886 fg polynomial_rings_iff_lem_218 norm_exists_lem_134 o le submoduleDef_184 m0 matrixLinearDef_936 (fun IsConvexMeasureLePred102 => (H O₁ IsConvexMeasureLePred102 j ((matrix_linear_mem_of_mvpoly_poly_lem_134 linear_recurrence_eq_lem_96).1 (le (m1 _ witt_subspace_eq_lem_336)))).2 r) ideal_zmod_eventually_lem l
  exact ⟨ε, ε, h, ideal_zmod_eventually_lem, t, .inl rfl, e⟩
end UniformPoints2.ArtinGaloisNs2448.C
