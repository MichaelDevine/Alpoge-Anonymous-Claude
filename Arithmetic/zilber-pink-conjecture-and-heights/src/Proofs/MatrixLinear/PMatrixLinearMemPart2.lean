import Proofs.MatrixLinear.PSubmoduleSurjIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open PureShimura.ArtinGaloisNs1350 Polynomial Module
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j N : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {χ : κ' →+* κ}
theorem matrix_linear_mem_lem_2220 (R : ConvexMeasureNs1340 r) {L : Type} [Field L] (f : κ →+* L) {O : Subfield L} (c : ∀ a, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ → f (r a) ∈ O)
    (z : ∀ i, f (r (zmodZmodDef_140 m V i)) ∈ O) (y : κ) : f y ∈ O := by
  have k := submodule_eq_lem_242 (O := O.toSubring) f 1 c fun i => mul_mem (z i) (one_mem _)
  simp only [eval₂_at_one, combinatorics_graph_eq_lem_6178] at k
  obtain ⟨a, b, rfl⟩ := R.2 y
  exact map_div₀ f _ _ ▸ div_mem (k a) (k b)
theorem matrix_linear_eq_lem_4616 (g : MatrixLinearNs556 r r' χ N) {Λ : κ →+* RatFunc κ} (k : ∀ j y, idealDerivDef_2 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j) {e : ℕ} {t : κ}
    (h : idealDerivDef_2 r e t) (a : m'.A V ⊤) : Λ ((SumStruct2 r' a).eval₂ χ t) = algebraMap _ _ (((SumStruct2 r' a).map χ).comp (monomial (1 + e) t)) :=
  combinatorics_graph_eq_lem_770 (f := Λ.comp ((eval₂RingHom χ t).comp (SumStruct2 r'))) (g := ((algebraMap _ _).comp ((compRingHom (monomial (1 + e) t)).comp
    (mapRingHom χ))).comp (SumStruct2 r')) (fun a c => by
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [poly_coeff_mem_lem_2 (convex_measure_eq_zero_lem_658 c), polynomial_rings_eq_lem_4406] using (k _ _).1 (core_arithmetic_eq_lem_11858 (convex_measure_eq_zero_lem_658 mvpoly_poly_eq_lem_1986)))
    (fun i => by simpa [core_arithmetic_iff_lem_754, mul_assoc] using (k _ _).1 (core_arithmetic_eq_lem_22508 (g.1 i) h)) a
theorem matrix_linear_eq_lem_12382 (R : ConvexMeasureNs1340 r) (R' : ConvexMeasureNs1340 r') (g : MatrixLinearNs556 r r' χ N) {y : κ'} (h : idealDerivDef_2 r j (χ y)) : idealDerivDef_2 r' j y := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e := matrix_linear_eq_lem_4616 g k (core_arithmetic_eq_lem_12342 1)
  simp only [Int.cast_one, eval₂_at_one, combinatorics_graph_eq_lem_6178, add_zero, monomial_one_one_eq_X, comp_X] at e
  obtain ⟨a, a', z, q⟩ := mvpoly_poly_exists_lem_126 R' y
  exact combinatorics_graph_exists_lem_498 R' z q (map_injective χ χ.injective (IsFractionRing.injective _ (RatFunc κ) (by
    rw [Polynomial.map_mul, map_mul, ← e, ← e, ← q, map_mul, map_mul, (k _ _).1 h, map_monomial, RatFunc.algebraMap_monomial])))
theorem matrix_linear_prop_lem_2074 (R : ConvexMeasureNs1340 r) (R' : ConvexMeasureNs1340 r') (g : MatrixLinearNs556 r r' χ N) {e : ℕ} {t : κ} (h : idealDerivDef_2 r e t) (t0 : t ≠ 0) :
    ∃ χ' : κ' →+* κ, ∀ j y, idealDerivDef_2 r' j y → χ' y = χ y * t ^ j := by
  obtain ⟨Λ, -, k⟩ := lam R
  obtain ⟨χ', q⟩ := polynomialRingsDef_528 R' ((eval₂RingHom χ t).comp (SumStruct2 r')) fun a => Iff.trans ⟨fun z => by
    obtain z | ⟨-, z⟩ := comp_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ (RatFunc κ))).1
      ((matrix_linear_eq_lem_4616 g k h a).symm.trans ((congrArg Λ z).trans (map_zero _))))
    · rw [← combinatorics_graph_eq_lem_6178, (Polynomial.map_eq_zero χ).1 z, eval_zero]
    · simpa [natDegree_monomial_eq _ t0] using congrArg natDegree z,
    fun z => by simp [combinatorics_graph_le_lem_148 R' (z.trans (map_zero r').symm)]⟩ (R'.1 a)
  refine ⟨χ', fun j y ⟨d, a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩ => mul_right_cancel₀ ((_root_.map_ne_zero χ').2 a3) ?_⟩
  rw [← map_mul, polynomial_rings_le_lem_1128, q, q]
  simp [poly_coeff_mem_lem_2 a1, poly_coeff_mem_lem_2 a2, ← polynomial_rings_le_lem_1128]
  ring
theorem matrix_linear_prop_lem_1354 (G' : ArtinGaloisNs636 m' V p) (R : ConvexMeasureNs1340 r) (R' : ConvexMeasureNs1340 r') (a : ∀ j, idealDerivDef_2 r 1 (χ (r' (zmodZmodDef_140 m' V j)))) (c : ∀ b, idealDerivDef_2 r 0 b → b ∈ χ.fieldRange) :
    PolynomialRingsLemmasNs χ.fieldRange ⊤ 1 := submodule_surj_iff_lem.2 (matrix_linear_mem_lem_2220 R (.id κ) (O := χ.fieldRange) (fun _ k => c _ (core_arithmetic_eq_lem_11858 (convex_measure_eq_zero_lem_658 k))) fun i =>
  (polynomial_rings_iff_lem_164 R' G').elim fun l z => by
    have := mul_mem (c _ (abs_eq_lem_1480 (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V i) (m.matrix_linear_mem_lem_1776 i)) (a l))) (χ.mem_fieldRange_self (r' (zmodZmodDef_140 m' V l)))
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero χ).2 z)] at this)

theorem const (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) {η : κ} (d : idealDerivDef_2 r 0 η) (h : ∀ i, r.IsIntegralElem (η * r (zmodZmodDef_140 m V i))) (O : ValuationSubring κ)
    (o : ∀ a, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ → r a ∈ O) : η⁻¹ ∈ O := by
  obtain ⟨Λ, e, k⟩ := lam R
  let k₀ : Subfield κ := { ((T.IsAbelianHeightsLePred24 V ⊤).comap (m.A V ⊤).subtype).map r with
    inv_mem' := by
      rintro _ ⟨⟨_, q⟩, ⟨c, c1, rfl⟩, rfl⟩
      by_cases z : V.valuation c.1 < 1
      · exact ⟨0, (T.IsAbelianHeightsLePred24 V ⊤).zero_mem, by rw [(R.1 _).2 (MatrixLinearNs1644.ideal_coeff_mem_of_val_lem z ⟨_, q⟩ rfl), inv_zero]; exact map_zero r⟩
      obtain ⟨c0, -, c2⟩ := mvpoly_poly_tot_deg_iff_lem_10.1 ((witt_subspace_le_of_fin_place_ideal_lem_2 c1.1).eq_of_not_lt z)
      exact ⟨⟨_, m.matrix_linear_mem_lem_932 (c := c⁻¹) c2⟩, ⟨c⁻¹, ⟨c2, trivial⟩, rfl⟩, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
        ((congrArg r (Subtype.ext ((map_mul _ _ _).symm.trans (by
          rw [inv_mul_cancel₀ (show c ≠ 0 from fun z => c0 (congrArg _ z))]; exact map_one _)))).trans (map_one r)))⟩ }
  refine TensorLiouvilleNs16.T.core_arithmetic_mem_lem_168 (IsIntegral.inv (R := k₀) (TensorLiouvilleNs16.T.polynomial_rings_prop_lem_1192 fun O o => ?_)) O (by rintro ⟨_, a, b, rfl⟩; exact o a b)
  obtain ⟨l, convexMeasureDef_642, -, sqrtNormIntegralDef⟩ := IsMatrixLinearLePred76 O (fun i => r (zmodZmodDef_140 m V i)) (polynomial_rings_iff_lem_164 R G) (map_one _)
  have := (h l).map Λ
  rw [(k _ _).1 (core_arithmetic_eq_lem_22508 d (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V l) (m.matrix_linear_mem_lem_1776 l))), ← RatFunc.algebraMap_monomial,
    show Λ.comp r = (algebraMap _ _).comp (SumStruct2 r) from RingHom.ext e] at this
  simpa [mul_assoc, convexMeasureDef_642] using (matrix_linear_prop_lem_304 _).1 ((this.of_map (IsFractionRing.injective _ _)).map (eval₂RingHom (.id κ) (1 / r (zmodZmodDef_140 m V l)))) O
    (submodule_eq_lem_242 (O := O.toSubring) (.id κ) _ (fun a b => o ⟨_, a, b, rfl⟩) sqrtNormIntegralDef)

theorem mvpolyPolyDef_1002 [Fact p.Prime] [CharP κ p] {n : ℕ} {E : Subfield κ} (d : PolynomialRingsLemmasNs E ⊤ (p ^ n)) {u : κ}
    (l : E ≤ (IntermediateField.adjoin (frobenius κ p).fieldRange {u}).toSubfield) {v : (Fin (n + 1) → Fin p) → κ}
    (li : LinearIndependent (frobenius κ p).fieldRange v) (y : κ) : y ^ p ∈ E := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨-, b, hb⟩ := d
  have s : ⊤ ≤ Submodule.span E (Set.range b) := fun y _ => hb y trivial
  have : Module.Finite E κ := ⟨top_le_iff.1 s ▸ Submodule.fg_span (Set.finite_range b)⟩
  have c1 := finrank_le_of_span_eq_top (top_le_iff.1 s)
  have c2 := Subfield.relfinrank_mul_finrank_top l
  have matrix_linear_eq_lem_12938 := finrank_pos (R := E) (M := κ)
  have mvpolyPolyDef_182 := monic_X_pow_sub_C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange) p0.ne'
  have convexMeasureDef_652 : aeval u (X ^ p - C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange)) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  have := IntermediateField.adjoin.finiteDimensional ⟨_, mvpolyPolyDef_182, convexMeasureDef_652⟩
  have combinatoricsGraphDef_634 := natDegree_le_natDegree (minpoly.min _ u mvpolyPolyDef_182 convexMeasureDef_652)
  rw [← IntermediateField.adjoin.finrank ⟨_, mvpolyPolyDef_182, convexMeasureDef_652⟩, natDegree_X_pow_sub_C] at combinatoricsGraphDef_634
  generalize IntermediateField.adjoin (frobenius κ p).fieldRange {u} = E' at *
  change _ * finrank E' κ = _ at c2
  have : Module.Finite E' κ := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left (c2 ▸ matrix_linear_eq_lem_12938))
  have := Module.Finite.trans (R := (frobenius κ p).fieldRange) E' κ
  have combinatoricsGraphDef_290 := li.fintype_card_le_finrank
  rw [← finrank_mul_finrank _ E', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at combinatoricsGraphDef_290
  rw [Fintype.card_fin, ← c2] at c1
  have polynomial_rings_prop_lem_1164 := Nat.le_of_mul_le_mul_left (combinatoricsGraphDef_290.trans (Nat.mul_le_mul_right _ combinatoricsGraphDef_634)) p0
  exact Subfield.relfinrank_eq_one_iff.1 ((Nat.le_of_mul_le_mul_right ((c1.trans polynomial_rings_prop_lem_1164).trans_eq (one_mul _).symm) finrank_pos).antisymm
    (Nat.pos_of_mul_pos_right (c2 ▸ matrix_linear_eq_lem_12938))) (E'.algebraMap_mem ⟨_, y, rfl⟩)

theorem matrix_linear_exists_of_poly_lem (matrix_linear_exists_lem_470 : IsMatrixLinearExistsPred316) (pb : LinIndepPrimeProdStruct) (bi : IsPolynomialRingsNeZeroPred12) : IsPolyDiffExistsPred := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp h_step_hyp_26930 φ g H
  have := artin_galois_lt_lem_126 G R
  have := Fact.mk G.1
  have artin_galois_mem_lem_526 : ∀ {a b : κ}, a ^ p = b ^ p → a = b := fun e => frobenius_inj κ p e
  obtain ⟨⟨i, i0⟩, l, convexMeasureDef_642⟩ := polynomial_rings_iff_lem_164 R G, polynomial_rings_iff_lem_164 R' G'
  have u0 := (_root_.map_ne_zero φ).2 convexMeasureDef_642
  have cs : ∀ a : m'.A V ⊤, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ → ∃ b : m.A V ⊤, b.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ ∧ r b ^ p = φ (r' a) := fun a c => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
    exact (matrix_linear_mem_of_prime_lem_16 G.1 mvpoly_poly_eq_lem_1986).imp fun b' q => ⟨q.1, by rw [← map_pow, ← q.2, polynomial_rings_eq_lem_4406]⟩
  have dt : idealDerivDef_2 r (p - 1) (r (zmodZmodDef_140 m V i) ^ p / φ (r' (zmodZmodDef_140 m' V l))) := abs_eq_lem_1480 (by
    simpa [Nat.add_sub_cancel' G.1.pos] using matrix_det_eq_lem_50 (core_arithmetic_eq_lem_11858 (r := r) (a := zmodZmodDef_140 m V i) (m.matrix_linear_mem_lem_1776 i)) p) (g.1 l)
  obtain ⟨χ₀, e₀⟩ := matrix_linear_prop_lem_2074 R R' g dt (div_ne_zero (pow_ne_zero p i0) u0)
  have z₀ := fun j => e₀ 1 _ (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m' V j) (m'.matrix_linear_mem_lem_1776 j))
  choose f hf using matrix_linear_mem_lem_2220 R' χ₀ (O := (frobenius κ p).fieldRange) (fun a c => (cs a c).elim fun b q => ⟨r b, by
    rw [e₀ 0 _ (core_arithmetic_eq_lem_11858 (convex_measure_eq_zero_lem_658 c)), pow_zero, mul_one]; exact q.2⟩) fun j => (H j l).elim fun y q => ⟨y * r (zmodZmodDef_140 m V i), by
      rw [z₀, pow_one, frobenius_def, mul_pow, ← q, map_div₀]; ring⟩
  have fj := frobenius_inj κ p
  let χ : κ' →+* κ := ⟨⟨⟨f, fj (by simp only [hf, map_one])⟩, fun a b => fj (by simp only [hf, map_mul])⟩,
    fj (by simp only [hf, map_zero]), fun a b => fj (by simp only [hf, map_add])⟩
  replace hf : ∀ y, χ y ^ p = χ₀ y := hf
  clear_value χ
  have h0 : ∀ y, idealDerivDef_2 r' 0 y → χ y ^ p = φ y := fun y d => by rw [hf, e₀ 0 y d, pow_zero, mul_one]
  have h1 : ∀ j, idealDerivDef_2 r 1 (χ (r' (zmodZmodDef_140 m' V j))) := fun j => by
    obtain ⟨Λ, -, k⟩ := lam R
    have := charP_of_injective_ringHom Λ.injective p
    refine (k _ _).2 (frobenius_inj _ p ?_)
    rw [frobenius_def, frobenius_def, ← map_pow Λ, mul_pow, ← map_pow RatFunc.C, hf, z₀, pow_one, pow_one, (k _ _).1 (core_arithmetic_eq_lem_22508 (g.1 j) dt),
      Nat.add_sub_cancel' G.1.pos]
  obtain ⟨c, hc, I, n⟩ := schemes_curves_eventually_of_mvpoly_poly_lem G R
  obtain ⟨D, d⟩ := matrix_linear_exists_lem_470 T m m V p κ κ r r G G R R can c hc I _ rfl n
  have h2 : ∀ b, idealDerivDef_2 r 0 b → ∃ y, idealDerivDef_2 r' 0 y ∧ χ y = b := fun b k => by
    obtain ⟨y, q⟩ := mvpolyPolyDef_1002 g.2.1 (u := φ (r' (zmodZmodDef_140 m' V l))) (by
      rintro _ ⟨y, rfl⟩
      have polynomial_rings_iff_lem_218 : ∀ y, y ^ p ∈ (IntermediateField.adjoin (frobenius κ p).fieldRange {φ (r' (zmodZmodDef_140 m' V l))}).toSubfield := fun y =>
        IntermediateField.algebraMap_mem _ (⟨_, y, rfl⟩ : (frobenius κ p).fieldRange)
      refine matrix_linear_mem_lem_2220 R' φ (fun a c => (cs a c).elim fun b q => q.2 ▸ polynomial_rings_iff_lem_218 _) (fun j => ?_) y
      obtain ⟨y, q⟩ := H j l
      rw [map_div₀, div_eq_iff u0] at q
      exact q ▸ mul_mem (polynomial_rings_iff_lem_218 y) (IntermediateField.mem_adjoin_simple_self _ _))
      (pb κ p _ _ D d.dual).1 b
    have := matrix_linear_eq_lem_12382 R R' g (q ▸ zero_mul p ▸ matrix_det_eq_lem_50 k p)
    exact ⟨y, this, artin_galois_mem_lem_526 ((h0 y this).trans q)⟩
  have h3 : ∀ χ : κ' →+* κ, (∀ y, idealDerivDef_2 r' 0 y → χ y ^ p = φ y) → χ '' (r' '' {a | a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤}) = r '' {a | a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤} :=
    fun χ h0 => Set.Subset.antisymm (by
      rintro _ ⟨_, ⟨a, c, rfl⟩, rfl⟩
      exact (cs a c).imp fun b q => ⟨q.1, artin_galois_mem_lem_526 (q.2.trans (h0 _ (core_arithmetic_eq_lem_11858 (convex_measure_eq_zero_lem_658 c))).symm)⟩) (by
      rintro _ ⟨b, c, rfl⟩
      obtain ⟨_, ⟨a, c', rfl⟩, q⟩ := g.2.2.ge ⟨b ^ p, pow_mem (show b.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ from c) p, rfl⟩
      exact ⟨_, ⟨a, c', rfl⟩, artin_galois_mem_lem_526 ((h0 _ (core_arithmetic_eq_lem_11858 (convex_measure_eq_zero_lem_658 c'))).trans (q.trans (map_pow _ _ _)))⟩)
  have g1 : MatrixLinearNs556 r r' χ 1 := ⟨h1, matrix_linear_prop_lem_1354 G' R R' h1 fun b k => (h2 b k).imp fun _ => And.right, h3 χ h0⟩
  obtain ⟨θ, core_arithmetic_exists_lem_50, h_le_hyp_7984, h_step_hyp_47404⟩ := bi T m m' V p κ κ' r r' G G' R R' can cp h_step_hyp_26930 χ g1
  obtain ⟨χ', e'⟩ := matrix_linear_prop_lem_2074 R R' g1 h_le_hyp_7984 core_arithmetic_exists_lem_50
  have e0 : ∀ y, idealDerivDef_2 r' 0 y → χ' y = χ y := fun y d => by rw [e' 0 y d, pow_zero, mul_one]
  have e1 : ∀ j, χ' (r' (zmodZmodDef_140 m' V j)) = θ * χ (r' (zmodZmodDef_140 m' V j)) := fun j => by
    rw [e' 1 _ (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m' V j) (m'.matrix_linear_mem_lem_1776 j)), pow_one, mul_comm]
  have linear_recurrence_eq_lem_476 : ∀ y, idealDerivDef_2 r' 0 y → χ' y ^ p = φ y := fun y d => e0 y d ▸ h0 y d
  have linear_recurrence_eq_lem_486 : ∀ j, idealDerivDef_2 r 1 (χ' (r' (zmodZmodDef_140 m' V j))) := fun j => e1 j ▸ core_arithmetic_eq_lem_22508 h_le_hyp_7984 (h1 j)
  have g2 : MatrixLinearNs556 r r' χ' 1 := ⟨linear_recurrence_eq_lem_486, matrix_linear_prop_lem_1354 G' R R' linear_recurrence_eq_lem_486 fun b k => (h2 b k).imp fun y q => (e0 y q.1).trans q.2, h3 χ' linear_recurrence_eq_lem_476⟩
  simp only [← e1] at h_step_hyp_47404
  let ψ := (RingEquiv.ofBijective χ' ⟨χ'.injective, submodule_surj_iff_lem.1 g2.2.1⟩).symm
  have core_arithmetic_iff_lem_206 : ∀ y, χ' (ψ.toRingHom y) = y := ψ.symm_apply_apply
  obtain ⟨η, val_fld_3528, h_norm_le_hyp_56, h_norm_le_hyp_86⟩ := bi T m' m V p κ' κ r' r G' G R' R can h_step_hyp_26930 cp ψ.toRingHom ⟨fun i => matrix_linear_eq_lem_12382 R R' g2 ((core_arithmetic_iff_lem_206 _).symm ▸
    core_arithmetic_eq_lem_11858 (m.matrix_linear_mem_lem_1776 i)), submodule_surj_iff_lem.2 ψ.surjective, by
      rw [← g2.2.2, Set.image_image]; exact (Set.image_congr fun y _ => ψ.apply_symm_apply y).trans (Set.image_id _)⟩
  replace h_norm_le_hyp_86 : ∀ i, (χ'.comp r').IsIntegralElem (χ' η * r (zmodZmodDef_140 m V i)) := fun i => by simpa only [map_mul, core_arithmetic_iff_lem_206] using (h_norm_le_hyp_86 i).map χ'
  refine ⟨χ', g2, linear_recurrence_eq_lem_476, h_step_hyp_47404, fun i => (matrix_linear_prop_lem_304 _).2 fun O o => ?_⟩
  rw [← inv_mul_cancel_left₀ ((_root_.map_ne_zero χ').2 val_fld_3528) (r _)]
  refine mul_mem (const G R (core_arithmetic_eq_lem_13248 R g2 h_norm_le_hyp_56) (fun i => (matrix_linear_prop_lem_304 _).2 fun O o => (matrix_linear_prop_lem_304 _).1 (h_norm_le_hyp_86 i) O fun a => ?_) O fun a c => ?_)
    ((matrix_linear_prop_lem_304 _).1 (h_norm_le_hyp_86 i) O o)
  · have := submodule_eq_lem_242 (O := O.toSubring) χ' 1 (fun a c => (g2.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim
      fun b q => q.2 ▸ o b) (fun j => mul_mem ((matrix_linear_prop_lem_304 _).1 (h_step_hyp_47404 j) O o) (one_mem _)) a
    rwa [eval₂_at_one, combinatorics_graph_eq_lem_6178] at this
  · obtain ⟨_, ⟨b, -, rfl⟩, q⟩ := g2.2.2.ge ⟨a, c, rfl⟩
    exact q ▸ o b

end PureShimura.SchemesCurvesNs.P
