module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial CombinatoricsGraphPointsNs CombinatoricsGraphNs262

section WittSubspaceWeightsNs4
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def coreArithmeticDef_1302 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_56 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (coreArithmeticDef_1302 G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [coreArithmeticDef_1302, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem coeff_nat_deg_le_of_mvpoly_poly_lem_6 {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (coreArithmeticDef_1302 G u v).natDegree ≤ n ∧ (coreArithmeticDef_1302 G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : coreArithmeticDef_1302 G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [coreArithmeticDef_1302]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end WittSubspaceWeightsNs4

section Points
variable {K : Type} [Field K]

open Classical in
private def mvpolyPolyDef_382 (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def absDef_162 : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem combinatorics_graph_ne_zero_lem_320 (p : Option K) : absDef_162 p ≠ 0 := by
  intro h
  cases p
  · simpa [absDef_162] using congrFun h 0
  · simpa [absDef_162] using congrFun h 1

private theorem combinatorics_graph_ne_zero_lem_272 (p : Option K) : mvpolyPolyDef_382 (absDef_162 p) = p := by
  cases p <;> simp [mvpolyPolyDef_382, absDef_162]

private theorem combinatorics_graph_eq_lem_5090 {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    mvpolyPolyDef_382 (c • x) = mvpolyPolyDef_382 x := by
  by_cases h : x 1 = 0 <;> simp [mvpolyPolyDef_382, h, hc, mul_div_mul_left]

private theorem combinatorics_graph_ne_zero_lem_154 {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • absDef_162 (mvpolyPolyDef_382 x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [mvpolyPolyDef_382, absDef_162, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [mvpolyPolyDef_382, absDef_162, h1, mul_div_cancel₀ _ h1]
    · simp [mvpolyPolyDef_382, absDef_162, h1]

private theorem combinatorics_graph_iff_lem_48 (p q : Option K) :
    abelianHeightsDef_592 (absDef_162 p) (absDef_162 q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [abelianHeightsDef_592, absDef_162, sub_eq_zero]

private theorem combinatorics_graph_iff_lem_112 {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    mvpolyPolyDef_382 x = mvpolyPolyDef_382 y ↔ abelianHeightsDef_592 x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := combinatorics_graph_ne_zero_lem_154 hx
  obtain ⟨b, hb, hyb⟩ := combinatorics_graph_ne_zero_lem_154 hy
  have : abelianHeightsDef_592 x y = a * b * abelianHeightsDef_592 (absDef_162 (mvpolyPolyDef_382 x))
      (absDef_162 (mvpolyPolyDef_382 y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [abelianHeightsDef_592, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, combinatorics_graph_iff_lem_48]
  simp [ha, hb]

private theorem combinatorics_graph_iff_lem_324 {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    mvpolyPolyDef_382 x = some b ↔ x 0 = b * x 1 := by
  have h := combinatorics_graph_iff_lem_112 hx (combinatorics_graph_ne_zero_lem_320 (some b))
  rw [combinatorics_graph_ne_zero_lem_272] at h
  rw [h, abelianHeightsDef_592, sub_eq_zero]
  simp [absDef_162, mul_comm]

end Points

namespace CombinatoricsGraphPointsNs
variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d)

private theorem combinatorics_graph_ne_zero_lem_418 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.abelianHeightsDef_250 x ≠ 0 :=
  fun h => hx (f.val_fld_5852 x fun e => congrFun h e)

private theorem combinatorics_graph_eq_lem_1046 (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.abelianHeightsDef_250 (c • x) = c ^ d • f.abelianHeightsDef_250 x := by
  funext e
  exact WittSubspaceNs82.polynomial_rings_eq_of_mvpoly_poly_lem_662 (f.homogeneous e) c x

private def schemesCurvesDef_512 (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  mvpolyPolyDef_382 (f.abelianHeightsDef_250 (absDef_162 p))

private theorem combinatorics_graph_eq_lem_1154 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    mvpolyPolyDef_382 (f.abelianHeightsDef_250 x) = f.schemesCurvesDef_512 (mvpolyPolyDef_382 x) := by
  obtain ⟨c, hc, hxc⟩ := combinatorics_graph_ne_zero_lem_154 hx
  conv_lhs => rw [hxc, combinatorics_graph_eq_lem_1046, combinatorics_graph_eq_lem_5090 (pow_ne_zero d hc)]
  rfl

private theorem combinatorics_graph_eq_lem_1742 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    mvpolyPolyDef_382 (f.abelianHeightsDef_250^[i] x) = f.schemesCurvesDef_512^[i] (mvpolyPolyDef_382 x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.combinatorics_graph_eq_lem_1154 (polynomial_rings_ne_zero_lem_478 f i hx), ih]

private theorem combinatorics_graph_iff_lem_308 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.schemesCurvesDef_512 (mvpolyPolyDef_382 x) = y ↔ abelianHeightsDef_592 (f.abelianHeightsDef_250 x) (absDef_162 y) = 0 := by
  rw [← f.combinatorics_graph_eq_lem_1154 hx, ← combinatorics_graph_iff_lem_112 (f.combinatorics_graph_ne_zero_lem_418 hx)
    (combinatorics_graph_ne_zero_lem_320 y), combinatorics_graph_ne_zero_lem_272]

private def mvpolyPolyMvpolyDef_352 (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * coreArithmeticDef_1302 (f.form 0) u v - Polynomial.C (w 0) * coreArithmeticDef_1302 (f.form 1) u v

private theorem combinatorics_graph_eq_lem_2352 (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.mvpolyPolyMvpolyDef_352 w u v).eval t = abelianHeightsDef_592 (f.abelianHeightsDef_250 (u + t • v)) w := by
  simp only [mvpolyPolyMvpolyDef_352, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    combinatorics_graph_eq_of_mvpoly_poly_lem_56, abelianHeightsDef_592, abelianHeightsDef_250]
  ring

private theorem coeff_eq_lem_260 (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.mvpolyPolyMvpolyDef_352 w u v).coeff k =
      w 1 * (coreArithmeticDef_1302 (f.form 0) u v).coeff k - w 0 * (coreArithmeticDef_1302 (f.form 1) u v).coeff k := by
  simp [mvpolyPolyMvpolyDef_352]

private theorem nat_deg_eq_lem_64 {w u v : Fin 2 → AlgebraicClosure F}
    (h : abelianHeightsDef_592 (f.abelianHeightsDef_250 v) w ≠ 0) : (f.mvpolyPolyMvpolyDef_352 w u v).natDegree = d := by
  have h0 := coeff_nat_deg_le_of_mvpoly_poly_lem_6 (f.homogeneous 0) u v
  have h1 := coeff_nat_deg_le_of_mvpoly_poly_lem_6 (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [coeff_eq_lem_260, h0.2, h1.2]
    convert h using 1
    simp only [abelianHeightsDef_592, abelianHeightsDef_250]
    ring

private theorem surj_ne_zero_lem_2 (hd : d ≠ 0) : Function.Surjective f.schemesCurvesDef_512 := by
  intro y
  have hw := combinatorics_graph_ne_zero_lem_320 y
  have hn := combinatorics_graph_ne_zero_lem_320 (none : Option (AlgebraicClosure F))
  by_cases h : abelianHeightsDef_592 (f.abelianHeightsDef_250 (absDef_162 none)) (absDef_162 y) = 0
  · refine ⟨none, ?_⟩
    rw [← combinatorics_graph_ne_zero_lem_272 (none : Option (AlgebraicClosure F))]
    exact (f.combinatorics_graph_iff_lem_308 hn y).2 h
  · have IsPolyCoeffNatDegLePred6 := f.nat_deg_eq_lem_64 (u := absDef_162 (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.mvpolyPolyMvpolyDef_352 (absDef_162 y) (absDef_162 (some 0)) (absDef_162 none)) (by
        intro h0
        exact hd (IsPolyCoeffNatDegLePred6.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have core_arithmetic_eq_lem_15176 : absDef_162 (some 0) + t • absDef_162 none = absDef_162 (some t) := by
      funext e; fin_cases e <;> simp [absDef_162]
    rw [Polynomial.IsRoot, combinatorics_graph_eq_lem_2352, core_arithmetic_eq_lem_15176] at ht
    rw [← combinatorics_graph_ne_zero_lem_272 (some t)]
    exact (f.combinatorics_graph_iff_lem_308 (combinatorics_graph_ne_zero_lem_320 _) y).2 ht

end CombinatoricsGraphPointsNs

namespace CombinatoricsGraphPointsNs
variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d)

private theorem poly_nat_deg_eq_lem {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem combinatorics_graph_not_lem_74 [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : IsCombinatoricsGraphEqPred2 f.schemesCurvesDef_512 y₁)
    (h₂ : IsCombinatoricsGraphEqPred2 f.schemesCurvesDef_512 y₂) (h₃ : IsCombinatoricsGraphEqPred2 f.schemesCurvesDef_512 y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.surj_ne_zero_lem_2 (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.surj_ne_zero_lem_2 (by omega) y₂
  set u := absDef_162 x₁
  set v := absDef_162 x₂
  have huv : abelianHeightsDef_592 u v ≠ 0 := by
    rw [Ne, combinatorics_graph_iff_lem_48]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have diff_det_eq_of_matrix_lem_6 : ∀ t s : AlgebraicClosure F,
      abelianHeightsDef_592 (u + t • v) (u + s • v) = (s - t) * abelianHeightsDef_592 u v :=
    fun t s => by simp only [abelianHeightsDef_592, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_step_hyp_45128 : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := diff_det_eq_of_matrix_lem_6 t (t + 1)
    rw [h] at this
    simpa [abelianHeightsDef_592] using this.symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.mvpolyPolyMvpolyDef_352 (absDef_162 y) u v).eval t = 0 ↔ f.schemesCurvesDef_512 (mvpolyPolyDef_382 (u + t • v)) = y := by
    intro y t
    rw [combinatorics_graph_eq_lem_2352, f.combinatorics_graph_iff_lem_308 (h_step_hyp_45128 t)]
  have matrix_linear_le_lem_796 : ∀ y, IsCombinatoricsGraphEqPred2 f.schemesCurvesDef_512 y → ∀ t s : AlgebraicClosure F,
      (f.mvpolyPolyMvpolyDef_352 (absDef_162 y) u v).eval t = 0 → (f.mvpolyPolyMvpolyDef_352 (absDef_162 y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (combinatorics_graph_iff_lem_112 (h_step_hyp_45128 t) (h_step_hyp_45128 s)).1
      (hy _ _ ((witt_subspace_prop_of_mvpoly_poly_lem_138 y t).1 ht) ((witt_subspace_prop_of_mvpoly_poly_lem_138 y s).1 hs))
    rw [diff_det_eq_of_matrix_lem_6] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.schemesCurvesDef_512 x₂ ≠ y → abelianHeightsDef_592 (f.abelianHeightsDef_250 v) (absDef_162 y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← combinatorics_graph_ne_zero_lem_272 x₂]
    exact (f.combinatorics_graph_iff_lem_308 (combinatorics_graph_ne_zero_lem_320 x₂) y).2 h
  have hu : ∀ y, (f.mvpolyPolyMvpolyDef_352 (absDef_162 y) u v).eval 0 = 0 ↔ f.schemesCurvesDef_512 x₁ = y := by
    intro y
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, zero_smul, add_zero, combinatorics_graph_ne_zero_lem_272]
  have c₁ : (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₁) u v).coeff 1 = 0 := by
    have hq := poly_nat_deg_eq_lem (fun t ht => matrix_linear_le_lem_796 y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.nat_deg_eq_lem_64 (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((witt_subspace_prop_of_mvpoly_poly_lem_138 y₂ t).1 ht) hx₂
    rw [← combinatorics_graph_ne_zero_lem_272 x₂, combinatorics_graph_iff_lem_112 (h_step_hyp_45128 t) (combinatorics_graph_ne_zero_lem_320 x₂)] at h2
    apply huv
    rw [← h2]
    simp only [abelianHeightsDef_592, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have h_eq_hyp_1082 := f.nat_deg_eq_lem_64 (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have h_le_hyp_5302 : f.mvpolyPolyMvpolyDef_352 (absDef_162 y₃) u v ≠ 0 := fun h => by
    simp [h] at h_eq_hyp_1082; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (h_eq_hyp_1082.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have h_le_hyp_8702 : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₃) u v).coeff 1 =
      (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := poly_nat_deg_eq_lem (fun t ht => matrix_linear_le_lem_796 y₃ h₃ τ t hτ ht)
    rw [h_eq_hyp_1082, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 h_le_hyp_5302)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 h_le_hyp_8702)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      abelianHeightsDef_592 (absDef_162 y₂) (absDef_162 y₃) * (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₁) u v).coeff 1 +
      abelianHeightsDef_592 (absDef_162 y₃) (absDef_162 y₁) * (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₂) u v).coeff 1 +
      abelianHeightsDef_592 (absDef_162 y₁) (absDef_162 y₂) * (f.mvpolyPolyMvpolyDef_352 (absDef_162 y₃) u v).coeff 1 =
        0 := by
    simp only [coeff_eq_lem_260, abelianHeightsDef_592]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, combinatorics_graph_iff_lem_48]; exact h12) c₃' hrel

end CombinatoricsGraphPointsNs

namespace CombinatoricsGraphPointsNs
variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d)

private theorem poly_iff_lem (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s)) = 0 ↔
      f.schemesCurvesDef_512^[s] (some t) = some (algebraMap F _ β) := by
  have core_arithmetic_eq_lem_15176 : absDef_162 (some t) ≠ 0 := combinatorics_graph_ne_zero_lem_320 _
  rw [abelian_heights_eq_lem_876, ← combinatorics_graph_ne_zero_lem_272 (some t), ← f.combinatorics_graph_eq_lem_1742 core_arithmetic_eq_lem_15176,
    combinatorics_graph_iff_lem_324 (polynomial_rings_ne_zero_lem_478 f s core_arithmetic_eq_lem_15176), ← polynomial_rings_eq_lem_5664 f]
  simp [mvpolyPolyDef_956, absDef_162, sub_eq_zero]

end CombinatoricsGraphPointsNs

private theorem coprime_prop_lem_34 {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace AbelianHeightsNs156

theorem combinatorics_graph_exists_lem_486 : IsAbelianHeightsEqPred1120 := by
  intro h_step_hyp_33556 F _ _ d f β hd h_norm_le_hyp_172
  classical
  have h_step_hyp_61312 : ∃ γ, f.schemesCurvesDef_512^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, h_le_hyp_8336, hγ, coeff_ne_zero_of_val_lem⟩ := h_norm_le_hyp_172
    refine ⟨mvpolyPolyDef_382 γ, ?_, ?_⟩
    · rw [← f.combinatorics_graph_eq_lem_1742 h_le_hyp_8336,
        combinatorics_graph_iff_lem_324 (polynomial_rings_ne_zero_lem_478 f 2 h_le_hyp_8336)]
      exact hγ
    · rwa [Ne, combinatorics_graph_iff_lem_324 h_le_hyp_8336]
  obtain ⟨i, hi, S, hS, hcard⟩ := h_step_hyp_33556 _ f.schemesCurvesDef_512 _ (f.surj_ne_zero_lem_2 (by omega))
    (fun _ _ _ => f.combinatorics_graph_not_lem_74 hd) h_step_hyp_61312 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, CombinatoricsGraphNs644 f.schemesCurvesDef_512 (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ t ∈ T, Polynomial.aeval t (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i)) = 0 :=
    fun t ht => (f.poly_iff_lem β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' coeff_ne_zero_of_val_lem
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact coprime_prop_lem_34 (hint t) (hint t') coeff_ne_zero_of_val_lem
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' coeff_ne_zero_of_val_lem => hcop hq hq' coeff_ne_zero_of_val_lem) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (witt_subspace_prop_of_mvpoly_poly_lem_138 t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.poly_iff_lem β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end AbelianHeightsNs156

end Corollaries
