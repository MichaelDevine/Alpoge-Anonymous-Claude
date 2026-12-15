module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.ArtinGalois.CoreArithmeticNs144ArtinGalois418
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Polynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.CoreArithmeticNs144

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem coeff_nat_deg_sum_mem_lem_28 {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def mvpolyPolyMvpolyDef_250 (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem mvpoly_poly_mem_lem_52 (n j : ℕ) : Bounded2 (3 * n + 2) (mvpolyPolyMvpolyDef_250 n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), Bounded2 (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : Bounded2 n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 hc (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 (some k)))
      (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 (σ := Option ℕ) none) (k - j))
    exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h1
  have := CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 _ _ h
  exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by simp; omega) this

private theorem mvpoly_poly_coeff_eq_lem_86 {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (mvpolyPolyMvpolyDef_250 p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [coeff_nat_deg_sum_mem_lem_28, mvpolyPolyMvpolyDef_250, map_sum]
  simp [mul_comm, mul_left_comm, mul_assoc]

private theorem artin_galois_prop_lem_1888 {E : ArtinGaloisNs758} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.ConvexMeasureNs1988 g w) :
    E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (hw.2.2 l)⟩

private theorem combinatorics_graph_prop_lem_818 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {E : ArtinGaloisNs758} {g : ℕ} {u v : E.K}
    (hu : AlgOfSize g E.y u) (core_arithmetic_eq_lem_15176 : AlgOfSize g E.y v) : AlgOfSize (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 g).le hu) (hA E g v v core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176).2.2.2.1).2.1

private theorem matrix_linear_le_lem_1138 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem nat_deg_lt_lem_30 {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (IsPolyCoeffNatDegLePred6 : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt IsPolyCoeffNatDegLePred6

private theorem combinatorics_graph_prop_lem_44 {E : ArtinGaloisNs758} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : IsPolynomialRingsPropPred6 E O strict D L b') : IsPolynomialRingsPropPred6 E O strict D L b :=
  fun f hf hs => hD f hf (artin_galois_prop_lem_3028 h hs)

private theorem combinatorics_graph_le_lem_2906 (simple : MatrixLinearNs602) (IsMatrixLePred24 : CoeffValStruct) (sum_ne_zero_of_abs_lem : DerivValStruct) {G : ℕ → ℕ}
    (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (witt_subspace_prop_of_mvpoly_poly_lem_138 : IsPolyCoeffNatDegNeZeroPred4 G) (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs2460 G) (E : ArtinGaloisNs758) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.ConvexMeasureNs1988 g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → IsPolynomialRingsPropPred6 E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, AlgOfSize b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → IsValLePred10 O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, AlgOfSize (G^[k] b) E.y f → IsValLePred10 O strict D f := by
    intro k hk
    refine combinatorics_graph_prop_lem_44 ?_ hD
    rw [← Function.iterate_mul]
    exact hG.core_arithmetic_le_lem_2330 (by nlinarith) le_rfl
  have hD' : IsPolynomialRingsPropPred6 E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have h_le_hyp_14844 : g ≤ G^[5] b := hb.trans (hG.core_arithmetic_le_lem_262 5 b)
  obtain ⟨h_le_hyp_4398, hcoeff⟩ := artin_galois_exists_of_submodule_matrix_lem E b γ c x (artin_galois_prop_lem_1888 hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ artin_galois_prop_lem_418 O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, AlgOfSize (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have h_step_hyp_24142 : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have h_step_hyp_18768 : F.Monic := (minpoly.monic hxi).map _
  have h_le_hyp_9360 : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have h_coeff_eq_hyp_52 : x ∈ F.roots :=
    (mem_roots h_step_hyp_18768.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_step_hyp_53930⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase h_coeff_eq_hyp_52).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, h_step_hyp_53930] at h
    exact (Multiset.nodup_cons.1 h).1
  have h_step_hyp_46990 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_step_hyp_18768
    rwa [h_step_hyp_53930, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_norm_le_hyp_172 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine artin_galois_prop_of_coeff_val_lem simple IsMatrixLePred24 O strict D x R hx0 hxR h_norm_le_hyp_172 fun i j => ?_
    rw [← h_step_hyp_46990]
    exact coeff_prop_of_supp_lem O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (h_step_hyp_24142 i) (h_step_hyp_24142 j)) (combinatorics_graph_prop_lem_818 hG witt_subspace_eq_of_mvpoly_poly_lem_350.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at h_norm_le_hyp_172
  obtain ⟨y₁, h_step_hyp_37346, hy₁⟩ := h_norm_le_hyp_172
  obtain ⟨y₀, h_step_hyp_54144, h_step_hyp_4354⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_step_hyp_37346⟩
  rw [Multiset.mem_toFinset] at h_step_hyp_54144
  have h_eventually_hyp_196 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => h_step_hyp_4354 y (Multiset.mem_toFinset.2 hy)
  have h_ne_hyp_78 : y₀ ≠ x := fun h => hxR (h ▸ h_step_hyp_54144)
  have hlt : O.valuation (x - y₀) < O.valuation x := (h_eventually_hyp_196 y₁ h_step_hyp_37346).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := sum_ne_zero_of_abs_lem E.K O hO x y₀ R h_step_hyp_54144 h_ne_hyp_78 h_eventually_hyp_196
  rw [← h_step_hyp_46990] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have core_arithmetic_exists_lem_828 : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : AlgOfSize (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 core_arithmetic_exists_lem_828
    have hPc : ∀ k, AlgOfSize (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have h_le_hyp_13218 : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (h_le_hyp_9360 ▸ h_le_hyp_4398)
      have hm := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G (G b)) _ _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le (hFc (k + 1))) hm).2.1
    refine witt_subspace_prop_of_mvpoly_poly_lem_138 E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.core_arithmetic_le_lem_262 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := h_le_hyp_9360 ▸ h_le_hyp_4398.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, core_arithmetic_exists_lem_828, ha⟩
  have h_nat_deg_lt_hyp_20 : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) core_arithmetic_exists_lem_828).trans_lt (natDegree_derivative_lt hf1)
  have h_step_hyp_37902 : IsValLePred10 O strict D a :=
    ih (G^[5] b) h_le_hyp_14844 hD' a (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) hsa) hai (by omega)
  set PolynomialRingsNs1066 := F.comp (X + C a) with h_le_hyp_6126
  have h_step_hyp_57624 : PolynomialRingsNs1066 = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [h_le_hyp_6126, h_step_hyp_46990, artin_galois_eq_lem_830]
  have h_eq_hyp_9156 : ∀ i, PolynomialRingsNs1066.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : PolynomialRingsNs1066 = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [h_le_hyp_6126, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, PolynomialRingsNs1066.coeff j ≠ 0 → AlgOfSize (G^[5] b) E.y (PolynomialRingsNs1066.coeff i / PolynomialRingsNs1066.coeff j) := by
    intro i j hj
    have hw : ∀ l, AlgOfSize (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) (hFc k)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ k, Bounded2 (G^[4] b) (mvpolyPolyMvpolyDef_250 F.natDegree k) := by
      intro k
      refine CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (mvpoly_poly_mem_lem_52 _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [h_le_hyp_9360]; omega
        _ ≤ G (G b) := matrix_linear_le_lem_1138 hG _
        _ ≤ G^[4] b := hG.core_arithmetic_le_lem_2330 (i := 2) (by norm_num) le_rfl
    refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, supp_coeff_le_of_mvpoly_poly_lem_80 i, supp_coeff_le_of_mvpoly_poly_lem_80 j, ?_, ?_⟩
    · rw [mvpoly_poly_coeff_eq_lem_86]
      exact hj
    · rw [mvpoly_poly_coeff_eq_lem_86, mvpoly_poly_coeff_eq_lem_86, mul_div_cancel₀ _ hj]
  have h_step_hyp_47066 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 h_ne_hyp_78.symm ((Valuation.zero_iff _).1 hva.symm)
  refine artin_galois_prop_of_val_lem_42 O strict D x a hx0 (hva.trans_lt hlt) ?_ h_step_hyp_37902
  refine artin_galois_prop_of_coeff_val_lem simple IsMatrixLePred24 O strict D (x - a) (R.map fun y => y - a) h_step_hyp_47066 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact h_eventually_hyp_196 y hy
  · rw [← h_step_hyp_57624]
    refine coeff_prop_of_supp_lem O strict D PolynomialRingsNs1066 i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (h_eq_hyp_9156 i) (h_eq_hyp_9156 j)
    obtain ⟨hri, h_nat_deg_le_hyp_66⟩ := nat_deg_lt_lem_30 hai h_nat_deg_lt_hyp_20 hmem
    exact ih (G^[5] b) h_le_hyp_14844 hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem combinatorics_graph_eq_lem_2596 : IsPolynomialRingsEqPred622 := by
  intro simple IsMatrixLePred24 sum_ne_zero_of_abs_lem G G' matrix_eq_zero_lem_168 witt_subspace_eq_of_mvpoly_poly_lem_350 witt_subspace_prop_of_mvpoly_poly_lem_138 artin_galois_exists_of_submodule_matrix_lem E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (artin_galois_exists_of_submodule_matrix_lem E g γ c x hc hxs hx).1
  refine combinatorics_graph_le_lem_2906 simple IsMatrixLePred24 sum_ne_zero_of_abs_lem hG witt_subspace_eq_of_mvpoly_poly_lem_350 witt_subspace_prop_of_mvpoly_poly_lem_138 artin_galois_exists_of_submodule_matrix_lem E O hO c hc strict D (G g) g le_rfl
    (combinatorics_graph_prop_lem_44 ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ jump G g := by
        refine hG.core_arithmetic_le_lem_3712 ?_
        refine hG.up (hG.tensor_liouville_le_lem_8 (i := 2) (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g))
          (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
