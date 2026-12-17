module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation43
public import Proofs.MvPolynomial.MvpolyPolyMatrix117
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs289

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 h hb, he⟩

private theorem poly_finset_mem_lem_9 {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def auxDef_8129 (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem aux_lem_5562 (n j : ℕ) : aux_sym_388 (3 * n + 2) (auxDef_8129 n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), aux_sym_388 (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : aux_sym_388 n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      AuxNs3435.mvpoly_lem_66 (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := AuxNs3435.aux_lem_8754 (AuxNs3435.aux_lem_8754 hc (AuxNs3435.mvpoly_lem_226 (some k)))
      (AuxNs3435.aux_lem_9332 (AuxNs3435.mvpoly_lem_226 (σ := Option ℕ) none) (k - j))
    exact AuxNs3435.aux_sym_6714 (by omega) h1
  have := AuxNs3435.sum_of_mvpoly_lem_2 _ _ h
  exact AuxNs3435.aux_sym_6714 (by simp; omega) this

private theorem mvpoly_poly_eq_lem_36 {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (auxDef_8129 p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [poly_finset_mem_lem_9, auxDef_8129, map_sum]
  simp [mul_comm, mul_left_comm]

private theorem aux_sym_6756 {E : AuxNs1828} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.AuxStruct302 g w) :
    E.AuxStruct302 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => aux_sym_10705 h (hw.2.2 l)⟩

private theorem aux_lem_17213 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : AuxNs32.AuxNs2804 G) {E : AuxNs1828} {g : ℕ} {u v : E.K}
    (hu : aux_sym_9536 g E.y u) (aux_sym_6589 : aux_sym_9536 g E.y v) : aux_sym_9536 (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (aux_sym_10705 (hG.aux_sym_117 g).le hu) (hA E g v v aux_sym_6589 aux_sym_6589).2.2.2.1).2.1

private theorem aux_le_lem_4943 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem poly_lt_of_intermediate_field_lem {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (aux_sym_8921 : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt aux_sym_8921

private theorem of_derivation_lem_12 {E : AuxNs1828} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : derivationDef_5 E O strict D L b') : derivationDef_5 E O strict D L b :=
  fun f hf hs => hD f hf (aux_sym_10705 h hs)

private theorem poly_le_of_derivation_lem (simple : AuxNs1551) (aux_sym_6434 : coeffMultisetProdDef) (aux_sym_3679 : multisetEvalProdDef) {G : ℕ → ℕ}
    (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_5102 : polyCardCoeffDef G) (aux_sym_2099 : AuxNs5400 G) (E : AuxNs1828) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.AuxStruct302 g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → derivationDef_5 E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, aux_sym_9536 b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → auxDef_5298 O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, aux_sym_9536 (G^[k] b) E.y f → auxDef_5298 O strict D f := by
    intro k hk
    refine of_derivation_lem_12 ?_ hD
    rw [← Function.iterate_mul]
    exact hG.aux_sym_3857 (by nlinarith) le_rfl
  have hD' : derivationDef_5 E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have h_step_53896 : g ≤ G^[5] b := hb.trans (hG.aux_sym_582 5 b)
  obtain ⟨h_step_16038, hcoeff⟩ := aux_sym_2099 E b γ c x (aux_sym_6756 hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ of_derivation_lem_35 O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, aux_sym_9536 (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have h_step_21389 : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have h_step_16576 : F.Monic := (minpoly.monic hxi).map _
  have h_step_33338 : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have h_step_47028 : x ∈ F.roots :=
    (mem_roots h_step_16576.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_step_47733⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase h_step_47028).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, h_step_47733] at h
    exact (Multiset.nodup_cons.1 h).1
  have h_step_41516 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_step_16576
    rwa [h_step_47733, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_step_54295 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine of_derivation_coeff_lem simple aux_sym_6434 O strict D x R hx0 hxR h_step_54295 fun i j => ?_
    rw [← h_step_41516]
    exact coeff_of_derivation_poly_lem O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (h_step_21389 i) (h_step_21389 j)) (aux_lem_17213 hG aux_sym_8186.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at h_step_54295
  obtain ⟨y₁, h_step_32971, hy₁⟩ := h_step_54295
  obtain ⟨y₀, h_step_47928, h_step_3824⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_step_32971⟩
  rw [Multiset.mem_toFinset] at h_step_47928
  have h_step_48220 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => h_step_3824 y (Multiset.mem_toFinset.2 hy)
  have h_step_10072 : y₀ ≠ x := fun h => hxR (h ▸ h_step_47928)
  have hlt : O.valuation (x - y₀) < O.valuation x := (h_step_48220 y₁ h_step_32971).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := aux_sym_3679 E.K O hO x y₀ R h_step_47928 h_step_10072 h_step_48220
  rw [← h_step_41516] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have aux_sym_6653 : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : aux_sym_9536 (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 aux_sym_6653
    have hPc : ∀ k, aux_sym_9536 (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact aux_sym_10705 (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have h_step_47642 : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (h_step_33338 ▸ h_step_16038)
      have hm := (aux_sym_8186.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (aux_sym_8186.1 E (G (G b)) _ _ (aux_sym_10705 (hG.aux_sym_117 _).le (hFc (k + 1))) hm).2.1
    refine aux_sym_5102 E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.aux_sym_582 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := h_step_33338 ▸ h_step_16038.trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, aux_sym_6653, ha⟩
  have h_step_28569 : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) aux_sym_6653).trans_lt (natDegree_derivative_lt hf1)
  have h_step_33480 : auxDef_5298 O strict D a :=
    ih (G^[5] b) h_step_53896 hD' a (aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) hsa) hai (by omega)
  set aux_sym_4881 := F.comp (X + C a) with h_step_22058
  have h_step_50993 : aux_sym_4881 = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [h_step_22058, h_step_41516, prod_of_multiset_lem]
  have h_step_52494 : ∀ i, aux_sym_4881.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : aux_sym_4881 = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [h_step_22058, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, aux_sym_4881.coeff j ≠ 0 → aux_sym_9536 (G^[5] b) E.y (aux_sym_4881.coeff i / aux_sym_4881.coeff j) := by
    intro i j hj
    have hw : ∀ l, aux_sym_9536 (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact aux_sym_10705 (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (hFc k)
    have aux_sym_7917 : ∀ k, aux_sym_388 (G^[4] b) (auxDef_8129 F.natDegree k) := by
      intro k
      refine AuxNs3435.aux_sym_6714 ?_ (aux_lem_5562 _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [h_step_33338]; omega
        _ ≤ G (G b) := aux_le_lem_4943 hG _
        _ ≤ G^[4] b := hG.aux_sym_3857 (i := 2) (by norm_num) le_rfl
    refine (aux_sym_8186.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, aux_sym_7917 i, aux_sym_7917 j, ?_, ?_⟩
    · rw [mvpoly_poly_eq_lem_36]
      exact hj
    · rw [mvpoly_poly_eq_lem_36, mvpoly_poly_eq_lem_36, mul_div_cancel₀ _ hj]
  have h_step_41586 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 h_step_10072.symm ((Valuation.zero_iff _).1 hva.symm)
  refine of_derivation_lem_285 O strict D x a hx0 (hva.trans_lt hlt) ?_ h_step_33480
  refine of_derivation_coeff_lem simple aux_sym_6434 O strict D (x - a) (R.map fun y => y - a) h_step_41586 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact h_step_48220 y hy
  · rw [← h_step_50993]
    refine coeff_of_derivation_poly_lem O strict D aux_sym_4881 i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (h_step_52494 i) (h_step_52494 j)
    obtain ⟨hri, h_step_30840⟩ := poly_lt_of_intermediate_field_lem hai h_step_28569 hmem
    exact ih (G^[5] b) h_step_53896 hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem aux_lem_14257 : auxDef_5590 := by
  intro simple aux_sym_6434 aux_sym_3679 G G' aux_sym_5952 aux_sym_8186 aux_sym_5102 aux_sym_2099 E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (aux_sym_2099 E g γ c x hc hxs hx).1
  refine poly_le_of_derivation_lem simple aux_sym_6434 aux_sym_3679 hG aux_sym_8186 aux_sym_5102 aux_sym_2099 E O hO c hc strict D (G g) g le_rfl
    (of_derivation_lem_12 ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ aux_sym_1727 G g := by
        refine hG.aux_le_lem_5661 ?_
        refine hG.up (hG.aux_sym_351 (i := 2) (le_trans (by norm_num) (hG.aux_le_lem_4309 g))
          (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using aux_sym_5952.2 g

end aux_sym_5167.V.AuxNs1934.AuxNs228
