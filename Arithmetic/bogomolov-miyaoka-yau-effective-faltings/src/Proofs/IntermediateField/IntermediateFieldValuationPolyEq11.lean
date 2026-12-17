module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff14
public import Proofs.IntermediateField.IntermediateFieldPolyTrace8

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {x y : L} {G : k[X][Y]}

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem poly_aeval_eq_lem_27 {P : aux_sym_360 k L} (hx : 1 < P.1 x) {q : k[X]} (hq : q ≠ 0) :
    P.1 (aeval x q) = P.1 x ^ q.natDegree := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hc : ∀ i, P.1 (algebraMap k L (q.coeff i)) ≤ 1 := fun i => by
    rcases eq_or_ne (q.coeff i) 0 with h | h
    · simp [h]
    · rw [P.2.2 _ h]
  have htop :
      P.1 (aeval x (monomial q.natDegree (q.coeff q.natDegree))) = P.1 x ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.aux_eq_lem_12141 hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 x ^ i := by gcongr; exact hc i
    _ < _ := by
      rw [one_mul, P.aux_eq_lem_12141 hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hx

theorem poly_exists_lem_5 (hx : auxDef_12956 k x) (htop : adjoin k {x, y} = ⊤)
    (hy : y ∈ aux_sym_2217 (aux_sym_3308 k x)⁻) : ∃ G : k[X][Y], AuxNs2547 x y G ∧ AuxNs5989 G.natDegree G := by
  have hxt := hx.1
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt isAlgebraic_zero
  have := aux_lem_9664 hxt
  have hneg : ∀ P : aux_sym_360 k L, (aux_sym_3308 k x)⁻ P = max (-P.aux_sym_61 x) 0 := fun P => by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, aux_eq_lem_1001]
  have h_step_26621 : ∀ P : aux_sym_360 k L, min (P.aux_sym_61 x) 0 ≤ P.aux_sym_61 y := fun P => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [aux_sym_360.aux_sym_61]
    · have := (aux_iff_lem_1910 hy0).1 hy P
      rw [hneg] at this
      omega
  have hinv : ∀ P : aux_sym_360 k L, P.aux_sym_61 x⁻¹ = -P.aux_sym_61 x := fun P => by
    simpa using P.aux_eq_lem_11419 x (-1)
  have hyi : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  choose q hq using coeff_lem_48 hx y fun P h => by have := h_step_26621 P; omega
  obtain ⟨G, hGf, h_step_49339, h_step_40784⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨q i, (hq i).symm⟩) (minpoly.monic hyi)
  have h_step_9499 : k⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact htop)
  have hP : AuxNs2547 x y G :=
    ⟨hxt, h_step_40784, by rw [← poly_alg_hom_eq_lem_3, hGf]; exact minpoly.aeval k⟮x⟯ y, htop,
      by rw [h_step_49339, ← IntermediateField.adjoin.finrank hyi, h_step_9499, finrank_top']⟩
  refine ⟨G, hP, ?_⟩
  have hK : k⟮x⁻¹⟯ = k⟮x⟯ :=
    le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))
  have aux_sym_1270 : auxDef_12956 k x⁻¹ := ⟨fun h => hxt (IsAlgebraic.inv_iff.1 h), by rw [hK]; exact hx.2⟩
  choose r hr using coeff_lem_48 aux_sym_1270 (y / x) fun P h => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [aux_sym_360.aux_sym_61]
    · rw [div_eq_mul_inv, P.aux_lem_136 hy0 (inv_ne_zero hx0)]
      have := h_step_26621 P; have := hinv P; omega
  have h_step_51707 : ∀ i, algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ (y / x)).coeff i) = aeval x⁻¹ (r i) :=
      fun i => by
    have e := congrArg
      (fun E : IntermediateField k L => ((minpoly E (y / x)).map (algebraMap E L)).coeff i) hK
    simp only [coeff_map] at e
    rw [← e, hr, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hzi : IsIntegral k⟮x⟯ (y / x) := Algebra.IsIntegral.isIntegral _
  have hg : algebraMap k⟮x⟯ L (AdjoinSimple.gen k x) = x := AdjoinSimple.algebraMap_gen k x
  have aux_sym_9897 : (minpoly k⟮x⟯ (y / x)).scaleRoots (AdjoinSimple.gen k x) = minpoly k⟮x⟯ y := by
    refine minpoly.unique k⟮x⟯ y ((monic_scaleRoots_iff _).2 (minpoly.monic hzi)) ?_
      fun p hp hp0 => ?_
    · have := scaleRoots_aeval_eq_zero (r := AdjoinSimple.gen k x) (minpoly.aeval k⟮x⟯ (y / x))
      rwa [hg, mul_div_cancel₀ y hx0] at this
    · rw [degree_scaleRoots]
      refine (minpoly.min k⟮x⟯ (y / x)
        ((monic_scaleRoots_iff (AdjoinSimple.gen k x)⁻¹).2 hp) ?_).trans (degree_scaleRoots p).le
      have := scaleRoots_aeval_eq_zero (r := (AdjoinSimple.gen k x)⁻¹) hp0
      rwa [map_inv₀, hg, inv_mul_eq_div] at this
  have hcoeff : ∀ j, aeval x (G.coeff j) = aeval x⁻¹ (r j) * x ^ (G.natDegree - j) := fun j => by
    have e := congrArg (fun p => algebraMap k⟮x⟯ L (p.coeff j)) aux_sym_9897
    simp only [coeff_scaleRoots, map_mul, map_pow, h_step_51707, hg] at e
    have hn : G.natDegree = (minpoly k⟮x⟯ (y / x)).natDegree := by
      rw [h_step_49339, ← aux_sym_9897, natDegree_scaleRoots]
    rw [hn, e, ← hGf, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      hg]
  obtain ⟨P, hP1⟩ : ∃ P : aux_sym_360 k L, 1 < P.1 x := by
    by_contra! h
    have h0 : (aux_sym_3308 k x)⁻ = 0 := Finsupp.ext fun P => by
      have := (P.aux_lem_29087 x).2 (h P)
      rw [hneg]; simp; omega
    have := finrank_eq_lem_58 hxt
    rw [h0] at this
    simp at this
    exact (Module.finrank_pos (R := k⟮x⟯) (M := L)).ne' (by exact_mod_cast this.symm)
  intro i j hij
  have hj0 : G.coeff j ≠ 0 := fun h => hij (by simp [h])
  have hjn : j ≤ G.natDegree := le_natDegree_of_ne_zero hj0
  have hi := le_natDegree_of_ne_zero hij
  have aux_sym_799 : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hP1.le
  have aux_sym_6589 := poly_aeval_eq_lem_27 hP1 hj0
  rw [hcoeff, map_mul, map_pow] at aux_sym_6589
  have hle : P.1 x ^ (G.coeff j).natDegree ≤ P.1 x ^ (G.natDegree - j) := by
    rw [← aux_sym_6589]
    calc _ ≤ 1 * P.1 x ^ (G.natDegree - j) := by
          gcongr
          simpa using le_of_poly_lem_13 P aux_sym_799 aux_sym_799 (C (r j))
      _ = _ := one_mul _
  rw [P.aux_eq_lem_12141 hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul, nsmul_eq_mul] at hle
  rw [P.aux_eq_lem_12141 hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hP1
  have := le_of_mul_le_mul_right hle hP1
  omega

theorem mem_of_poly_lem_23 (hx : x ≠ 0) (hy : y ∈ aux_sym_2217 (aux_sym_3308 k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : AuxNs5989 m q) : aevalAeval x y q ∈ aux_sym_2217 ((m : ℤ) • (aux_sym_3308 k x)⁻) := by
  have hD : 0 ≤ (aux_sym_3308 k x)⁻ := negPart_nonneg _
  have h1 : x ∈ aux_sym_2217 (aux_sym_3308 k x)⁻ := (aux_iff_lem_1617 hx).2 (by
    rw [← sub_eq_iff_eq_add.1 (posPart_sub_negPart (aux_sym_3308 k x))]; exact posPart_nonneg _)
  rw [hq.aux_eq_lem_6292, aux_decl_932]
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [one_pow, mul_one, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_le_lem_9854 ?_ (aux_mem_lem_1376 (aux_mem_lem_1086 h1 i) (aux_mem_lem_1086 hy j)))
  rw [← add_nsmul, natCast_zsmul]
  exact nsmul_le_nsmul_left hD (by omega)

theorem mem_of_poly_lem_17 (hx : x ≠ 0) (hG : G.Monic) (hd : AuxNs5989 G.natDegree G)
    (h0 : aevalAeval x y G = 0) : y ∈ aux_sym_2217 (aux_sym_3308 k x)⁻ := by
  refine exp_iff_lem_10.2 fun P => ?_
  by_contra hlt
  rw [not_le] at hlt
  set n := G.natDegree
  have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
  rw [P.aux_eq_lem_12141 hy0] at hlt
  have key : ∀ j < n, P.1 (aeval x (G.coeff j) * y ^ j) < P.1 (y ^ n) := by
    intro j hj
    have hc := exp_iff_lem_10.1 (mem_of_poly_lem_23 (y := 0) hx (zero_mem _)
      (of_poly_lem_21 (hd.poly_coeff_le_lem_37 j))) P
    rw [aevalAeval_C, Finsupp.smul_apply, smul_eq_mul] at hc
    rw [WithZero.exp_lt_exp] at hlt
    rw [map_mul, map_pow, map_pow, P.aux_eq_lem_12141 hy0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
    calc _ ≤ WithZero.exp (((n - j : ℕ) : ℤ) * (aux_sym_3308 k x)⁻ P) * WithZero.exp (j • -P.aux_sym_61 y) := by
          gcongr
      _ < _ := ?_
    rw [← WithZero.exp_add, WithZero.exp_lt_exp, nsmul_eq_mul, nsmul_eq_mul]
    have : (0 : ℤ) < ((n - j : ℕ) : ℤ) := by omega
    push_cast [hj.le] at this ⊢
    nlinarith
  have hsum : aevalAeval x y G = (∑ j ∈ Finset.range n, aeval x (G.coeff j) * y ^ j) + y ^ n := by
    conv_lhs => rw [G.as_sum_range' (n + 1) (Nat.lt_succ_self n)]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rw [Finset.sum_range_succ, hG.coeff_natDegree, map_one, one_mul]
  have aux_sym_8036 : P.1 (y ^ n) ≠ 0 := by simp [hy0]
  rw [hsum] at h0
  have := Valuation.map_add_eq_of_lt_left P.1
    (Valuation.map_sum_lt P.1 aux_sym_8036 fun j hj => key j (Finset.mem_range.1 hj))
  rw [add_comm, h0, map_zero] at this
  exact aux_sym_8036 this.symm

end aux_sym_5167.aux_sym_3096

