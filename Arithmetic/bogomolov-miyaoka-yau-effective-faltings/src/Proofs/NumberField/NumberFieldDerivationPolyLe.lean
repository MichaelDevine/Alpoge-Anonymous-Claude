module
public import Proofs.NumberField.NumberFieldPolySubmodule2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [aux_sym_6047 k L]

private theorem poly_le_lem_51 {U V : L} {G : k[X][Y]} (aux_sym_7039 : AuxNs2547 U V G) {P : aux_sym_360 k L}
    (hU : P.1 U ≤ 1) : auxDef_1521 k U P ≤ G.natDegree - 1 := by
  have hs := aux_sym_360.aux_lem_12156 P hU
  have aux_sym_706 : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    aux_sym_7039.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.aux_sym_61 (U - algebraMap k L (P.ev U)) := (P.aux_lem_281 aux_sym_706).2 hs
  have hle := finrank_alg_hom_le_lem_2 aux_sym_7039.transcendental P (P.ev U)
  rw [← aux_sym_7039.natDegree_eq] at hle
  have h_step_26621 := (aux_ne_zero_lem_743 P aux_sym_706 (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at h_step_26621
  rw [auxDef_1521, h_step_26621]
  omega

private theorem poly_mem_lem_11 {U V : L} {G : k[X][Y]} (aux_sym_7039 : AuxNs2547 U V G) (hsep : auxDef_12956 k U)
    (hd : AuxNs5989 G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ submoduleDef_147 k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      aux_sym_2217 ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (aux_sym_3308 k U)⁻) := by
  set n := G.natDegree
  set aux_sym_2617 := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := aux_sym_7039.poly_lt_lem
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | aux_sym_8602
  · rw [zero_mul]
    exact zero_mem _
  have h_step_23455 : U ≠ 0 := by
    rintro rfl
    exact aux_sym_7039.transcendental isAlgebraic_zero
  have hV := mem_of_poly_lem_17 h_step_23455 aux_sym_7039.monic hd aux_sym_7039.aeval_eq_zero
  have h_step_52494 := Finsupp.le_def.1 ((aux_iff_lem_1617 hG).1 (mem_of_poly_lem_23 h_step_23455 hV hd.aux_lem_224))
  have h_step_946 := Finsupp.le_def.1 ((aux_iff_lem_1617 aux_sym_8602).1 hh)
  rw [aux_iff_lem_1617 (mul_ne_zero aux_sym_8602 (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := h_step_946 P
  have a2 := h_step_52494 P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, aux_eq_lem_1001, aux_eq_lem_946 hsep] at a1 a2 ⊢
  rw [P.aux_lem_136 aux_sym_8602 (pow_ne_zero _ hG), ← zpow_natCast, P.aux_eq_lem_11419]
  have hneg : (aux_sym_3308 k U)⁻ P = max (-P.aux_sym_61 U) 0 := by
    rw [← aux_eq_lem_1001 (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have aux_sym_7333 : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.aux_sym_61 U := (P.aux_lem_29087 U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := le_of_poly_lem_2 P aux_sym_7039.monic aux_sym_7039.aeval_eq_zero hU
    have h_step_51441 := le_of_poly_lem_13 P hU hV' (derivative G)
    have h_step_2180 : 0 ≤ P.aux_sym_61 aux_sym_2617 := (P.aux_lem_29087 _).2 h_step_51441
    by_cases h_step_52168 : P.1 aux_sym_2617 = 1
    · have h0 := AuxNs6688.eq_zero_of_poly_lem_6 ⟨hU, h_step_52168⟩ aux_sym_7039.monic aux_sym_7039.aeval_eq_zero aux_sym_7039.aux_sym_5582
      rw [h0] at a1
      nlinarith [mul_nonneg aux_sym_7333 h_step_2180]
    · have h_step_46874 : 1 ≤ P.aux_sym_61 aux_sym_2617 := (P.aux_lem_281 hG).2 (lt_of_le_of_ne h_step_51441 h_step_52168)
      have hdx := poly_le_lem_51 aux_sym_7039 hU
      have h_step_14100 : auxDef_1521 k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h_step_14100 hm0, mul_le_mul_of_nonneg_left h_step_46874 aux_sym_7333]
  · have h_step_26936 : P.aux_sym_61 U < 0 := lt_of_not_ge (mt (P.aux_lem_29087 U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (aux_ne_zero_lem_743 P h_step_23455 (Int.cast_ne_zero.2 h_step_26936.ne)).2
    change auxDef_1521 k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg aux_sym_7333 a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.aux_sym_61 U by omega)]

end Local

namespace aux_sym_2482

variable {g d : ℕ} {X : aux_sym_2482 g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem alg_hom_eq_lem_113 (f : Fin 3 → X.K) :
    auxDef_2065 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (auxDef_2065 f) := by
  simp [auxDef_2065]

omit [Fintype α] in
private theorem alg_hom_eq_lem_185 (f : Fin 3 → X.K) :
    auxDef_13601 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (auxDef_13601 f) := by
  simp [auxDef_13601]

private theorem alg_hom_of_poly_lem_11 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.aux_sym_354))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem AuxNs6201.aux_lem_53 (h : X.AuxNs6201 e la G) :
    AuxNs2547 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la))) (algebraMap X.K X.L (auxDef_13601 (auxDef_11738 e la)))
      (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))) ∧
    auxDef_12956 X.aux_sym_354 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la))) ∧
    AuxNs5989 (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))) := by
  have h' : AuxNs5568 _ _ _ := h
  have h1 := h'.aux_sym_3472
  have h2 := h'.aux_sym_4098
  rw [alg_hom_eq_lem_113, alg_hom_eq_lem_185] at h1
  rw [alg_hom_eq_lem_113] at h2
  exact ⟨h1, h2, h'.fld_1937⟩

theorem AuxNs6201.aux_exists_lem_324 (hg : 2 ≤ g) (h : X.AuxNs6201 e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.aux_sym_4787 k) :
    ∃ N, X.PolyStruct (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G k s N := by
  have : CharZero X.aux_sym_354 := charZero_of_injective_algebraMap (algebraMap X.F X.aux_sym_354).injective
  obtain ⟨aux_sym_7039, hsep, hd⟩ := h.aux_lem_53
  obtain ⟨-, h_step_41509, hD0⟩ := h.aux_sym_356
  set u := auxDef_2065 (auxDef_11738 e la)
  set v := auxDef_13601 (auxDef_11738 e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.aux_sym_354)) :=
    Polynomial.map_injective _ (algebraMap X.F X.aux_sym_354).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.poly_eq_lem_2 hg]
  have h_step_17485 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.aux_sym_354)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, alg_hom_of_poly_lem_11]
  have h_step_14076 := alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental
  have hdu := alg_hom_eq_lem_232 X.aux_sym_354 X.L X.transcendental u
  have hh := (aux_iff_lem_1362 h_step_14076 hsep k _).1 (aux_lem_49.1 hs)
  have hw := poly_mem_lem_11 aux_sym_7039 hsep hd (by rw [h_step_17485]; exact (_root_.map_ne_zero _).2 h_step_41509) hk hh
  obtain ⟨q, hq, h_step_8192, h_step_12378⟩ := aux_sym_7039.poly_lt_lem_7 hd hsep hw
  rw [hn] at h_step_8192 h_step_12378
  have aux_sym_11025 : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := aux_sym_7039.aux_eq_lem_5312 (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / aux_sym_1376 X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← h_step_12378, h_step_17485, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (AuxNs5989.aux_lem_51 (algebraMap X.F X.aux_sym_354).injective (hN ▸ h_step_8192)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, aux_sym_11025, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem AuxNs6201.alg_hom_le_of_poly_lem_2 (h : X.AuxNs6201 e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.PolyStruct (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G k s N) (hs : s ≠ 0)
    {P : aux_sym_360 X.aux_sym_354 X.L}
    (hP : AuxNs6688 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la))) (algebraMap X.K X.L (auxDef_13601 (auxDef_11738 e la)))
      (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))) P) :
    0 ≤ P.aux_sym_61 (algebraMap X.K X.L s) + k * auxDef_1521 X.aux_sym_354 (algebraMap X.K X.L X.x) P := by
  obtain ⟨aux_sym_7039, hsep, -⟩ := h.aux_lem_53
  have h_step_14076 := alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [alg_hom_eq_lem_232 X.aux_sym_354 X.L X.transcendental, ← alg_hom_of_poly_lem_11, ← alg_hom_of_poly_lem_11,
    ← derivative_map] at e1
  set aux_sym_2617 := aevalAeval (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la)))
    (algebraMap X.K X.L (auxDef_13601 (auxDef_11738 e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))))
  have hP2 : P.1 aux_sym_2617 = 1 := hP.2
  have h_step_17485 : P.aux_sym_61 aux_sym_2617 = 0 := by simp [aux_sym_360.aux_sym_61, hP2]
  have h_step_49843 : aux_sym_2617 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * aux_sym_2617 ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ h_step_49843)
  rw [← e1] at hr
  have o := congrArg P.aux_sym_61 e1
  rw [P.aux_lem_136 (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.aux_lem_136 ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ h_step_49843), ← zpow_natCast, P.aux_eq_lem_11419, ← zpow_natCast, P.aux_eq_lem_11419, h_step_17485] at o
  have h_step_10895 := (P.aux_lem_29087 _).2 (le_of_poly_lem_13 P hP.1
    (le_of_poly_lem_2 P aux_sym_7039.monic aux_sym_7039.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.aux_sym_354))))
  have hU := AuxNs6688.eq_zero_of_poly_lem_6 hP aux_sym_7039.monic aux_sym_7039.aeval_eq_zero aux_sym_7039.aux_sym_5582
  have aux_sym_1264 := congrArg (· P) (aux_eq_lem_2051 h_step_14076 hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, aux_eq_lem_1001, aux_eq_lem_946 h_step_14076, aux_eq_lem_946 hsep, hU] at aux_sym_1264
  have hD : P.aux_sym_61 (aux_sym_1376 X.aux_sym_354 (algebraMap X.K X.L X.x) (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la)))) =
      -auxDef_1521 X.aux_sym_354 (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem mem_of_poly_lem_20 (h : X.AuxNs6201 e la G) (h' : X.AuxNs6201 e la' G')
    (hcov : X.AuxNs295 e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.PolyStruct (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) G k s N)
    (hN' : X.PolyStruct (auxDef_2065 (auxDef_11738 e la')) (auxDef_13601 (auxDef_11738 e la')) G' k s N') : s ∈ X.aux_sym_4787 k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have h_step_14076 := alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental
  rw [aux_lem_49, submoduleDef_147, aux_iff_lem_1617 ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    aux_eq_lem_1001, aux_eq_lem_946 h_step_14076]
  rcases hcov P with hP | hP
  · exact h.alg_hom_le_of_poly_lem_2 hN hs hP
  · exact h'.alg_hom_le_of_poly_lem_2 hN' hs hP

omit [Fintype α] in
theorem eq_of_submodule_lem_20 (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.aux_sym_4787 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.aux_sym_4787 4) : ∃ t : X.F, s = t • s₀ := by
  have h_step_26873 := submodule_alg_hom_eq_lem_2 (k := X.aux_sym_354) (L := X.L) X.transcendental he
  have aux_sym_8921 : 2 * (aux_sym_2928 X.aux_sym_354 X.L : ℤ) ≤ X.aux_sym_7840.degree := by
    rw [aux_eq_lem_7087 hg, X.aux_sym_9579]
    omega
  set f := s / s₀
  have aux_sym_9274 : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have h_step_52772 (P : aux_sym_360 X.aux_sym_354 X.L) : 0 ≤ P.aux_sym_61 (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, aux_sym_360.aux_sym_61]
    obtain ⟨ε, hε, hε0, h_step_20657⟩ := ne_zero_of_finset_lem_8 aux_sym_8921 {P}
    have h_step_47544 := h_step_20657 P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ aux_sym_2217 (X.aux_sym_7840 - aux_sym_283 P) := by
      by_contra! aux_sym_3246
      have hle : aux_sym_2217 X.aux_sym_7840 ≤ aux_sym_2217 (X.aux_sym_7840 - aux_sym_283 P) := by
        change submoduleDef_147 _ _ 4 ≤ _
        rw [← h_step_26873]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 aux_sym_3246)
      have := Finsupp.le_def.1 ((aux_iff_lem_1617 hε0).1 (hle hε)) P
      simp [aux_eq_lem_1001, h_step_47544] at this
    have hmem : algebraMap X.K X.L (e a) ∈ aux_sym_2217 X.aux_sym_7840 := by
      change _ ∈ submoduleDef_147 _ _ 4
      rw [← h_step_26873]
      exact Submodule.subset_span ⟨a, rfl⟩
    have h_step_13554 : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have h_step_15935 : P.aux_sym_61 (algebraMap X.K X.L (e a)) ≤ -X.aux_sym_7840 P := by
      by_contra! hlt
      apply ha
      rw [aux_iff_lem_1617 h_step_13554, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((aux_iff_lem_1617 h_step_13554).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          aux_eq_lem_1001, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          aux_eq_lem_1001] at this ⊢
        have aux_sym_2202 : (aux_sym_283 P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have aux_sym_8200 : algebraMap X.K X.L (f * e a) ∈ aux_sym_2217 X.aux_sym_7840 := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have h_step_29554 : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at aux_sym_8200
    have := Finsupp.le_def.1 ((aux_iff_lem_1617 (mul_ne_zero h_step_29554 h_step_13554)).1 aux_sym_8200) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, aux_eq_lem_1001,
      P.aux_lem_136 h_step_29554 h_step_13554] at this
    omega
  have h_step_37899 : aux_sym_3308 X.aux_sym_354 (algebraMap X.K X.L f) = 0 :=
    (aux_eq_lem_13734 (Finsupp.le_def.2 fun P => by simpa [aux_eq_lem_1001] using h_step_52772 P)
      (by rw [aux_lem_19154]; simp)).symm
  obtain ⟨c, hc⟩ := alg_hom_iff_lem_55.1 h_step_37899
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine submodule_mem_of_alg_hom_lem_4 (k := X.aux_sym_354) (L := X.L) ?_
    have hc1 : algebraMap X.aux_sym_354 X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [aux_sym_9274, ← ht, smul_one_mul]⟩

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
