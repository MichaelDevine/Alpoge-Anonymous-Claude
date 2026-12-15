module
public import Proofs.CoreArithmetic.CoreArithmeticModularNsModularMatrixMatrix226

@[expose] public section

namespace Corollaries

open Matrix MulAction Corollaries.CoreArithmeticModularNs

open scoped MatrixGroups Classical

section Count

private lemma combinatorics_graph_le_lem_2400 {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (h_mem_hyp_4052 : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have core_arithmetic_eq_lem_23628 : 6 * c = n + 12 := by omega
  have h_le_hyp_6990 : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma combinatorics_graph_le_lem_2398 {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (h_mem_hyp_4052 : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have h_step_hyp_44570 : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨h_step_hyp_63382, h_le_hyp_7930⟩
  · subst h
    obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_2400 hs ha hb hc hg h_mem_hyp_4052
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_2400 (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_63382 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right h_le_hyp_7930 (Nat.zero_le c)]

private lemma combinatorics_graph_le_lem_1990 {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (polynomial_rings_eq_lem_5864 : 3 ≤ a)
    (h_mem_hyp_4052 : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨h_eq_hyp_1590, h_step_hyp_44570, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := combinatorics_graph_le_lem_2398 hs ha hb hc hf hg h_mem_hyp_4052 hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := combinatorics_graph_le_lem_2398 (by omega : b + a + c = n + 2) hb ha hc he hg polynomial_rings_eq_lem_5864 hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := combinatorics_graph_le_lem_2398 (by omega : c + a + b = n + 2) hc ha hb he hf polynomial_rings_eq_lem_5864 h_mem_hyp_4052
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_1590 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right h_step_hyp_44570 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev IsZmodZmodLePred18 (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma combinatorics_graph_le_lem_1422 (J : ArtinGaloisNs2818 G) : IsZmodZmodLePred18 G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (core_arithmetic_eq_of_zmod_lem_64 g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma combinatorics_graph_le_lem_1378 (J : ArtinGaloisNs2818 G) :
    2 ≤ (IsZmodZmodLePred18 G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, h_step_hyp_47188, IsConvexMeasureExistsPred82, hc⟩ := J.2
  have hmem : (⟨h, h_step_hyp_47188⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((core_arithmetic_iff_of_zmod_lem _ _).mpr hc)
  have h1 : (IsZmodZmodLePred18 G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact IsConvexMeasureExistsPred82 (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (IsZmodZmodLePred18 G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (combinatorics_graph_le_lem_1422 J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma card_eq_lem_576 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (ArtinGaloisNs2818 G) + 2 * (IsZmodZmodLePred18 G).index =
      Fintype.card (orbitRel.Quotient G (ArtinGaloisNs2818 G)) * (IsZmodZmodLePred18 G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (ArtinGaloisNs2818 G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (ArtinGaloisNs2818 G) g) =
      if g ∈ IsZmodZmodLePred18 G then Fintype.card (ArtinGaloisNs2818 G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (ArtinGaloisNs2818 G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, core_arithmetic_eq_of_zmod_lem_64 g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact card_eq_of_zmod_lem_6 hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ IsZmodZmodLePred18 G)).card with ha
  set b := (Finset.univ.filter (· ∉ IsZmodZmodLePred18 G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (IsZmodZmodLePred18 G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (IsZmodZmodLePred18 G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have h_card_lt_hyp_24 : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left h_card_lt_hyp_24
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (ArtinGaloisNs2818 G)) : ℤ)) * hidx

private lemma combinatorics_graph_prop_of_card_sum_lem_6 : Fintype.card (ArtinGaloisNs2818 G) =
    ∑ ω : orbitRel.Quotient G (ArtinGaloisNs2818 G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (ArtinGaloisNs2818 G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma combinatorics_graph_eq_lem_1888 (J : ArtinGaloisNs2818 G) :
    (stabilizer G (Quotient.mk (orbitRel G (ArtinGaloisNs2818 G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma zmod_mem_lem_18 (J : ArtinGaloisNs2818 G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (matrix_eq_zero_lem_168 : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (IsZmodZmodLePred18 G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (IsZmodZmodLePred18 G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, matrix_eq_zero_lem_168⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma matrix_det_zmod_ne_zero_lem_14
    (prop_fld_860 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := zmod_eq_lem_1022 (prop_fld_860 g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma matrix_det_ne_zero_of_card_lem (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : ArtinGaloisNs2818 G)
    (matrix_eq_zero_lem_168 : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, h_step_hyp_47188, IsConvexMeasureExistsPred82, hc⟩ := J.2
  set h' : G := ⟨h, h_step_hyp_47188⟩
  obtain ⟨c, hc0, h_step_hyp_59630, hfix⟩ := core_arithmetic_iff_of_card_zmod_lem hp hG h' IsConvexMeasureExistsPred82
  refine ⟨matrixMatrixDef_226 h.1, core_arithmetic_eq_zero_of_matrix_lem (zmod_ne_zero_lem_142 hp) _,
    det_ne_zero_of_card_zmod_lem hp hG h_step_hyp_47188 IsConvexMeasureExistsPred82, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((core_arithmetic_iff_of_zmod_lem h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have h_val_hyp_268 : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((core_arithmetic_iff_of_zmod_lem h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp h_val_hyp_268
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (zmodPrimeDef_6 p g).1 with hA
  have hAB : A * (zmodPrimeDef_6 p g)⁻¹.1 = 1 := (zmodPrimeDef_6 p g).mul_inv
  have hBA : (zmodPrimeDef_6 p g)⁻¹.1 * A = 1 := (zmodPrimeDef_6 p g).inv_mul
  have h_step_hyp_63322 : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((core_arithmetic_iff_of_zmod_lem g' J).mp (Subtype.ext e))
    · right
      rw [combinatorics_graph_eq_lem_2822] at e
      calc A * J.1 = A * J.1 * (zmodPrimeDef_6 p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := matrixMatrixDef_226 (zmodPrimeDef_6 p h).1 with hT
  obtain ⟨d, core_arithmetic_exists_lem_828, h_le_hyp_3272⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have h_step_hyp_19976 := zmod_eq_lem_1000 hp h
  rw [h_le_hyp_3272, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at h_step_hyp_63322
  rcases h_step_hyp_63322 with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, h_step_hyp_19976, ← zmod_eq_lem_290]
    exact smul_right_injective _ core_arithmetic_exists_lem_828 e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, h_step_hyp_19976, ← zmod_eq_lem_290]
    exact smul_right_injective _ core_arithmetic_exists_lem_828 e

private lemma zmod_exists_of_card_lem (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (h_mem_hyp_1264 : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (h_eq_hyp_6426 : ∀ J : ArtinGaloisNs2818 G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (IsZmodZmodLePred18 G).index := rfl
  have h_eq_hyp_7340 := card_eq_lem_576 hp hG
  have hsum := combinatorics_graph_prop_of_card_sum_lem_6 (G := G)
  have h_ne_hyp_284 : ∀ J : ArtinGaloisNs2818 G, (IsZmodZmodLePred18 G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (IsZmodZmodLePred18 G).index := fun J => Subgroup.relIndex_mul_index (combinatorics_graph_le_lem_1422 J)
  obtain ⟨c, _, h_step_hyp_59630, _⟩ := core_arithmetic_iff_of_card_zmod_lem hp hG h0 h_mem_hyp_1264
  set ConvexMeasureNs1902 : ArtinGaloisNs2818 G := ⟨_, h_step_hyp_59630⟩
  have schemes_curves_mem_lem_272 : 1 ≤ Fintype.card (orbitRel.Quotient G (ArtinGaloisNs2818 G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ ConvexMeasureNs1902⟩
  have h_eq_hyp_1636 : 3 * Fintype.card (orbitRel.Quotient G (ArtinGaloisNs2818 G)) ≤ Fintype.card (ArtinGaloisNs2818 G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => h_eq_hyp_6426 ω.out
  have hP2 : 2 * Fintype.card (ArtinGaloisNs2818 G) ≤
      Fintype.card (orbitRel.Quotient G (ArtinGaloisNs2818 G)) * (IsZmodZmodLePred18 G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := h_ne_hyp_284 ω.out
    have h2 := combinatorics_graph_le_lem_1378 ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (ArtinGaloisNs2818 G)) with hk
  set n := (IsZmodZmodLePred18 G).index with hn
  have prop_fld_1940 : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact prop_fld_1940 :
      (Finset.univ : Finset (orbitRel.Quotient G (ArtinGaloisNs2818 G))).card = 3)
  have h_le_hyp_1400 : Fintype.card (ArtinGaloisNs2818 G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [prop_fld_1940] at h_eq_hyp_7340
  have hnum := combinatorics_graph_le_lem_1990 (by omega) (h_ne_hyp_284 x.out) (h_ne_hyp_284 y.out) (h_ne_hyp_284 z.out)
    (combinatorics_graph_le_lem_1378 x.out) (combinatorics_graph_le_lem_1378 y.out) (combinatorics_graph_le_lem_1378 z.out)
    (h_eq_hyp_6426 x.out) (h_eq_hyp_6426 y.out) (h_eq_hyp_6426 z.out)
  have h_le_hyp_5278 : ∀ J : ArtinGaloisNs2818 G, (IsZmodZmodLePred18 G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (ArtinGaloisNs2818 G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have matrix_eq_zero_lem_168 := h_ne_hyp_284 J
    have h_eq_hyp_2892 := h_eq_hyp_6426 J
    rw [← combinatorics_graph_eq_lem_1888 J] at matrix_eq_zero_lem_168 h_eq_hyp_2892
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at matrix_eq_zero_lem_168 h_eq_hyp_2892
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (matrix_eq_zero_lem_168.trans (h_ne_hyp_284 x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (matrix_eq_zero_lem_168.trans (h_ne_hyp_284 y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (matrix_eq_zero_lem_168.trans (h_ne_hyp_284 z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases h_lt_hyp_1028 : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using h_lt_hyp_1028⟩
    · obtain ⟨c, _, h_step_hyp_59630, hfix⟩ := core_arithmetic_iff_of_card_zmod_lem hp hG ⟨g, hg⟩ h_lt_hyp_1028
      set J : ArtinGaloisNs2818 G := ⟨_, h_step_hyp_59630⟩
      have matrix_eq_zero_lem_168 : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(IsZmodZmodLePred18 G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := combinatorics_graph_le_lem_1378 J; omega, h_le_hyp_5278 J⟩, ?_⟩
      exact zmod_mem_lem_18 J hg matrix_eq_zero_lem_168

end Count

theorem combinatorics_graph_ne_lem_66 : IsMatrixDetPrimeExistsPred4 := by
  intro p _ G prop_fld_1748 h_dvd_hyp_36
  have hp2 : p ≠ 2 := by omega
  by_cases prop_fld_860 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (matrix_det_zmod_ne_zero_lem_14 prop_fld_860)
  push Not at prop_fld_860
  obtain ⟨h0, h_step_hyp_6696, h_mem_hyp_1264⟩ := prop_fld_860
  by_cases h_step_hyp_47216 : ∃ J : ArtinGaloisNs2818 G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_step_hyp_47216
    exact Or.inl (matrix_det_ne_zero_of_card_lem hp2 h_dvd_hyp_36 J matrix_eq_zero_lem_168)
  · push Not at h_step_hyp_47216
    exact Or.inr (zmod_exists_of_card_lem hp2 h_dvd_hyp_36 ⟨h0, h_step_hyp_6696⟩ h_mem_hyp_1264 h_step_hyp_47216)

end Corollaries
