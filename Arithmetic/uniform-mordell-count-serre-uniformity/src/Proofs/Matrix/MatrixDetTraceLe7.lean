module
public import Proofs.Matrix.MatrixDetTrace20

@[expose] public section

namespace AuxNs3019

open Matrix MulAction AuxNs3019.MatrixDetNs3

open scoped MatrixGroups Classical

section Count

private lemma aux_le_lem_8222 {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (h_step_52102 : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have aux_sym_10106 : 6 * c = n + 12 := by omega
  have h_step_25071 : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma aux_le_lem_8209 {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (h_step_52102 : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have h_step_39363 : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨h_step_56128, h_step_28395⟩
  · subst h
    obtain ⟨h1, h2⟩ := aux_le_lem_8222 hs ha hb hc hg h_step_52102
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := aux_le_lem_8222 (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_step_56128 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right h_step_28395 (Nat.zero_le c)]

private lemma aux_le_lem_6775 {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (aux_sym_8664 : 3 ≤ a)
    (h_step_52102 : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨h_step_9279, h_step_39363, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := aux_le_lem_8209 hs ha hb hc hf hg h_step_52102 hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := aux_le_lem_8209 (by omega : b + a + c = n + 2) hb ha hc he hg aux_sym_8664 hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := aux_le_lem_8209 (by omega : c + a + b = n + 2) hc ha hb he hf aux_sym_8664 h_step_52102
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right h_step_9279 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right h_step_39363 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev subgroupZmodDef_2 (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma aux_le_lem_4913 (J : AuxNs6116 G) : subgroupZmodDef_2 G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (eq_of_subgroup_zmod_lem g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma aux_le_lem_4790 (J : AuxNs6116 G) :
    2 ≤ (subgroupZmodDef_2 G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, h_step_41708, aux_sym_5944, hc⟩ := J.2
  have hmem : (⟨h, h_step_41708⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((iff_of_subgroup_zmod_lem _ _).mpr hc)
  have h1 : (subgroupZmodDef_2 G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact aux_sym_5944 (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (subgroupZmodDef_2 G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (aux_le_lem_4913 J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma card_lem_141 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (AuxNs6116 G) + 2 * (subgroupZmodDef_2 G).index =
      Fintype.card (orbitRel.Quotient G (AuxNs6116 G)) * (subgroupZmodDef_2 G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (AuxNs6116 G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (AuxNs6116 G) g) =
      if g ∈ subgroupZmodDef_2 G then Fintype.card (AuxNs6116 G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (AuxNs6116 G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, eq_of_subgroup_zmod_lem g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact card_eq_of_subgroup_zmod_lem hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ subgroupZmodDef_2 G)).card with ha
  set b := (Finset.univ.filter (· ∉ subgroupZmodDef_2 G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (subgroupZmodDef_2 G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (subgroupZmodDef_2 G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have h_step_39571 : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left h_step_39571
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (AuxNs6116 G)) : ℤ)) * hidx

private lemma card_sum_lem_19 : Fintype.card (AuxNs6116 G) =
    ∑ ω : orbitRel.Quotient G (AuxNs6116 G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (AuxNs6116 G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma aux_eq_lem_5251 (J : AuxNs6116 G) :
    (stabilizer G (Quotient.mk (orbitRel G (AuxNs6116 G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma subgroup_zmod_mem_lem (J : AuxNs6116 G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (aux_sym_5952 : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (subgroupZmodDef_2 G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (subgroupZmodDef_2 G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, aux_sym_5952⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma matrix_det_ne_zero_of_subgroup_lem_4
    (aux_sym_4296 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := zmod_eq_of_subgroup_lem (aux_sym_4296 g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma matrix_det_ne_zero_of_card_lem (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : AuxNs6116 G)
    (aux_sym_5952 : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, h_step_41708, aux_sym_5944, hc⟩ := J.2
  set h' : G := ⟨h, h_step_41708⟩
  obtain ⟨c, hc0, h_step_52772, hfix⟩ := iff_of_subgroup_zmod_lem_2 hp hG h' aux_sym_5944
  refine ⟨matrixTraceDef_4 h.1, trace_eq_zero_of_matrix_lem (zmod_ne_zero_lem_30 hp) _,
    det_ne_zero_of_subgroup_zmod_lem hp hG h_step_41708 aux_sym_5944, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((iff_of_subgroup_zmod_lem h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have h_step_43676 : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((iff_of_subgroup_zmod_lem h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp h_step_43676
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (algHomZmodPrimeDef p g).1 with hA
  have hAB : A * (algHomZmodPrimeDef p g)⁻¹.1 = 1 := (algHomZmodPrimeDef p g).mul_inv
  have hBA : (algHomZmodPrimeDef p g)⁻¹.1 * A = 1 := (algHomZmodPrimeDef p g).inv_mul
  have h_step_56076 : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((iff_of_subgroup_zmod_lem g' J).mp (Subtype.ext e))
    · right
      rw [aux_eq_lem_7601] at e
      calc A * J.1 = A * J.1 * (algHomZmodPrimeDef p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := matrixTraceDef_4 (algHomZmodPrimeDef p h).1 with hT
  obtain ⟨d, aux_sym_6653, h_step_11957⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have h_step_17673 := alg_hom_zmod_lem_2 hp h
  rw [h_step_11957, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at h_step_56076
  rcases h_step_56076 with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, h_step_17673, ← alg_hom_zmod_eq_lem_2]
    exact smul_right_injective _ aux_sym_6653 e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, h_step_17673, ← alg_hom_zmod_eq_lem_2]
    exact smul_right_injective _ aux_sym_6653 e

private lemma subgroup_zmod_mem_of_card_lem (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (h_step_15457 : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (h_step_37040 : ∀ J : AuxNs6116 G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (subgroupZmodDef_2 G).index := rfl
  have h_step_42033 := card_lem_141 hp hG
  have hsum := card_sum_lem_19 (G := G)
  have h_step_34659 : ∀ J : AuxNs6116 G, (subgroupZmodDef_2 G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (subgroupZmodDef_2 G).index := fun J => Subgroup.relIndex_mul_index (aux_le_lem_4913 J)
  obtain ⟨c, _, h_step_52772, _⟩ := iff_of_subgroup_zmod_lem_2 hp hG h0 h_step_15457
  set aux_sym_9461 : AuxNs6116 G := ⟨_, h_step_52772⟩
  have aux_sym_6640 : 1 ≤ Fintype.card (orbitRel.Quotient G (AuxNs6116 G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ aux_sym_9461⟩
  have h_step_9506 : 3 * Fintype.card (orbitRel.Quotient G (AuxNs6116 G)) ≤ Fintype.card (AuxNs6116 G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => h_step_37040 ω.out
  have hP2 : 2 * Fintype.card (AuxNs6116 G) ≤
      Fintype.card (orbitRel.Quotient G (AuxNs6116 G)) * (subgroupZmodDef_2 G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := h_step_34659 ω.out
    have h2 := aux_le_lem_4790 ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (AuxNs6116 G)) with hk
  set n := (subgroupZmodDef_2 G).index with hn
  have aux_sym_9068 : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact aux_sym_9068 :
      (Finset.univ : Finset (orbitRel.Quotient G (AuxNs6116 G))).card = 3)
  have h_step_5128 : Fintype.card (AuxNs6116 G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [aux_sym_9068] at h_step_42033
  have hnum := aux_le_lem_6775 (by omega) (h_step_34659 x.out) (h_step_34659 y.out) (h_step_34659 z.out)
    (aux_le_lem_4790 x.out) (aux_le_lem_4790 y.out) (aux_le_lem_4790 z.out)
    (h_step_37040 x.out) (h_step_37040 y.out) (h_step_37040 z.out)
  have h_step_18935 : ∀ J : AuxNs6116 G, (subgroupZmodDef_2 G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (AuxNs6116 G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have aux_sym_5952 := h_step_34659 J
    have h_step_16654 := h_step_37040 J
    rw [← aux_eq_lem_5251 J] at aux_sym_5952 h_step_16654
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at aux_sym_5952 h_step_16654
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (aux_sym_5952.trans (h_step_34659 x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (aux_sym_5952.trans (h_step_34659 y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (aux_sym_5952.trans (h_step_34659 z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases h_step_25692 : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using h_step_25692⟩
    · obtain ⟨c, _, h_step_52772, hfix⟩ := iff_of_subgroup_zmod_lem_2 hp hG ⟨g, hg⟩ h_step_25692
      set J : AuxNs6116 G := ⟨_, h_step_52772⟩
      have aux_sym_5952 : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(subgroupZmodDef_2 G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := aux_le_lem_4790 J; omega, h_step_18935 J⟩, ?_⟩
      exact subgroup_zmod_mem_lem J hg aux_sym_5952

end Count

theorem aux_lem_24176 : matrixDetTraceDef_8 := by
  intro p _ G aux_sym_8215 h_step_7780
  have hp2 : p ≠ 2 := by omega
  by_cases aux_sym_4296 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (matrix_det_ne_zero_of_subgroup_lem_4 aux_sym_4296)
  push Not at aux_sym_4296
  obtain ⟨h0, h_step_5850, h_step_15457⟩ := aux_sym_4296
  by_cases h_step_41736 : ∃ J : AuxNs6116 G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, aux_sym_5952⟩ := h_step_41736
    exact Or.inl (matrix_det_ne_zero_of_card_lem hp2 h_step_7780 J aux_sym_5952)
  · push Not at h_step_41736
    exact Or.inr (subgroup_zmod_mem_of_card_lem hp2 h_step_7780 ⟨h0, h_step_5850⟩ h_step_15457 h_step_41736)

end AuxNs3019
