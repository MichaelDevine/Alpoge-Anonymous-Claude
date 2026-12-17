module
public import Proofs.Measure.MeasurePolyMatrixLe9
public import Proofs.Measure.MeasurePolyMatrixEq21
public import Proofs.Measure.MeasurePolyMatrix12

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2337
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section AuxNs5259
omit [CharP K p] [IsAlgClosed K]
theorem aux_sym_3539 : aux_sym_138 (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem aux_sym_8146 : aux_sym_138 (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem aux_sym_2753 : aux_sym_138 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def aux_decl_114 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_eq_lem_126 : (aux_decl_114 p).card = 3 := by
  simp [aux_decl_114]

open Classical in
theorem aux_lem_33235 : (aux_decl_114 p).map (aux_sym_138 (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [aux_decl_114, aux_sym_3539, aux_sym_8146, aux_sym_2753]
end AuxNs5259

theorem aux_eq_lem_1219 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) (j : ℕ) :
    ∃ S : AuxNs2888 M, (∀ y, auxDef_1809 L y → ∀ a, S.AuxNs99 (y.step a)) ∧
      (∀ i : ℤ, S.toAuxStruct56.aux_decl_218 i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toAuxStruct56.aux_decl_218 i).linearMapDef_4 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toAuxStruct56.aux_sym_117 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := aux_sym_3539 (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := aux_sym_8146 (K := K) p ▸ ha (1 : ZMod p)
  have h_step_41578 := aux_sym_3539 (K := K) p ▸ hL.aux_sym_2786 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := aux_sym_8146 (K := K) p ▸ hL.aux_sym_2786 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have h_step_1494 := aux_sym_3539 (K := K) p ▸ aux_sym_8146 (K := K) p ▸ hL.aux_sym_2786 (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, aux_sym_472⟩ := aux_lem_31239 h_step_41578
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have aux_sym_9148 := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.aux_sym_2126 p ha j G fun i => ⟨ge i, aux_sym_9148 i⟩
  obtain ⟨k₁, k₂⟩ := aux_le_lem_6345 G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, h_step_50900, hu, hst⟩ := aux_eq_lem_12430 G P anti (fun i => by rw [aux_sym_9148]; exact o₁.aux_lem_330 (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact h_step_1494.aux_lem_330 (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.aux_lem_6381
  subst h_step_50900
  refine ⟨S', fun y hy a => hst _ (fun i => aux_sym_472 _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, aux_sym_9148⟩
  · rw [aux_sym_9148]
    exact (o₁.aux_iff_lem_110 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (h_step_1494.aux_iff_lem_110 _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_le_of_nnreal_lem_5 {L : Type*} [aux_sym_7861 L] {x w : aux_sym_6440 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(aux_sym_127 L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (aux_sym_6440.dist_le_lem_143 (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, aux_sym_6440.aux_sym_3903]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem aux_lem_19177 (S : AuxStruct330 M) (a : ℝ) : S.AuxNs99 ((0 : aux_sym_6424 M).step a) := by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs <;> simp [AuxStruct330.AuxNs99, Stab, AuxStruct26.Sub.aux_eq_lem_4588]

theorem eq_of_zmod_lem_189 (S : AuxNs2888 M) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p ((aux_decl_114 p).map (aux_sym_138 p)) S.aux_sym_1808 (aux_sym_138 p s) = S.aux_sym_1808 (aux_sym_138 p s) := by
  have h := S.aux_lem_4977 p (aux_decl_114 p) (fun _ => 0) (fun _ _ a => aux_lem_19177 S.toAuxStruct330 a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := card_lt_lem_24 (aux_decl_114 p) 1 (by norm_num [card_eq_lem_126]) le_rfl
  have d₁ : aux_sym_3839 (aux_decl_114 p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [card_eq_lem_126] at d; exact d
  rw [d₁, show zmodNnrealFinsetDef_21 (aux_decl_114 p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show aux_sym_10664 (aux_decl_114 p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, aux_sym_4274, aux_eq_zero_lem_1539, id_eq] using h

theorem nnreal_of_zmod_lem_7 (S : AuxNs2888 M) (j : ℕ) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p ((aux_decl_114 p).map (aux_sym_138 p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 v) (aux_sym_138 p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 (aux_sym_138 p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := nnreal_of_zmod_finset_lem p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 v) (aux_sym_138 p s) (aux_decl_114 p) j
  simp only [smul_inv_smul₀ hq, (eq_of_zmod_lem_126 p j s).1, eq_of_zmod_lem_189] at h
  rw [h, inv_smul_smul₀ hq]

theorem aux_lem_6381 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) (j : ℕ) :
    ∃ S : AuxNs2888 M, (∀ y, auxDef_1809 L y → ∀ a, S.AuxNs99 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 (aux_sym_138 p s)) (L (aux_sym_138 p s)) ≤ 3 / 2 * √M.aux_sym_127 / p ^ j := by
  obtain ⟨S, aux_sym_940, ge, u, lt⟩ := aux_eq_lem_1219 p hL ha j
  refine ⟨S, aux_sym_940, fun s => ?_⟩
  have flag : ∀ x w : aux_sym_6424 M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.aux_sym_127 / p ^ j := fun x w hw => by
    have := dist_le_of_nnreal_lem_5 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show aux_sym_127 (AuxNs420 M) = M.aux_sym_127 from aux_sym_3844.aux_sym_10508, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (aux_decl_114 p).map (aux_sym_138 (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 v) (L v) ≤ 1 / 2 * √M.aux_sym_127 / p ^ j := fun v aux_sym_6589 => by
    simp only [aux_lem_33235, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.aux_eq_lem_3808]; exact ge _
    · rw [S.aux_eq_lem_15108, u]
    · rw [S.aux_eq_lem_10382]
      show S.toAuxStruct56.aux_sym_117 (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.aux_sym_4357 s
  rw [← aux_lem_33235 (K := K) p] at e₂
  rw [← nnreal_of_zmod_lem_7, ← e₂]
  refine (dist_sum_le_lem_6 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, card_eq_lem_126, nsmul_eq_mul]
  push_cast
  ring
end aux_sym_4249.aux_sym_1256.AuxNs2337
