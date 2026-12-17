module

public import Proofs.Measure.MeasurePolyMatrixLe4
public import Proofs.Measure.MeasurePolyMatrixEq9
public import Proofs.Measure.MeasurePolyMatrix4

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
theorem aux_sym_3539 : aux_sym_138 (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem aux_sym_8146 : aux_sym_138 (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem aux_sym_2753 : aux_sym_138 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def aux_decl_114 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_eq_lem_126 : (aux_decl_114 p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold aux_decl_114; congr⟩

open Classical in
theorem aux_lem_33235 : (aux_decl_114 p).map (aux_sym_138 (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [aux_decl_114, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    aux_sym_3539, aux_sym_8146, aux_sym_2753, eq_comm]
end AuxNs5259

theorem aux_eq_lem_1219 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) (j : ℕ) :
    ∃ S : AuxNs2888 M, (∀ y, auxDef_1809 L y → ∀ a, S.AuxNs99 (y.step a)) ∧
      (∀ i : ℤ, S.toAuxStruct56.aux_decl_218 i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toAuxStruct56.aux_decl_218 i).linearMapDef_4 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toAuxStruct56.aux_sym_117 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have h_step_41578 : aux_sym_6440.aux_sym_9799 (L (0 : K)) (L OnePoint.infty) :=
    aux_sym_3539 (K := K) p ▸ hL.aux_sym_2786 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : aux_sym_6440.aux_sym_9799 (L (1 : K)) (L OnePoint.infty) :=
    aux_sym_8146 (K := K) p ▸ hL.aux_sym_2786 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : aux_sym_6440.aux_sym_9799 (L (1 : K)) (L (0 : K)) :=
    aux_sym_8146 (K := K) p ▸ aux_sym_3539 (K := K) p ▸ hL.aux_sym_2786 (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).aux_decl_3 {a} = 0 := aux_sym_3539 (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).aux_decl_3 {a} = 0 := aux_sym_8146 (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, aux_sym_472⟩ := aux_lem_31239 h_step_41578 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.aux_decl_218 (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → AuxNs420 M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := aux_le_lem_6345 G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.aux_sym_2126 p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, aux_sym_940⟩ := aux_eq_lem_12430 G P anti (fun i => lt i ▸ o₁.aux_lem_330 (a₁ _))
    (fun i => ge' i ▸ o₂.aux_lem_330 (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.aux_lem_6381
  refine ⟨S, fun y hy a => aux_sym_940 _ (aux_sym_472 _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.aux_iff_lem_110 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.aux_iff_lem_110 _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_le_of_nnreal_lem_5 {L : Type*} [aux_sym_7861 L] {x w : aux_sym_6440 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(aux_sym_127 L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine aux_sym_6440.dist_le_lem_143 (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, aux_sym_6440.aux_sym_3903]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [aux_sym_6440.aux_sym_3903, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem aux_lem_19177 (S : AuxStruct330 M) (a : ℝ) : S.AuxNs99 ((0 : aux_sym_6424 M).step a) := by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (AuxStruct26.Sub.aux_eq_lem_4588 _).le, fun _ => ⟨(AuxStruct26.Sub.aux_eq_lem_4588 _).le, (AuxStruct26.Sub.aux_eq_lem_4588 _).le⟩⟩

theorem eq_of_zmod_lem_189 (S : AuxNs2888 M) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p ((aux_decl_114 p).map (aux_sym_138 p)) S.aux_sym_1808 (aux_sym_138 p s) = S.aux_sym_1808 (aux_sym_138 p s) := by
  obtain ⟨aux_sym_10411, line⟩ := card_lt_lem_24 (aux_decl_114 p) 1 (by norm_num [card_eq_lem_126]) le_rfl
  have one : aux_sym_10664 (aux_decl_114 p) 1 = 1 := NNReal.eq (by rw [aux_sym_10411, card_eq_lem_126]; norm_num)
  have := S.aux_lem_4977 p (aux_decl_114 p) (fun _ => 0) (fun _ _ => aux_lem_19177 _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show aux_sym_3839 _ _ = 1 from one, show zmodNnrealFinsetDef_21 _ _ = id from line (one_pos.trans_eq one.symm), aux_eq_zero_lem_1539] at this
  simpa using this

theorem nnreal_of_zmod_lem_7 (S : AuxNs2888 M) (j : ℕ) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p ((aux_decl_114 p).map (aux_sym_138 p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 v) (aux_sym_138 p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 (aux_sym_138 p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := nnreal_of_zmod_finset_lem p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 v) (aux_sym_138 p s) (aux_decl_114 p) j
  simp only [(eq_of_zmod_lem_126 p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← eq_of_zmod_lem_189 p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem aux_lem_6381 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) (j : ℕ) :
    ∃ S : AuxNs2888 M, (∀ y, auxDef_1809 L y → ∀ a, S.AuxNs99 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 (aux_sym_138 p s)) (L (aux_sym_138 p s)) ≤ 3 / 2 * √M.aux_sym_127 / p ^ j := by
  obtain ⟨S, aux_sym_940, f₀, f₁, f₂⟩ := aux_eq_lem_1219 p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have aux_sym_3679 : ∀ v ∈ (aux_decl_114 p).map (aux_sym_138 (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.aux_sym_1808 v) (L v) ≤ 1 / 2 * √M.aux_sym_127 / p ^ j := fun v aux_sym_6589 => by
    refine (dist_le_of_nnreal_lem_5 pos fun a => ?_).trans_eq (by simp [aux_sym_3844.aux_sym_10508])
    simp only [aux_lem_33235, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    push_cast
    rcases aux_sym_6589 with rfl | rfl | rfl
    · rw [S.aux_eq_lem_3808, AuxStruct56.aux_eq_lem_7741, f₀]
    · rw [S.aux_eq_lem_15108, f₁]
    · rw [S.aux_eq_lem_10382, AuxStruct56.aux_eq_lem_5118, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, aux_sym_940, fun s => ?_⟩
  rw [← nnreal_of_zmod_lem_7, ← hL.aux_sym_4357 s, ← aux_lem_33235 p]
  refine (dist_sum_le_lem_6 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ aux_sym_3679).trans_eq ?_)
  rw [Finset.card_map, card_eq_lem_126, nsmul_eq_mul]
  push_cast
  ring
end aux_sym_4249.aux_sym_1256.AuxNs2337
