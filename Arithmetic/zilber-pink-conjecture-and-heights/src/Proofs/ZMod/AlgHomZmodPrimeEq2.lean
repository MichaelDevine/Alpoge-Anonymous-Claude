module
public import Proofs.Polynomial.PolyMatrixDetEq32
import Proofs.Measure.MeasureFilterEnnrealEq10

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_10033 AuxStruct26 aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem alg_hom_zmod_eq_lem_3 (a : ZMod p) : aux_sym_138 (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_3539 : aux_sym_138 (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [alg_hom_zmod_eq_lem_3, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_8146 : aux_sym_138 (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [alg_hom_zmod_eq_lem_3, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_2753 : aux_sym_138 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev aux_decl_114 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_261 : aux_decl_114 K = (aux_decl_114 (ZMod p)).map (aux_sym_138 p) := by
  classical
  ext v
  simp [aux_decl_114, aux_sym_3539, aux_sym_8146, aux_sym_2753]

theorem card_eq_lem_126 (K : Type) [Field K] : (aux_decl_114 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem nnreal_lem_3 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (i : ℕ) :
    AuxNs1729 p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.aux_sym_2786 s s' h).smul _, fun s => ?_⟩
  have h := nnreal_of_zmod_finset_lem p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (aux_sym_138 p s) (aux_decl_114 (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (eq_of_zmod_lem_126 p i s).1, ← zmod_eq_lem_261] at h
  rw [← hL.aux_sym_4357 s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem aux_eq_lem_7071 {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (aux_sym_10283 p (aux_decl_114 K) (fun v => aux_sym_6440.aux_sym_294 (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have h_step_46660 : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := aux_le_lem_2728 p (aux_decl_114 K) (fun v => aux_sym_6440.aux_sym_294 (Λ' v)) (fun v => aux_sym_6440.aux_sym_294 (Λ v)) s
      (fun v _ a => by
    by_cases aux_sym_6589 : v = ((1 : K) : OnePoint K) <;> simp only [Λ', aux_sym_6589, ↓reduceIte, aux_sym_6440.aux_sym_4019] <;>
      split_ifs <;> simp) 1
  rw [eq_of_finset_lem_73 p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [aux_decl_114, Finset.insert_subset_iff])
    (fun v aux_sym_6589 hv' =>
        by simp_all [aux_decl_114, Λ', aux_sym_6440.aux_eq_zero_lem_892]), aux_eq_lem_6162 p _ s (by simp), aux_sym_6440.aux_lem_27740] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← h_step_46660.1, ← h_step_46660.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [aux_sym_6440.aux_sym_4019, hc1]
  · norm_num [aux_sym_6440.aux_sym_4019, hc1]

variable (hM : M.aux_sym_127 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem aux_eq_lem_8947 (s : OnePoint K) :
    aux_sym_10283 p (aux_decl_114 K) (fun v => aux_sym_6440.aux_sym_294 (aux_sym_215 M v)) s = (aux_sym_6440.aux_sym_294 (aux_sym_215 M s)).aux_sym_366 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : aux_sym_215 M (0 : K) ⊔ aux_sym_215 M .infty = ⊤ := aux_sym_7861.aux_eq_lem_10454 (le_of_eq (by
    have := AuxStruct315.aux_sym_4634 (aux_sym_215 M (0 : K)) (aux_sym_215 M .infty)
    rw [aux_eq_lem_1987 h0, aux_sym_7861.val_bot, add_zero] at this
    rw [this]
    change (aux_sym_3472 M).aux_sym_127 = aux_sym_6360 (aux_sym_215 M _) + aux_sym_6360 (aux_sym_215 M _)
    rw [aux_eq_lem_10617 hM, aux_eq_lem_5102 hM, aux_eq_lem_5102 hM]
    norm_num))
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_4019]
    split_ifs with h1 h2
    · rw [← aux_eq_lem_7071 p top s]
      exact (aux_sym_10283 p _ _ s).anti (by linarith : a ≤ 1)
    · have := card_le_of_finset_lem_30 p (aux_decl_114 K) (aux_sym_215 M) (X := auxDef_10394 M) (fun v _ => le_rfl) s
      rw [card_eq_lem_126] at this
      exact le_trans this ((aux_sym_10283 p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [sum_eq_lem_879, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_eq_lem_8348, Finset.sum_congr rfl fun v _ => aux_sym_6440.aux_eq_lem_8348 _]
    change ∑ v ∈ aux_decl_114 K, aux_sym_6360 (aux_sym_215 M v) = aux_sym_6360 (aux_sym_215 M s) + 1 * (aux_sym_3472 M).aux_sym_127
    simp [aux_eq_lem_5102 hM, aux_eq_lem_10617 hM]
    norm_num

omit hM in
def aux_sym_3447 (M : aux_sym_3844.{0} K) (s : OnePoint K) : aux_sym_6424 (aux_sym_3472 M) := aux_sym_8482 (aux_sym_215 M s)

omit [IsAlgClosed K] in
theorem aux_lem_6935 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_6440.aux_sym_9799 (aux_sym_3447 M s) (aux_sym_3447 M s') :=
  aux_lem_24527 (L := AuxNs420 (aux_sym_3472 M)) (aux_eq_lem_10617 hM) (aux_eq_lem_5102 hM s) (aux_eq_lem_5102 hM s') (aux_eq_lem_1987 h)

theorem aux_lem_24902 : AuxNs1729 p (aux_sym_3447 M) := by
  refine ⟨fun s s' h => aux_lem_6935 hM ((aux_sym_138 p).injective.ne h), fun s => ?_⟩
  change aux_sym_10283 p (aux_decl_114 K) (fun v => (aux_sym_6440.aux_sym_294 (aux_sym_215 M v)).aux_sym_366 (-(1 / 2))) _ = _
  rw [sum_eq_lem_288, aux_eq_lem_8947 p hM, aux_sym_6440.aux_eq_lem_752, Finset.sum_const, card_eq_lem_126]
  simp only [aux_sym_3447, aux_sym_8482]
  norm_num

omit [IsAlgClosed K] in
theorem aux_eq_lem_2795 : Indep (Set.range ((auxDef_14113 M).app Unit)) {U | ∃ s a, U = (aux_sym_3447 M s).step a} := by
  refine aux_lem_19911 hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [aux_sym_3447, aux_le_lem_7576]
  split_ifs
  · exact fun x _ => by simp
  · exact aux_lem_6437 f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem aux_lem_12994 (s s' : OnePoint K) (x : aux_sym_6424 M) :
    aux_sym_6440.AuxNs5301 (aux_sym_3447 M s) (aux_sym_3447 M s') (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 x) := fun a => by
  have h t : val ((auxDef_14113 M).app Unit (x.step a) ⊓ aux_sym_215 M t) =
      val ((auxDef_14113 M).app Unit (x.step a)) / 2 := by
    have := aux_eq_lem_9936 (S := (auxDef_14113 M).app Unit (x.step a)) (T := aux_sym_215 M t) (aux_eq_lem_2795 hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [aux_sym_3447, aux_le_lem_7576]; norm_num⟩
    rw [aux_eq_lem_5102 hM] at this
    change aux_sym_6360 _ = aux_sym_6360 _ / 2
    rw [this]
    ring
  exact aux_lem_6124 (h s) (h s')
end aux_sym_4249.aux_sym_1256.AuxNs5076
