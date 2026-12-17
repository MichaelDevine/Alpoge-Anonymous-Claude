module

public import Proofs.Matrix.MatrixPrimeEnnrealEq
import Proofs.Measure.MeasureFilterEnnrealEq5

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
theorem aux_sym_3539 : aux_sym_138 (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [alg_hom_zmod_eq_lem_3, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_8146 : aux_sym_138 (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [alg_hom_zmod_eq_lem_3, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem aux_sym_2753 : aux_sym_138 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev aux_decl_114 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_261 : aux_decl_114 K = (aux_decl_114 (ZMod p)).map (aux_sym_138 p) := by
  classical
  rw [aux_decl_114, aux_decl_114, Finset.map_insert, Finset.map_insert, Finset.map_singleton, aux_sym_3539, aux_sym_8146, aux_sym_2753]

theorem card_eq_lem_126 (K : Type) [Field K] : (aux_decl_114 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem nnreal_lem_3 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (i : ℕ) :
    AuxNs1729 p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  aux_sym_2786 s s' h := aux_lem_20007 (hL.aux_sym_2786 s s' h) _
  aux_sym_4357 s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := nnreal_of_zmod_finset_lem p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (aux_sym_138 p s) (aux_decl_114 (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (eq_of_zmod_lem_126 p i s).1, ← zmod_eq_lem_261] at h
    rw [← hL.aux_sym_4357 s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem aux_eq_lem_7071 {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (aux_sym_10283 p (aux_decl_114 K) (fun v => aux_sym_6440.aux_sym_294 (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → aux_sym_6424 M := fun v => if v = (1 : K) then 0 else aux_sym_6440.aux_sym_294 (Λ v)
  have drop : aux_sym_10283 p (aux_decl_114 K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← aux_eq_lem_6162 p z s (by simp)]
    exact eq_of_finset_lem_73 p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (aux_le_lem_2728 p (aux_decl_114 K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, aux_sym_6440.aux_eq_lem_8024, aux_sym_6440.aux_eq_lem_13615] using aux_sym_6440.aux_le_lem_6193 (z (0 : K)) (z .infty) 1 0
    · simpa [z, aux_sym_6440.aux_eq_lem_8024, aux_sym_6440.aux_eq_lem_13615] using aux_sym_6440.aux_le_lem_6193 (z (0 : K)) (z .infty) 0 1
  · by_cases aux_sym_6589 : v = (1 : K)
    · simp only [z, aux_sym_6589, ite_true, aux_sym_6440.aux_sym_8603, aux_sym_6440.aux_sym_4019]
      split_ifs <;> simp
    · simp [z, aux_sym_6589]

variable (hM : M.aux_sym_127 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem aux_eq_lem_8947 (s : OnePoint K) :
    aux_sym_10283 p (aux_decl_114 K) (fun v => aux_sym_6440.aux_sym_294 (aux_sym_215 M v)) s = (aux_sym_6440.aux_sym_294 (aux_sym_215 M s)).aux_sym_366 1 := by
  have sup : aux_sym_215 M (0 : K) ⊔ aux_sym_215 M .infty = ⊤ := aux_sym_7861.aux_eq_lem_10454 <| by
    have := aux_eq_lem_14465 (aux_sym_215 M (0 : K)) (aux_sym_215 M .infty)
    rw [aux_eq_lem_1987 (by simp), aux_eq_zero_lem_1398, aux_eq_lem_5102 hM, aux_eq_lem_5102 hM] at this
    change (aux_sym_3472 M).aux_sym_127 ≤ aux_sym_6360 _
    rw [aux_eq_lem_10617 hM]
    linarith
  refine (aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) ?_).symm
  · rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_4019]
    split_ifs with h₁ h₂
    · exact (aux_eq_lem_7071 p sup s).ge.trans (aux_sym_6440.anti _ (by linarith))
    · refine (card_le_of_finset_lem_30 p (aux_decl_114 K) (aux_sym_215 M) (fun _ _ => le_rfl) s).trans (aux_sym_6440.anti _ ?_)
      rw [card_eq_lem_126]
      push_cast
      linarith
    · exact bot_le
  · have : aux_sym_4249.aux_sym_127 ((aux_sym_3472 M).Sub Unit) = 1 := aux_eq_lem_10617 hM
    simp only [sum_eq_lem_879, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_eq_lem_8348, aux_eq_lem_4150, aux_eq_lem_5102 hM, this, Finset.sum_const, card_eq_lem_126]
    norm_num

omit hM in
def aux_sym_3447 (M : aux_sym_3844.{0} K) (s : OnePoint K) : aux_sym_6424 (aux_sym_3472 M) := aux_sym_8482 (aux_sym_215 M s)

omit [IsAlgClosed K] in
theorem aux_lem_6935 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_6440.aux_sym_9799 (aux_sym_3447 M s) (aux_sym_3447 M s') :=
  aux_lem_24527 (L := AuxNs420 (aux_sym_3472 M)) (aux_eq_lem_10617 hM) (aux_eq_lem_5102 hM s) (aux_eq_lem_5102 hM s') (aux_eq_lem_1987 h)

theorem aux_lem_24902 : AuxNs1729 p (aux_sym_3447 M) where
  aux_sym_2786 s s' h := aux_lem_6935 hM ((aux_sym_138 p).injective.ne h)
  aux_sym_4357 s := by
    refine (sum_eq_lem_288 p (aux_decl_114 K) (fun v => aux_sym_6440.aux_sym_294 (aux_sym_215 M v)) (aux_sym_138 p s) fun _ => -(1 / 2)).trans ?_
    rw [aux_eq_lem_8947 p hM, aux_sym_6440.aux_eq_lem_752, Finset.sum_const, card_eq_lem_126, aux_sym_3447, aux_sym_8482]
    norm_num

omit [IsAlgClosed K] in
theorem aux_eq_lem_2795 : Indep (Set.range ((auxDef_14113 M).app Unit)) {U | ∃ s a, U = (aux_sym_3447 M s).step a} := by
  refine aux_lem_19911 hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [aux_sym_3447, aux_le_lem_7576]
  split_ifs
  · exact fun _ _ => trivial
  · exact aux_lem_6437 f s
  · exact (AuxNs457.bot (𝒰 := ∅) Unit).aux_sym_940 (by simp)

omit [IsAlgClosed K] in
theorem aux_lem_12994 (s s' : OnePoint K) (x : aux_sym_6424 M) :
    aux_sym_6440.AuxNs5301 (aux_sym_3447 M s) (aux_sym_3447 M s') (aux_decl_926 (auxDef_14113 M) aux_eq_lem_1251 x) := fun a => by
  have meet : ∀ s, val (L := (aux_sym_3472 M).Sub Unit) ((auxDef_14113 M).app Unit (x.step a) ⊓ aux_sym_215 M s) =
      val (L := (aux_sym_3472 M).Sub Unit) ((auxDef_14113 M).app Unit (x.step a)) / 2 := fun s => by
    have := aux_eq_lem_9936 (aux_eq_lem_2795 hM) ⟨x.step a, rfl⟩ (T := aux_sym_215 M s) ⟨s, 0, by simp [aux_sym_3447, aux_le_lem_7576]⟩
    rw [aux_eq_lem_4150, aux_eq_lem_4150, this, aux_eq_lem_5102 hM]
    ring
  exact aux_lem_6124 (meet s) (meet s')
end aux_sym_4249.aux_sym_1256.AuxNs5076
