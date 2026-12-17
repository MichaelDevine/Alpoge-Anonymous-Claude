module
public import Proofs.Measure.MeasureGaloisNumberField288
public import Proofs.Measure.MeasureNumberFieldNnrealLe
public import Proofs.Galois.GaloisNumberFieldMatrixEq27
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Matrix.MatrixIdealEnnrealEq2
public import Proofs.Measure.MeasureMatrixTendsto15
public import Proofs.Measure.MeasureIntegralFilterLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs5846
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace MeasureGaloisNs183

theorem aux_le_lem_5665 (ν : h.AuxNs3) (p : aux_sym_360 L) {S S' : h.W.M.Sub Unit} (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') :
    (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 S) (ν.n p).pt.1 + (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 S') (ν.n p).pt.1 -
        ((h.aux_sym_7739 p).auxDef_9267 S S').toReal ≤
      (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (S ⊔ S')) (ν.n p).pt.1 +
        (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := GaloisNumberFieldNs91.aux_ne_lem_170 h S S' hS hS' p
  have h_step_31735 : (h.aux_sym_195 p).aux_sym_2528 (S ⊓ S') = (h.aux_sym_195 p).aux_sym_2528 S ⊓ (h.aux_sym_195 p).aux_sym_2528 S' := (h.aux_sym_7739 p).aux_eq_lem_9675 S S'
  rw [h_step_31735]
  exact aux_sym_223.aux_le_lem_8383 ((h.aux_sym_7739 p).fld_288 S).1 ((h.aux_sym_7739 p).fld_288 S').1 ((h.aux_sym_7739 p).fld_288 (S ⊔ S')).1
    (sup_le ((h.aux_sym_7739 p).aux_sym_2528.mono le_sup_left) ((h.aux_sym_7739 p).aux_sym_2528.mono le_sup_right)) hfin (ν.n p).pt.2

theorem aux_le_lem_7155 (p : aux_sym_360 L) {S S' : h.W.M.Sub Unit} (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.aux_sym_7739 p).auxDef_9267 S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).matrix_fld_20 (toAuxStruct4 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.aux_sym_6126 S')
  rw [GaloisNumberFieldNs91.matrix_lem_7, GaloisNumberFieldNs91.matrix_eq_lem_335, (h.res p).aux_sym_1430,
    GaloisNumberFieldNs91.matrix_of_ring_hom_lem_2, GaloisNumberFieldNs91.matrix_eq_lem_335, ← GaloisNumberFieldNs91.matrix_eq_of_ideal_lem] at hc
  have ht := ENNReal.toReal_mono (GaloisNumberFieldNs91.aux_ne_lem_170 h S S' hS hS' p) hc
  rw [aux_sym_3844.aux_eq_lem_6490] at ht
  unfold AuxStruct315.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem aux_lem_2130 (p : aux_sym_360 L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red S)) u + aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red S')) u - ((h.aux_sym_7739 p).auxDef_9267 S S').toReal ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red (S ⊔ S'))) u + aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨aux_sym_9003, -⟩ := aux_le_lem_1863 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, aux_sym_6212⟩ := aux_le_lem_1863 u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have aux_sym_10448 := aux_sym_6440.aux_le_lem_735 u ((h.res p).red S) ((h.res p).red S')
  have m1 := AuxStruct315.aux_sym_4634 ((h.res p).red S) ((h.res p).red S')
  have aux_sym_1112 : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [aux_sym_3844.aux_eq_lem_4150, (h.res p).aux_sym_9838]
    exact aux_sym_3844.aux_eq_lem_14465 S S'
  have hγ := aux_le_lem_7155 h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at aux_sym_6212
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end MeasureGaloisNs183

theorem le_of_finset_lem_8 (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u : ∀ p : aux_sym_360 L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : aux_sym_360 L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (h_step_47938 : ∀ p, (u p).aux_sym_181 = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') :
    aux_sym_4076 h ν s u S + aux_sym_4076 h ν s u S' - 4 ≤ aux_sym_4076 h ν s u (S ⊔ S') + aux_sym_4076 h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : aux_sym_360 L, 0 ≤ h.logCardDef_9 p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have aux_sym_8921 := AuxStruct6.card_sum_le_of_finset_lem h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at aux_sym_8921
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at aux_sym_8921
  have h1 : ∑ p ∈ ν.supp, (h.logCardDef_9 p * (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 S) (ν.n p).pt.1 +
        h.logCardDef_9 p * (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.logCardDef_9 p * (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (S ⊔ S')) (ν.n p).pt.1 +
        h.logCardDef_9 p * (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (S ⊓ S')) (ν.n p).pt.1 +
        h.logCardDef_9 p * ((h.aux_sym_7739 p).auxDef_9267 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (MeasureGaloisNs183.aux_le_lem_5665 h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.logCardDef_9 p * aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red S)) (u p) +
        h.logCardDef_9 p * aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.logCardDef_9 p * aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red (S ⊔ S'))) (u p) +
        h.logCardDef_9 p * aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red (S ⊓ S'))) (u p) +
        h.logCardDef_9 p * ((h.aux_sym_7739 p).auxDef_9267 S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (MeasureGaloisNs183.aux_lem_2130 h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold aux_sym_4076
  linarith

end aux_sym_9833.Field.AuxNs5846
