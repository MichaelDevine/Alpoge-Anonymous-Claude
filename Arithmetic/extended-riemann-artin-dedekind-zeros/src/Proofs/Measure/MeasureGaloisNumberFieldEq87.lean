module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Finset.NnrealFinsetSumEq15
public import Proofs.ZMod.ZmodPrimeNnreal25
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureZmodLog11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance h_step_52799 (E : AuxNs3964 L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem aux_sym_5909 (E : AuxNs3964 L) {j r q : ℕ} (h : j ≤ r) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (ω : aux_sym_1797) (c : E.w.D) :
    E.aux_sym_81 j X ω c = aux_sym_27 E.P j (E.aux_sym_81 r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [AuxNs3964.aux_sym_81, aux_sym_9833.Field.zmodDef_268, aux_sym_27]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def auxDef_7257 (E : AuxNs3964 L) {r : ℕ} (j : ℕ) (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ j) :=
  fun ω c => aux_sym_27 E.P j (V ω c)

theorem aux_eq_lem_5652 (E : AuxNs3964 L) {j r q : ℕ} (h : j ≤ r) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) :
    E.aux_sym_81 j X = auxDef_7257 E j (E.aux_sym_81 r X) :=
  funext fun ω => funext fun c => aux_sym_5909 E h X ω c

theorem aux_iff_lem_951 (E : AuxNs3964 L) {j r : ℕ} (h : j ≤ r) (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (ω ω' : aux_sym_1797) :
    auxDef_7257 E j V ω = auxDef_7257 E j V ω' ↔ ∀ c, ∀ l < j, aux_sym_1611 E.P l (V ω c) = aux_sym_1611 E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => aux_sym_4366.aux_sym_10264 h

def zmodDef_256 (E : AuxNs3964 L) {r : ℕ} (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) : Fin r × E.w.D → aux_sym_1797 → ZMod E.P :=
  fun a ω => aux_sym_1611 E.P (a.1 : ℕ) (V ω a.2)

theorem aux_lem_8970 (E : AuxNs3964 L) {r : ℕ} {V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)} (hU : AuxNs2909 V) :
    AuxNs2909 fun ω a => zmodDef_256 E V a ω := by
  let f : aux_sym_8728 E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => aux_sym_1611 E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' aux_sym_6589 => funext fun c => aux_sym_4366.aux_sym_8638 fun i hi => ?_, ?_⟩
    · exact congrFun aux_sym_6589 (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, aux_sym_9833.Field.aux_sym_8728]
      rw [← pow_mul]
  exact aux_sym_4366.aux_lem_29502 hU hf

theorem log_card_le_lem_28 (E : AuxNs3964 L) {j : ℕ} {Z : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (aux_sym_4249.AuxNs1028.AuxNs1232.log_card_le_lem_12 h).trans (le_of_eq ?_)
  simp only [aux_sym_9833.Field.aux_sym_8728, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def finsetDef_196 (E : AuxNs3964 L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def finsetDef_137 (E : AuxNs3964 L) {r : ℕ} (σ : ℕ → ℝ) (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) : E.w.W.M.F :=
  aux_sym_4518 (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V)

theorem aux_eq_lem_11782 (E : AuxNs3964 L) (σ : ℕ → ℝ) {r q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) :
    E.finsetDef_11 σ r X = finsetDef_137 E σ (E.aux_sym_81 r X) := by
  unfold AuxNs3964.finsetDef_11 finsetDef_137
  refine aux_sym_4366.aux_eq_lem_11186 fun j hj => ?_
  rw [aux_eq_lem_5652 E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem log_finset_le_lem (E : AuxNs3964 L) {r : ℕ} (σ : ℕ → ℝ) {V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : AuxNs2909 V) :
    aux_sym_2804 (finsetDef_137 E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := aux_sym_9833.Field.Ext.aux_lem_6289 E.w.toExt
  have aux_sym_9871 := aux_lem_8970 E hU
  obtain ⟨h_step_36029, hI⟩ := aux_iff_lem_1763.1 aux_sym_9871
  have hx : ∀ a, AuxNs3846 (aux_sym_9505 E.w.W (zmodDef_256 E V a)) ∧ aux_sym_34 (zmodDef_256 E V a) (aux_sym_9505 E.w.W (zmodDef_256 E V a)) :=
    fun a => ⟨aux_lem_13361 (h_step_36029 a).1, aux_sym_9660 (h_step_36029 a).1⟩
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hI hx
  have hF : ∀ j < r, aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V) = aux_sym_4518 (finsetDef_196 E r j) fun a => aux_sym_9505 E.w.W (zmodDef_256 E V a) := by
    intro j hj
    refine eq_of_finset_lem_384 aux_sym_9871 _ fun ω ω' => ?_
    rw [aux_iff_lem_951 E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [finsetDef_196, Finset.mem_filter, Finset.mem_univ, true_and, zmodDef_256]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (aux_sym_4366.aux_lem_24856 h_step_11735).aux_sym_4518 fun a _ => hmem a
  have hloc : ∀ j, Loc (auxDef_7257 E j V) := fun j => Loc.comp hU.1 (fun v c => aux_sym_27 E.P j (v c))
  have h_step_55675 : ∀ a b, a ≤ b → b < r → auxDef_10189 (auxDef_7257 E (a + 1) V) (auxDef_7257 E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (aux_iff_lem_951 E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (aux_iff_lem_951 E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      aux_sym_6129 (aux_sym_9505 E.w.W (auxDef_7257 E (a + 1) V)) (aux_sym_9505 E.w.W (auxDef_7257 E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [aux_sym_876, aux_eq_lem_981 (hloc (b + 1)) (h_step_55675 a b hab hb), min_eq_left hab]
      exact log_card_le_lem_28 E (hloc _)
    · rw [aux_eq_lem_981 (hloc (a + 1)) (h_step_55675 b a hab ha), min_eq_right hab]
      exact log_card_le_lem_28 E (hloc _)
  unfold finsetDef_137
  rw [sum_mem_of_nnreal_finset_lem_5 h_step_11735 _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          aux_sym_6129 (aux_sym_9505 E.w.W (auxDef_7257 E (a + 1) V)) (aux_sym_9505 E.w.W (auxDef_7257 E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← finset_sum_mem_lem_92 σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end aux_sym_10207.AuxNs3964.AuxNs5495

end
