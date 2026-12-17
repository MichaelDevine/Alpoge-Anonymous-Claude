module
public import Proofs.Measure.MeasureGaloisNumberField335
public import Proofs.Measure.MeasureGaloisNumberFieldEq161
public import Proofs.Measure.MeasureGaloisNumberFieldEq126
public import Proofs.Measure.MeasureGaloisNumberFieldNeZero6
public import Proofs.Galois.GaloisNumberFieldLogEqZero2
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.Galois.GaloisNumberFieldDistEq17
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Galois.GaloisNumberFieldDist27

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace aux_sym_7425
variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753}

theorem aux_lem_31691 (p : aux_sym_360 L) (i : κ × Fin D.N) : auxDef_10189 (D.auxDef_8531 X p i) (X i) := by
  intro o o' h
  simp only [auxDef_8531, auxDef_673, auxDef_2719, AuxNs1686.algHomDef_175, h]

theorem aux_lem_8045 (i : κ × Fin D.N) : auxDef_10189 (D.auxDef_7190 X i) (X i) := by
  intro o o' h
  simp only [auxDef_7190, auxDef_673, auxDef_2719, AuxNs1686.algHomDef_175, h]

theorem aux_lem_6781 (p : aux_sym_360 L) : auxDef_10189 (fun o i => D.auxDef_8531 X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.aux_lem_31691 p i o o' (congrFun h i)

theorem aux_lem_10671 : auxDef_10189 (fun o i => D.auxDef_7190 X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.aux_lem_8045 i o o' (congrFun h i)

theorem aux_lem_22327 (hX : AuxNs2909 fun o i => X i o) : (∀ i, AuxNs2909 (X i)) ∧ AuxNs2970 X := aux_iff_lem_1763.mp hX

theorem aux_lem_32343 (hX : AuxNs2909 fun o i => X i o) (p : aux_sym_360 L) (i : κ × Fin D.N) : Loc (D.auxDef_8531 X p i) :=
  ((D.aux_lem_22327 hX).1 i).1.aux_decl_1006 (D.aux_lem_31691 p i)

theorem aux_lem_11291 (hX : AuxNs2909 fun o i => X i o) (p : aux_sym_360 L) : AuxNs2970 (D.auxDef_8531 X p) :=
  aux_sym_9833.AuxNs2970.aux_lem_11121 (D.aux_lem_22327 hX).2 (D.aux_lem_31691 p)

theorem aux_lem_4702 (hX : AuxNs2909 fun o i => X i o) : Loc fun o i => D.auxDef_7190 X i o :=
  Loc.aux_decl_151 fun i => ((D.aux_lem_22327 hX).1 i).1.aux_decl_1006 (D.aux_lem_8045 i)

open Classical in
theorem aux_lem_16954 (hX : AuxNs2909 fun o i => X i o) (p : aux_sym_360 L) : AuxNs3846 (D.auxDef_9225 X p) := by
  unfold auxDef_9225
  split_ifs
  · exact AuxNs3481.aux_lem_32525 w.toAuxStruct6 _ _ (D.aux_lem_11291 hX p) (D.aux_lem_32343 hX p)
  · exact (aux_lem_13361 (D.aux_lem_4702 hX)).smul _

open Classical in
theorem aux_lem_13887 (hX : AuxNs2909 fun o i => X i o) (p : aux_sym_360 L) : aux_sym_34 (fun o i => X i o) (D.auxDef_9225 X p) := by
  unfold auxDef_9225
  split_ifs
  · exact (AuxNs3481.aux_lem_23852 w.toAuxStruct6 _ _ (D.aux_lem_32343 hX p)).mono (D.aux_lem_6781 p)
  · exact aux_sym_4249.aux_sym_1256.AuxNs4126.of_nnreal_lem_478 ((aux_sym_9660 (D.aux_lem_4702 hX)).mono D.aux_lem_10671) _

open Classical in
theorem aux_lem_25215 (hX : AuxNs2909 fun o i => X i o) (p : aux_sym_360 L) : AuxNs6591 w.toAuxStruct6 (D.auxDef_9225 X p) := by
  unfold auxDef_9225
  split_ifs
  · exact AuxNs3481.aux_lem_32886 w.toAuxStruct6 _ _ (D.aux_lem_11291 hX p) (D.aux_lem_32343 hX p)
  · exact (aux_lem_23461 (D.aux_lem_4702 hX)).smul _

theorem aux_eq_zero_lem_1458 (hX : AuxNs2909 fun o i => X i o) :
    (D.aux_sym_3981 X).aux_sym_181 = 0 ∧ AuxNs3846 (D.aux_sym_3981 X) ∧ aux_sym_34 (fun o i => X i o) (D.aux_sym_3981 X) :=
  ⟨(aux_lem_13361 (D.aux_lem_4702 hX)).aux_sym_181, aux_lem_13361 (D.aux_lem_4702 hX), (aux_sym_9660 (D.aux_lem_4702 hX)).mono D.aux_lem_10671⟩


theorem aux_le_lem_9668 : 1 ≤ D.g.β := (one_le_pow₀ D.fld_1170).trans D.fld_1215

theorem aux_le_lem_8546 : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.fld_2985

theorem aux_lt_lem_742 : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.aux_le_lem_9668]) (by linarith [D.aux_le_lem_8546])

theorem log_card_le_lem_69 : Real.log (Fintype.card (aux_sym_8728 w.D aux_sym_9753)) ≤ D.z := by
  have h : Real.log (Fintype.card (aux_sym_8728 w.D aux_sym_9753)) = (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 := by
    show Real.log (Fintype.card (w.D → ZMod aux_sym_9753)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.log_card_fld_2

theorem aux_le_lem_7300 : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (aux_sym_8728 w.D aux_sym_9753) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.log_card_le_lem_69

open Classical in
theorem sqrt_card_le_lem_11 (hX : AuxNs2909 fun o i => X i o) {p : aux_sym_360 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    aux_sym_2804 (D.auxDef_9225 X p) ≤ min (D.auxDef_821 p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.auxDef_821 p) (D.g.β * D.sc.T) with hm
  have hz := D.aux_le_lem_7300
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have h_step_37984 : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.aux_lem_22327 hX).1 i).H]; exact D.log_card_le_lem_69
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [auxDef_821, if_pos hP]; exact D.fld_1562 p) D.aux_lt_lem_742.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [auxDef_821, if_pos hP]; exact D.aux_sym_842 _ _
      · rcases D.aux_sym_2501 i.1 p with h | h
        · rw [h]; exact D.aux_lt_lem_742.le
        · exact h.2
    have key : aux_sym_2804 (D.auxDef_9225 X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [auxDef_9225, if_pos hP]
      rw [AuxNs3481.aux_lem_30863 w.toAuxStruct6 _ _ (D.aux_lem_11291 hX p) (D.aux_lem_32343 hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.auxDef_8531 X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.auxDef_8531 X p i) ≤ D.z :=
              (aux_le_lem_9674 ((D.aux_lem_22327 hX).1 i).1 (D.aux_lem_31691 p i)).trans (h_step_37984 i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (aux_le_lem_8290 _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.aux_le_lem_9668]) (by linarith [D.aux_le_lem_8546])).trans D.fld_720
    have h_step_38414 : m = D.a₂ := by
      simp only [hm, auxDef_821, if_neg hP, if_pos hQ]; exact min_eq_left D.fld_1901
    have key : aux_sym_2804 (D.auxDef_9225 X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [auxDef_9225, if_neg hP]
      rw [aux_sym_10020.aux_eq_lem_14871, mul_pow, aux_sym_3981, aux_eq_lem_12804 (D.aux_lem_4702 hX), Real.coe_toNNReal _ ha₂, h_step_38414]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.auxDef_7190 X i o) ≤ H (fun o i => X i o) := aux_le_lem_9674 (hX.1) D.aux_lem_10671
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (aux_sym_8728 w.D aux_sym_9753)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.log_card_le_lem_69 (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [h_step_38414]; positivity) two_ne_zero).1 key

open Classical in
theorem sqrt_card_le_lem_5 (hX : AuxNs2909 fun o i => X i o) :
    w.distSumDef (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * (min (D.auxDef_821 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  sum_le_of_finset_lem_30 (D.auxDef_9225 X) _ fun p hp => by
    rw [aux_eq_lem_9758 (D.aux_lem_16954 hX p).aux_sym_181]
    exact D.sqrt_card_le_lem_11 hX hp

open Classical in
theorem ideal_finset_eq_lem_4 (hX : AuxNs2909 fun o i => X i o) {p : aux_sym_360 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    aux_sym_4518 Finset.univ (fun i : κ × Fin D.N => (D.aux_sym_4639 i.1 p).toNNReal • aux_sym_9505 w.W (fun o =>
      (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 1 (fun o => zmodDef_18 (aux_sym_3147 i.1) (X i o)) o),
        auxDef_12181 (D.Ω i.1) (zmodDef_18 (aux_sym_3147 i.1) (X i o)), auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)))) = D.auxDef_9225 X p :=
  MeasureGaloisNs115.ideal_finset_eq_lem_2 D hX hp

open Classical in
theorem ideal_finset_eq_lem_3 (hX : AuxNs2909 fun o i => X i o) {p : aux_sym_360 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    aux_sym_4518 Finset.univ (fun i : κ × Fin D.N => (D.aux_sym_4639 i.1 p).toNNReal • aux_sym_9505 w.W (fun o =>
      (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 D.σ (X i) o), auxDef_12181 (D.Ω i.1) (X i o), ()))) = D.auxDef_9225 X p :=
  AuxNs589.ideal_finset_eq_lem_7 D hX hp

open Classical in
theorem log_card_le_lem_32 (hX : AuxNs2909 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ i : κ × Fin D.N, D.aux_sym_4639 i.1 p * Real.log (Nat.card (D.aux_sym_1782 i.1)) ≤
      aux_sym_2836 (D.ν X) (aux_sym_9505 w.W fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) +
        aux_sym_2836 (D.ν X) (aux_sym_9505 w.W fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)) :=
  MeasureGaloisNs110.log_card_le_lem_49 D hX

end aux_sym_7425
end aux_sym_9833.Field.AuxNs305
