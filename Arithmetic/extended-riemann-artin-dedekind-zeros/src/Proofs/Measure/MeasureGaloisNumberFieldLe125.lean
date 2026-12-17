module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldEq18
public import Proofs.Measure.MeasureGaloisNumberFieldLe275
public import Proofs.Measure.MeasureGaloisNumberFieldLt8
public import Proofs.Measure.MeasureGaloisNumberFieldLe47

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem aux_le_lem_1925 {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) - aux_sym_10827 m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs193.aux_le_lem_1925 R <;> assumption

theorem card_le_lem_167 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) : aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply MeasureGaloisNs193.card_le_lem_167 R <;> assumption

theorem dist_le_lem_383 {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a')
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ^ 2 ≤ auxDef_1180 m a a' + sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs193.dist_le_lem_383 R <;> assumption

theorem dist_le_lem_312 {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a')
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ≤ √(auxDef_1180 m a a') + sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs193.dist_le_lem_312 R <;> assumption

theorem dist_le_lem_327 {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a')
    (aux_sym_9233 : AuxNs5212 w sc c B m (a + a')) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 (a + a') q X) (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs60.dist_le_lem_327 R <;> assumption

theorem dist_le_lem_2 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (h_step_21035 : AuxNs5212 w sc c B m (κ • a)) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 (κ • a) q X) (κ • R.aux_sym_3555 a q X) ≤ sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs60.dist_le_lem_2 R <;> assumption

theorem dist_finset_le_of_card_lem_4 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → aux_sym_4209 L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, AuxNs5212 w sc c B m (a i)) (hs : AuxNs5212 w sc c B m (∑ i, a i))
    (aux_sym_11019 : ∀ s : Finset ν, AuxNs5212 w sc c B m (∑ i ∈ s, a i))
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    dist (R.aux_sym_3555 (∑ i, a i) q X) (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs60.dist_finset_le_of_card_lem_4 R <;> assumption

theorem aux_le_lem_4226 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (ha' : AuxNs5212 w sc c B m' a') (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m' q') {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    -(sc.e * sc.T ^ 2) ≤ aux_sym_6129 (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q' X') := by
  apply AuxNs6105.aux_le_lem_4226 R <;> assumption

theorem aux_le_lem_8864 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_9505 w.W Z) := by
  apply AuxNs6105.aux_le_lem_8864 R <;> assumption

theorem aux_le_lem_7872 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_9505 w.W X) - sumDef_210 m a| ≤ sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs56.aux_le_lem_7872 R <;> assumption

theorem aux_le_lem_4232 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (aux_sym_8534 : aux_sym_788) (hB : aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -sumDef_210 m a - sc.e * sc.T ^ 2 ≤ aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_8534.aux_sym_191 w.W) := by
  apply AuxNs6105.aux_le_lem_4232 R <;> assumption

theorem aux_le_lem_1314 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Ω v : ℕ} (h_step_27023 : q = Ω * v) (h_step_54887 : aux_sym_7570 w sc m Ω) :
    aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_9505 w.W fun o => auxDef_12181 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply MeasureGaloisNs56.aux_le_lem_1314 R <;> assumption

end aux_sym_10207.AuxNs205
