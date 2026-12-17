module

public import Proofs.Measure.MeasurePolyZmodDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2337
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure AuxNs4669 (L : OnePoint K → aux_sym_6424 M) (Y : Set (aux_sym_6424 M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → aux_sym_6424 M), (∀ v ∈ C, y (aux_sym_138 p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (aux_sym_138 p v) = ω v) → ∀ s,
      aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • L v ⊞₂ y v) (aux_sym_138 p s) =
        aux_sym_3839 C ω • L (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → aux_sym_5591 (L (aux_sym_138 p s)) (L (aux_sym_138 p s')) y

structure aux_sym_49 (L : OnePoint K → aux_sym_6424 M) (Y : Set (aux_sym_6424 M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → aux_sym_6424 M), (∀ v ∈ C, y (aux_sym_138 p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (aux_sym_138 p v) = ω v) → ∀ s,
      dist (aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • L v ⊞₂ y v) (aux_sym_138 p s))
        (aux_sym_3839 C ω • L (aux_sym_138 p (zmodNnrealFinsetDef_21 C ω s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) y (aux_sym_138 p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + aux_sym_3839 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |aux_sym_6129 y (L (aux_sym_138 p s)) + aux_sym_6129 y (L (aux_sym_138 p s'))| ≤ 2 * aux_sym_2804 y * ε

private theorem aux_le_lem_8034 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem AuxNs4669.aux_lem_14633 {L : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)} (h : ∀ ε > 0, aux_sym_49 p L Y ε) : AuxNs4669 p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (aux_le_lem_8034 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (aux_le_lem_8034 fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem AuxNs4669.approx {L L' : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)} {ε : ℝ} (h : AuxNs4669 p L' Y)
    (aux_sym_3679 : ∀ s, dist (L' (aux_sym_138 p s)) (L (aux_sym_138 p s)) ≤ ε) : aux_sym_49 p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (aux_sym_138 p v) ⊞₂ z) (a • L (aux_sym_138 p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (dist_lem_19 _ _ _ _).trans (by rw [dist_self, add_zero, aux_sym_10020.dist_eq_of_nnreal_lem]; gcongr; exact aux_sym_3679 v)
    have aux_sym_10973 := dist_sum_le_lem_6 p (C.map (aux_sym_138 p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (aux_sym_138 p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at aux_sym_10973
    refine (dist_triangle_left _ _ _).trans (add_le_add (aux_sym_10973.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v aux_sym_6589 => hw v aux_sym_6589 ▸ box _ _ _
  par y hy s s' ne := by
    have aux_sym_10973 : ∀ v, |aux_sym_6129 y (L' (aux_sym_138 p v)) - aux_sym_6129 y (L (aux_sym_138 p v))| ≤ aux_sym_2804 y * ε := fun v =>
      (aux_le_lem_3977 _ _ _).trans (mul_le_mul_of_nonneg_left (aux_sym_3679 v) (aux_sym_6881 y))
    have zero : aux_sym_6129 y (L' (aux_sym_138 p s)) + aux_sym_6129 y (L' (aux_sym_138 p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (aux_sym_10973 s), abs_le.1 (aux_sym_10973 s')]

theorem aux_sym_49.aux_lem_7524 {M' : aux_sym_3844.{0} K} {φ : M.toAuxStruct26.Hom M'.toAuxStruct26}
    {hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A} {L : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)}
    {ε : ℝ} (h : aux_sym_49 p (fun v => aux_sym_3844.aux_decl_926 φ hφ (L v)) (aux_sym_3844.aux_decl_926 φ hφ '' Y) ε) : aux_sym_49 p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (aux_sym_3844.aux_lem_16599 φ hφ).dist_eq]
    simp only [← aux_eq_lem_12801, aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_10195]
    exact h.fibre C _ (fun v aux_sym_6589 => ⟨_, hy v aux_sym_6589, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [aux_sym_3844.aux_eq_lem_15852, aux_sym_3844.aux_eq_lem_15852, aux_sym_2804, ← aux_sym_3844.aux_eq_zero_lem_1355 φ hφ, (aux_sym_3844.aux_lem_16599 φ hφ).dist_eq] at this

theorem AuxNs4669.mono {L : OnePoint K → aux_sym_6424 M} {Y Y' : Set (aux_sym_6424 M)} (h : AuxNs4669 p L Y) (le : Y' ⊆ Y) : AuxNs4669 p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v aux_sym_6589 => le (hy v aux_sym_6589), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem lt_of_zmod_nnreal_lem_2 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    aux_sym_3839 C (fun v => p ^ j * ω v) = p ^ j * aux_sym_3839 C ω ∧
      (0 < aux_sym_3839 C ω → zmodNnrealFinsetDef_21 C (fun v => p ^ j * ω v) = zmodNnrealFinsetDef_21 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨aux_sym_10411, line⟩ := aux_lt_lem_818 C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [aux_sym_10411, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem AuxNs4669.aux_lem_203 {L : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)} (h : AuxNs4669 p L Y) (j : ℕ) :
    AuxNs4669 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨aux_sym_10411, line⟩ := lt_of_zmod_nnreal_lem_2 C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at aux_sym_10411 line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v aux_sym_6589 => by rw [hw v aux_sym_6589]) s, aux_sym_10411, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (aux_sym_3839 C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).aux_lem_238 _
end aux_sym_4249.aux_sym_1256.AuxNs2337
