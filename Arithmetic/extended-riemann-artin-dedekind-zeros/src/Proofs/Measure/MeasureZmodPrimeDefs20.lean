module
public import Proofs.Measure.MeasurePolyZmodDefs2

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

variable {p}

private theorem aux_le_lem_8034 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem AuxNs4669.aux_lem_14633 {L : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)} (h : ∀ ε > 0, aux_sym_49 p L Y ε) : AuxNs4669 p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (aux_le_lem_8034 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (aux_le_lem_8034 fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem AuxNs4669.approx {L L' : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)} {ε : ℝ} (h : AuxNs4669 p L' Y)
    (aux_sym_3679 : ∀ s, dist (L' (aux_sym_138 p s)) (L (aux_sym_138 p s)) ≤ ε) : aux_sym_49 p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (aux_sym_138 p t) ⊞₂ z) (a • L (aux_sym_138 p t) ⊞₂ z) ≤ a * ε := by
    refine (aux_sym_10020.dist_lem_19 _ z _ z).trans ?_
    rw [dist_self, add_zero, aux_sym_10020.dist_eq_of_nnreal_lem]
    gcongr
    exact aux_sym_3679 t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => w v • L' v ⊞₂ y v) (aux_sym_138 p s))).trans
      (add_le_add ((dist_sum_le_lem_6 p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v aux_sym_6589
      simpa [hw v aux_sym_6589] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |aux_sym_6129 y (L' (aux_sym_138 p t)) - aux_sym_6129 y (L (aux_sym_138 p t))| ≤ aux_sym_2804 y * ε :=
      (aux_le_lem_3977 _ _ _).trans (mul_le_mul_of_nonneg_left (aux_sym_3679 t) (aux_sym_6881 y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem aux_sym_49.aux_lem_7524 {M' : aux_sym_3844.{0} K} {φ : M.toAuxStruct26.Hom M'.toAuxStruct26}
    {hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A} {L : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)}
    {ε : ℝ} (h : aux_sym_49 p (fun v => aux_sym_3844.aux_decl_926 φ hφ (L v)) (aux_sym_3844.aux_decl_926 φ hφ '' Y) ε) : aux_sym_49 p L Y ε := by
  have iso := aux_sym_3844.aux_lem_16599 φ hφ
  have hn y : aux_sym_2804 (aux_sym_3844.aux_decl_926 φ hφ y) = aux_sym_2804 y := by
    simpa [aux_sym_2804, aux_sym_3844.aux_eq_zero_lem_1355] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← aux_sym_3844.aux_sym_10195, ← aux_sym_3844.aux_sym_1736, aux_eq_lem_12801, iso.dist_eq] using
      h.fibre C (fun v => aux_sym_3844.aux_decl_926 φ hφ (y v)) (fun v aux_sym_6589 => ⟨_, hy v aux_sym_6589, rfl⟩) ω w hw s
  · simpa only [aux_sym_3844.aux_eq_lem_15852, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem AuxNs4669.mono {L : OnePoint K → aux_sym_6424 M} {Y Y' : Set (aux_sym_6424 M)} (h : AuxNs4669 p L Y) (le : Y' ⊆ Y) : AuxNs4669 p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v aux_sym_6589 => le (hy v aux_sym_6589), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem lt_of_zmod_nnreal_lem_2 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    aux_sym_3839 C (fun v => p ^ j * ω v) = p ^ j * aux_sym_3839 C ω ∧
      (0 < aux_sym_3839 C ω → zmodNnrealFinsetDef_21 C (fun v => p ^ j * ω v) = zmodNnrealFinsetDef_21 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := aux_lt_lem_818 (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem AuxNs4669.aux_lem_203 {L : OnePoint K → aux_sym_6424 M} {Y : Set (aux_sym_6424 M)} (h : AuxNs4669 p L Y) (j : ℕ) :
    AuxNs4669 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).aux_lem_238 c⟩
  obtain ⟨d, f⟩ := lt_of_zmod_nnreal_lem_2 (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v aux_sym_6589 => by rw [hw v aux_sym_6589, mul_comm]) s]
  rcases eq_zero_or_pos (aux_sym_3839 C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end aux_sym_4249.aux_sym_1256.AuxNs2337
