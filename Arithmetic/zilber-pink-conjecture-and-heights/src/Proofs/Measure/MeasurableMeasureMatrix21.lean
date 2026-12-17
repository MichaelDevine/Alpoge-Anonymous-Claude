import Proofs.Matrix.MatrixSubgroupPrimeDefs
import Proofs.Matrix.MatrixContinuousFinset
import Proofs.Measure.MeasurableMeasureIntegral120
import Proofs.Measure.MeasurableMeasureMatrix19
import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E aux_sym_6671.E.AuxNs4262 MeasureTheory
open W (aux_sym_11009 aux_sym_1372 aux_sym_995)
variable {D : AuxStruct54} {r : ℕ} [hr : Fact r.Prime] [gp : Fact auxDef_144] {y : aux_sym_3583 D.n ℝ}

variable (D) in
def subgroupDef_52 (M : ℕ) : Subgroup (auxDef_10724 D) where
  carrier := {g | ∃ γ ∈ D.aux_sym_5807 M, g.1 = aux_sym_7426 ℝ γ}
  one_mem' := ⟨1, one_mem _, aux_eq_lem_9070.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (aux_eq_lem_4990 γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (aux_eq_lem_10532 γ).1)⟩
variable (D r) in
def subgroupDef_51 : Subgroup (auxDef_10724 D) where
  carrier := {g | ∃ α ∈ aux_sym_3254 D r 3, g.1 = aux_sym_4062 α}
  one_mem' := ⟨_, aux_mem_lem_1615 hr.1.pos (one_mem _), ((PadicMatrixNs.aux_eq_lem_14678 1).trans aux_eq_lem_9070).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, aux_lem_16902 a b, (congrArg₂ (· * ·) e f).trans (aux_eq_lem_15563 α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (aux_lem_7243 a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← aux_eq_lem_15563, h.2, aux_eq_lem_4667])⟩
theorem aux_decl_416 (g : auxDef_10724 D) : aux_sym_10665.aux_sym_4497 D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem aux_eq_lem_10397 (g : auxDef_10724 D) (y v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D (g.1 *ᵥ y) (g.1 *ᵥ v) = aux_sym_8639 D y v := by
  rw [aux_sym_8639, aux_sym_4730.aux_sym_5800.aux_eq_lem_6306 (aux_decl_416 g).1, (aux_sym_4730.aux_sym_5800.aux_eq_lem_111 (aux_decl_416 g).1 v).1, aux_sym_8639]
theorem aux_eq_lem_4767 (g : auxDef_10724 D) (y x : aux_sym_3583 D.n ℝ) : aux_decl_452 D (g.1 *ᵥ y) (g.1 *ᵥ x) = aux_decl_452 D y x := by rw [aux_decl_452, ← mulVec_sub, aux_eq_lem_10397, aux_decl_452]
theorem aux_iff_lem_506 (hu : ∀ α ∈ aux_sym_3254 D r 3, aux_sym_1372 α ∈ aux_sym_11009 D) : ∃ a : subgroupDef_51 D r →* aux_sym_5046 D.n ℚ, (∀ δ, aux_sym_4062 (a δ) = δ.1.1) ∧
    (∀ α, α ∈ aux_sym_3254 D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ subgroupDef_52 D M ↔ ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ = a δ := by
  have i : Function.Injective (aux_sym_4062 : aux_sym_5046 D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : subgroupDef_51 D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans aux_eq_lem_4667.symm)⟩, fun δ δ' => i (by rw [aux_eq_lem_15563, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((PadicMatrixNs.aux_eq_lem_14678 γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg aux_sym_4062 e).symm.trans (PadicMatrixNs.aux_eq_lem_14678 γ))⟩⟩
theorem aux_sym_5843 {M : ℕ} (h : 3 ∣ M) : subgroupDef_52 D M ≤ subgroupDef_51 D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, aux_mem_lem_1615 hr.1.pos (aux_sym_10111 h a), e.trans (PadicMatrixNs.aux_eq_lem_14678 γ).symm⟩
theorem aux_mem_lem_960 (hu : ∀ α ∈ aux_sym_3254 D r 3, aux_sym_1372 α ∈ aux_sym_11009 D) {γ} (m : γ ∈ D.aux_sym_5807 3) : aux_sym_7426 ℝ γ ∈ aux_sym_11009 D :=
  PadicMatrixNs.aux_eq_lem_14678 (K := ℝ) γ ▸ hu _ (aux_mem_lem_1615 hr.1.pos m)
theorem aux_ne_zero_lem_1046 (aux_sym_1252 : 3 < r) (hu : ∀ α ∈ aux_sym_3254 D r 3, aux_sym_1372 α ∈ aux_sym_11009 D) (j : ℕ) : (subgroupDef_52 D (3 * r ^ j)).relIndex (subgroupDef_52 D 3) ≠ 0 ∧
    ∀ α ∈ subgroupDef_51 D r, ∃ i, ∀ γ ∈ subgroupDef_52 D (3 * r ^ i), α⁻¹ * γ * α ∈ subgroupDef_52 D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.aux_sym_5807 3 →* auxDef_10724 D := ⟨⟨fun γ => ⟨_, aux_mem_lem_960 hu γ.2⟩, Subtype.ext aux_eq_lem_9070⟩, fun _ _ => Subtype.ext (aux_eq_lem_4990 _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show subgroupDef_52 D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (aux_sym_364 (ZMod (3 * r ^ j))).toMonoidHom).comp (D.aux_sym_5807 3).subtype).ker)
      (K := (subgroupDef_52 D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((aux_lem_8125 D _).1 _).2 ⟨(((aux_lem_8125 D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (aux_sym_364 (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := aux_iff_lem_506 hu
  obtain ⟨δ, rfl⟩ : ∃ δ : subgroupDef_51 D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (aux_decl_442 (l := r) (‖aux_decl_38 ℚ_[r] (a δ⁻¹)‖ * ‖aux_decl_38 ℚ_[r] (a δ)‖) (pow_pos (aux_sym_6612 (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : subgroupDef_51 D r, ε.1 = γ := ⟨⟨γ, aux_sym_5843 (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (eq_of_norm_lem_15 aux_sym_1252 ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖aux_decl_38 ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : aux_decl_38 ℚ_[r] (a δ⁻¹) * aux_decl_38 ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖aux_decl_38 ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ aux_lem_26672 b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize aux_decl_38 ℚ_[r] (a δ⁻¹) = X, aux_decl_38 ℚ_[r] (a ε) = Y, aux_decl_38 ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (auxDef_10724 D) :=
  have : SecondCountableTopology (aux_sym_5046 D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (auxDef_10724 D)] [BorelSpace (auxDef_10724 D)] (ν : Measure (auxDef_10724 D)) [ν.IsHaarMeasure]
omit hr in
theorem aux_decl_89 {N} (h : AuxStruct196 (D.aux_sym_6532 y) N) {B U : Set (auxDef_10724 D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, AuxNs231 (D.aux_sym_6532 y) R g.1 ∧ AuxNs231 (D.aux_sym_6532 y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem le_of_finset_sum_lem_4 (hu : ∀ α ∈ aux_sym_3254 D r 3, aux_sym_1372 α ∈ aux_sym_11009 D) (hy : y ∈ D.X) [DiscreteTopology (subgroupDef_52 D 3)] {c V : ℕ} {p : ℕ → aux_sym_3583 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ i, 0 < m i ∧ aux_sym_995 D 1 (aux_sym_47 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, aux_sym_995 D 1 y (p i) → m i ≤ {γ ∈ D.aux_sym_5807 3 | aux_sym_995 D c (aux_sym_47 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (subgroupDef_52 D 3) F ν ∧ ν F ≤ ν {g | aux_decl_452 D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : auxDef_10724 D => aux_decl_452 D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ aux_sym_11009 D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (aux_sym_3223 _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | aux_sym_995 D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ aux_decl_452 D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((aux_decl_416 g).2 y hy)
    exact ⟨⟨_, aux_mem_lem_960 hu a⟩, ⟨γ, a, rfl⟩, i, b, show aux_sym_995 D 1 ((aux_sym_7426 ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, aux_mem_lem_960 hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show aux_decl_452 D (p i) ((aux_sym_7426 ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | aux_decl_452 D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : auxDef_10724 D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : aux_decl_452 D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, aux_eq_lem_4767] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end aux_sym_6671.aux_sym_10278.M
