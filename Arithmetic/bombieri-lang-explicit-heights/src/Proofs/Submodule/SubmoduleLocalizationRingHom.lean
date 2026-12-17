import Proofs.Submodule.SubmoduleLinearMapAlgHom3

noncomputable section

open DirectSum HomogeneousLocalization aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs1160

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K)

lemma of_submonoid_lem_4 {f : auxDef_49 Y} (h0 : aux_sym_42 Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((aux_sym_42 Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def aux_sym_137 {f : auxDef_49 Y} (h0 : aux_sym_42 Y f ≠ 0) : Away (aux_decl_237 Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (of_submonoid_lem_4 Y h0)).comp (algebraMap (Away (aux_decl_237 Y) f) (Localization.Away f))

lemma aux_eq_lem_3004 {f : auxDef_49 Y} {m : ℕ} (hf : f ∈ aux_decl_237 Y m) (h0 : aux_sym_42 Y f ≠ 0) (n : ℕ) (a : auxDef_49 Y)
    (ha : a ∈ aux_decl_237 Y (n • m)) :
    aux_sym_137 Y h0 (Away.mk (aux_decl_237 Y) hf n a ha) = aux_sym_42 Y a / aux_sym_42 Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (aux_decl_237 Y) f) (Localization.Away f)) (Away.mk (aux_decl_237 Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (of_submonoid_lem_4 Y h0) a
    (aux_sym_137 Y h0 (Away.mk (aux_decl_237 Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [aux_sym_137, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma aux_injective_lem_95 {f : auxDef_49 Y} {m : ℕ} (hf : f ∈ aux_decl_237 Y m) (h0 : aux_sym_42 Y f ≠ 0) :
    Function.Injective (aux_sym_137 Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (aux_decl_237 Y) hf y
  rw [aux_eq_lem_3004, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := aux_eq_zero_lem_1143 Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma aux_eq_lem_7299 {f g x : auxDef_49 Y} {m m' : ℕ} (hf : f ∈ aux_decl_237 Y m) (hg : g ∈ aux_decl_237 Y m')
    (hx : x = f * g) (h0 : aux_sym_42 Y f ≠ 0) (hx0 : aux_sym_42 Y x ≠ 0) :
    (aux_sym_137 Y hx0).comp (awayMap (aux_decl_237 Y) hg hx) = aux_sym_137 Y h0 := by
  have hg0 : aux_sym_42 Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (aux_decl_237 Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, aux_eq_lem_3004, aux_eq_lem_3004, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma aux_mem_lem_2352 (b : Fin (Y.M + 1)) {v : K} (aux_sym_6589 : v ∈ submoduleDef_130 Y) : v / Y.x b ∈ Y.aux_sym_7565 b := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma aux_mem_lem_1704 (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (aux_sym_6589 : v ∈ submoduleDef_130 Y ^ n) :
    v / Y.x b ^ n ∈ Y.aux_sym_7565 b := by
  induction aux_sym_6589 using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (aux_mem_lem_2352 Y b hw) h

lemma aux_ne_zero_lem_81 (b : Fin (Y.M + 1)) : aux_sym_42 Y (aux_sym_271 Y b) ≠ 0 := by
  rw [aux_eq_lem_14896]
  exact Y.x_ne b

abbrev auxDef_10895 (b : Fin (Y.M + 1)) : Away (aux_decl_237 Y) (aux_sym_271 Y b) →+* K :=
  aux_sym_137 Y (aux_ne_zero_lem_81 Y b)

lemma aux_mem_lem_2505 (b : Fin (Y.M + 1)) (y : Away (aux_decl_237 Y) (aux_sym_271 Y b)) :
    auxDef_10895 Y b y ∈ Y.aux_sym_7565 b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (aux_decl_237 Y) (aux_sym_4821 Y b) y
  rw [aux_eq_lem_3004, aux_eq_lem_14896]
  obtain ⟨v, rfl⟩ := aux_eq_lem_11238 Y (show a ∈ aux_decl_237 Y n by simpa using ha)
  rw [aux_eq_lem_9]
  exact aux_mem_lem_1704 Y b v.2

lemma aux_lem_12953 (b i : Fin (Y.M + 1)) :
    auxDef_10895 Y b (Away.mk (aux_decl_237 Y) (aux_sym_4821 Y b) 1 (aux_sym_271 Y i) (by simpa using aux_sym_4821 Y i)) =
      Y.x i / Y.x b := by
  rw [aux_eq_lem_3004, aux_eq_lem_14896, aux_eq_lem_14896, pow_one]

lemma aux_eq_lem_2825 (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.aux_sym_7565 b) :
    ∃ y, auxDef_10895 Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, aux_lem_12953 Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (auxDef_49 Y) r ∈ aux_decl_237 Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact aux_mem_lem_449 Y 0 _
    refine ⟨Away.mk (aux_decl_237 Y) (aux_sym_4821 Y b) 0 _ hr, ?_⟩
    rw [aux_eq_lem_3004, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨aux_sym_2778, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨aux_sym_2778 + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨aux_sym_2778, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨aux_sym_2778 * y2, map_mul _ _ _⟩

def auxDef_7744 (b : Fin (Y.M + 1)) : Away (aux_decl_237 Y) (aux_sym_271 Y b) ≃+* Y.aux_sym_7565 b :=
  RingEquiv.ofBijective ((auxDef_10895 Y b).codRestrict (Y.aux_sym_7565 b) (aux_mem_lem_2505 Y b))
    ⟨fun _ _ h => aux_injective_lem_95 Y (aux_sym_4821 Y b) _ (congrArg Subtype.val h),
      fun z => (aux_eq_lem_2825 Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma aux_eq_lem_8025 (b : Fin (Y.M + 1)) (y : Away (aux_decl_237 Y) (aux_sym_271 Y b)) :
    (auxDef_7744 Y b y : K) = auxDef_10895 Y b y := rfl

end aux_sym_5167.AuxNs5459.AuxNs1160
