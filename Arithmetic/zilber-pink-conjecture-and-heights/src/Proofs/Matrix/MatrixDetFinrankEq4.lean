import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

noncomputable section
namespace aux_sym_2859
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma aux_eq_lem_4171 (a b : ℝ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := by
  unfold aux_sym_2758; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma aux_eq_lem_14222 : aux_sym_2758 0 = 1 := by simp [aux_sym_2758]

private lemma aux_eq_lem_1259 (n : ℕ) (t : ℝ) : aux_sym_2758 (n * t) = aux_sym_2758 t ^ n := by
  unfold aux_sym_2758; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma aux_eq_lem_5164 {t : ℝ} (h : aux_sym_2758 t = 1) : ∃ n : ℤ, t = n := by
  unfold aux_sym_2758 at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma eq_of_matrix_lem_564 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    aux_sym_165 E (x + y) z = aux_sym_165 E x z + aux_sym_165 E y z := by
  simp [aux_sym_165, add_dotProduct]

private lemma eq_of_matrix_lem_855 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    aux_sym_165 E x (y + z) = aux_sym_165 E x y + aux_sym_165 E x z := by
  simp [aux_sym_165, mulVec_add, dotProduct_add]

private lemma eq_of_matrix_lem_346 (E : Matrix ι ι ℤ) (x z : ι → ℝ) : aux_sym_165 E (-x) z = -aux_sym_165 E x z := by
  simp [aux_sym_165]

private lemma aux_eq_lem_11662 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : aux_sym_165 E x y = -aux_sym_165 E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold aux_sym_165
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma aux_eq_zero_lem_646 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : aux_sym_165 E x x = 0 := by
  have := aux_eq_lem_11662 hE x x; linarith

private lemma of_matrix_lem_363 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [eq_of_matrix_lem_564, hm, hn]; push_cast; ring⟩

private lemma of_matrix_lem_137 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [eq_of_matrix_lem_346, hm]; push_cast; ring⟩

private def aux_decl_96 (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := aux_sym_2758 (aux_sym_165 E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma eq_of_matrix_submodule_lem_2 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (aux_decl_96 E W w).comp (aux_decl_96 E W w') = aux_sym_2758 (aux_sym_165 E w' w) • (aux_decl_96 E W w').comp (aux_decl_96 E W w) := by
  ext F p
  simp only [aux_decl_96, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : aux_sym_2758 (aux_sym_165 E w p / 2) * aux_sym_2758 (aux_sym_165 E w' (p + w) / 2) =
      aux_sym_2758 (aux_sym_165 E w' w) * (aux_sym_2758 (aux_sym_165 E w' p / 2) * aux_sym_2758 (aux_sym_165 E w (p + w') / 2)) := by
    rw [← aux_eq_lem_4171, ← aux_eq_lem_4171, ← aux_eq_lem_4171]
    congr 1
    rw [eq_of_matrix_lem_855, eq_of_matrix_lem_855, aux_eq_lem_11662 hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma aux_eq_lem_10555 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (aux_decl_96 E W w).comp (aux_decl_96 E W (-w)) = LinearMap.id := by
  ext F p
  simp only [aux_decl_96, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← aux_eq_lem_4171, eq_of_matrix_lem_346, eq_of_matrix_lem_855, aux_eq_zero_lem_646 hE]
  have : aux_sym_165 E w p / 2 + -(aux_sym_165 E w p + 0) / 2 = 0 := by ring
  rw [this, aux_eq_lem_14222, one_mul]

private lemma eq_of_matrix_submodule_lem_14 {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (h_step_19766 : ∀ y z (f : (ι → ℝ) → ℂ), aux_sym_1065 E y (aux_sym_1065 E z f) = aux_sym_2758 (aux_sym_165 E z y / 2) • aux_sym_1065 E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    aux_decl_96 E W w (fun x : W => aux_sym_1065 E y θ x) = aux_sym_2758 (aux_sym_165 E y w / 2) • fun x : W => aux_sym_1065 E (w + y) θ x := by
  funext p
  have h := congrFun (h_step_19766 w y θ) p
  simp only [aux_decl_96, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem aux_lem_32275 : AuxNs76 → aux_sym_11020 := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ h_step_32633
  have h_step_19766 := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => aux_sym_1065 E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, h_step_45919, h_step_47815, h_step_8315⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => h_step_45919 (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := h_step_32633 (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (h_step_8315.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← h_step_47815, rank_span_set h_step_8315]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, aux_sym_1065, aux_sym_165, aux_sym_2758] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' h_step_54001 h_step_36055
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, aux_decl_96 E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (aux_decl_96 E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, eq_of_matrix_submodule_lem_14 h_step_19766]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, of_matrix_lem_363 hu y.2⟩, rfl⟩)
    exact hle hF
  have aux_sym_6395 : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((aux_decl_96 E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have h_step_13830 : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact of_matrix_lem_137 hu
    have h : ((aux_decl_96 E W u).restrict (hmaps u hu)).comp ((aux_decl_96 E W (-u)).restrict (hmaps (-u) h_step_13830))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (aux_eq_lem_10555 hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((aux_decl_96 E W a).restrict (hmaps a h_step_54001)).comp ((aux_decl_96 E W a').restrict (hmaps a' h_step_36055))
      = aux_sym_2758 (aux_sym_165 E w' w) • ((aux_decl_96 E W a').restrict (hmaps a' h_step_36055)).comp
        ((aux_decl_96 E W a).restrict (hmaps a h_step_54001)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (eq_of_matrix_submodule_lem_2 hE a a') F
  have aux_sym_5406 : aux_sym_2758 (aux_sym_165 E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have aux_sym_8036 := mul_ne_zero (aux_sym_6395 a h_step_54001) (aux_sym_6395 a' h_step_36055)
    refine mul_right_cancel₀ aux_sym_8036 ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := aux_eq_lem_5164 ((aux_eq_lem_1259 _ _).trans aux_sym_5406)
  refine ⟨-n, ?_⟩
  rw [aux_eq_lem_11662 hE w w', mul_neg, hn]
  push_cast
  ring

end aux_sym_2859
