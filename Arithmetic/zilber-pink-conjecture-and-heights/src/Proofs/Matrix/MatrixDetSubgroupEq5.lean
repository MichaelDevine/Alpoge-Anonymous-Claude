import Mathlib
import Proofs.Matrix.MatrixDetSubmodule37
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open aux_sym_9078 (aux_sym_3628 AuxNs196 AuxNs1460)

theorem aux_eq_lem_7238 {m : ℕ} : aux_sym_1372 (1 : aux_sym_5046 m ℚ) = 1 := by
  unfold aux_sym_1372; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem aux_iff_lem_845 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} : y ∈ aux_sym_4831 D (aux_sym_1372 1) ↔ y ∈ D.X := by
  simp [aux_sym_4831, aux_eq_lem_7238]

theorem aux_mem_lem_389 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} (h : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : y ∈ D.X := by
  simp only [aux_sym_4831, Set.mem_setOf_eq] at h; exact h.1

theorem aux_le_lem_10570 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : 0 ≤ aux_decl_156 D y := by
  unfold aux_sym_10665.aux_decl_156; exact norm_nonneg _

theorem le_of_complex_lem_89 (D : AuxStruct54) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_2804 D k f y := by
  unfold aux_sym_2804; positivity

theorem aux_eq_zero_lem_1268 (D : AuxStruct54) (k : ℕ) (y : aux_sym_3583 D.n ℝ) : aux_sym_2804 D k 0 y = 0 := by
  unfold aux_sym_2804; simp

theorem le_of_complex_lem_52 (D : AuxStruct54) (k : ℕ) (f g : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D k (f - g) y ≤ aux_sym_2804 D k f y + aux_sym_2804 D k g y := by
  unfold aux_sym_2804; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem le_of_complex_lem_43 (D : AuxStruct54) (k : ℕ) (f g : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D k (f + g) y ≤ aux_sym_2804 D k f y + aux_sym_2804 D k g y := by
  unfold aux_sym_2804; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem norm_eq_of_complex_lem_25 (D : AuxStruct54) (k : ℕ) (c : ℂ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D k (c • f) y = ‖c‖ * aux_sym_2804 D k f y := by
  unfold aux_sym_2804; rw [Pi.smul_apply, norm_smul]; ring

theorem eq_of_complex_lem_434 (D : AuxStruct54) (a b : ℕ) (f g : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D (a + b) (f * g) y = aux_sym_2804 D a f y * aux_sym_2804 D b g y := by
  unfold aux_sym_2804
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (aux_le_lem_10570 D y) a)]; ring

theorem of_complex_lem_956 {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f + g) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem of_complex_lem_736 {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f - g) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem of_complex_lem_79 {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f * g) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem of_complex_lem_675 {D : AuxStruct54} {f : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (c : ℂ) : D.aux_sym_8435 (c • f) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem complex_lem_162 {D : AuxStruct54} : D.aux_sym_8435 (0 : aux_sym_3583 D.n ℝ → ℂ) := by
  unfold AuxStruct54.aux_sym_8435
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem norm_le_of_complex_lem_150 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {f g : aux_sym_3583 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have h_step_29482 : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have aux_sym_8407 : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have aux_sym_6691 : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') h_step_29482) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem norm_le_of_complex_lem_171 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {g : aux_sym_3583 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem norm_le_of_complex_lem_3 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {f g : aux_sym_3583 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem norm_le_of_complex_lem_60 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {f : aux_sym_3583 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem of_complex_lem_553 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (hg : aux_sym_10278.AuxNs462 D l g) :
    aux_sym_10278.AuxNs462 D l (f + g) := by
  unfold aux_sym_10278.AuxNs462 at *
  exact ⟨of_complex_lem_956 hf.1 hg.1, norm_le_of_complex_lem_150 hf.2 hg.2⟩

theorem of_complex_lem_298 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (hg : aux_sym_10278.AuxNs462 D l g) :
    aux_sym_10278.AuxNs462 D l (f - g) := by
  unfold aux_sym_10278.AuxNs462 at *
  refine ⟨of_complex_lem_736 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := norm_le_of_complex_lem_150 hf.2 (norm_le_of_complex_lem_171 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem of_complex_lem_638 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (hg : aux_sym_10278.AuxNs462 D l g) :
    aux_sym_10278.AuxNs462 D l (f * g) := by
  unfold aux_sym_10278.AuxNs462 at *
  exact ⟨of_complex_lem_79 hf.1 hg.1, norm_le_of_complex_lem_3 hf.2 hg.2⟩

theorem of_complex_lem_653 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (c : ℂ) :
    aux_sym_10278.AuxNs462 D l (c • f) := by
  unfold aux_sym_10278.AuxNs462 at *
  exact ⟨of_complex_lem_675 hf.1 c, norm_le_of_complex_lem_60 c hf.2⟩

theorem complex_lem_89 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} : aux_sym_10278.AuxNs462 D l (0 : aux_sym_3583 D.n ℝ → ℂ) := by
  unfold aux_sym_10278.AuxNs462
  exact ⟨complex_lem_162, 0, 0, fun y _ => by simp⟩

theorem of_complex_lem_660 {D : AuxStruct54} {u : aux_sym_3583 D.n ℝ → ℂ} (hu : aux_sym_10278.AuxNs462 D 1 u) (l : aux_sym_5046 D.n ℚ) : aux_sym_10278.AuxNs462 D l u := by
  unfold aux_sym_10278.AuxNs462 at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (aux_iff_lem_845.mpr (aux_mem_lem_389 hy))⟩

theorem eq_of_subgroup_complex_lem_7 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ} (aux_sym_6589 : aux_sym_4509 D Γ 1 K v)
    {γ : aux_sym_5527 D.n} (hγ : γ ∈ Γ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : v (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ K * v y := by
  unfold aux_sym_4509 at aux_sym_6589
  exact aux_sym_6589.2 γ hγ (by rw [mul_one, one_mul]) y (aux_iff_lem_845.mpr hy)

theorem of_subgroup_complex_lem_2 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ} (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) :
    aux_sym_10278.AuxNs462 D 1 v := by
  unfold aux_sym_4509 at aux_sym_6589; exact aux_sym_6589.1

theorem of_subgroup_complex_lem_10 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v w : aux_sym_3583 D.n ℝ → ℂ}
    (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) (hw : aux_sym_4509 D Γ 1 K w) : aux_sym_4509 D Γ 1 K (v + w) := by
  unfold aux_sym_4509
  refine ⟨of_complex_lem_553 (of_subgroup_complex_lem_2 aux_sym_6589) (of_subgroup_complex_lem_2 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := aux_iff_lem_845.mp hy
  simp only [Pi.add_apply]
  rw [eq_of_subgroup_complex_lem_7 aux_sym_6589 hγ hy', eq_of_subgroup_complex_lem_7 hw hγ hy']; ring

theorem of_subgroup_complex_lem_6 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ}
    (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) (c : ℂ) : aux_sym_4509 D Γ 1 K (c • v) := by
  unfold aux_sym_4509
  refine ⟨of_complex_lem_653 (of_subgroup_complex_lem_2 aux_sym_6589) c, fun γ hγ _ y hy => ?_⟩
  have hy' := aux_iff_lem_845.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [eq_of_subgroup_complex_lem_7 aux_sym_6589 hγ hy']; ring

theorem complex_of_subgroup_lem {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} : aux_sym_4509 D Γ 1 K (0 : aux_sym_3583 D.n ℝ → ℂ) := by
  unfold aux_sym_4509
  exact ⟨complex_lem_89, fun γ _ _ y _ => by simp⟩

theorem aux_lem_10461 {D : AuxStruct54} {Z Z' : ℕ} {y : aux_sym_3583 D.n ℝ} (h : Z ≤ Z') (hT : AuxNs5263 D Z y) : AuxNs5263 D Z' y := by
  unfold AuxNs5263 at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have aux_sym_5944 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem aux_lem_20013 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → aux_sym_5046 D.n ℚ} {x : aux_sym_3583 D.n ℝ} (h : auxDef_11276 D y₀ t η T l x) (hT : T ≤ T') : auxDef_11276 D y₀ t η T' l x := by
  unfold auxDef_11276 aux_sym_5458 at *
  obtain ⟨⟨h_step_7003, aux_sym_4289, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨aux_lem_10461 hT h_step_7003, aux_sym_4289, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem of_subgroup_lem_17 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T T' k : ℕ} {f : aux_sym_4940 D} (hT : aux_sym_5356 D y₀ t η Γ B T k f) (h : T' ≤ T) : aux_sym_5356 D y₀ t η Γ B T' k f := by
  unfold aux_sym_5356 at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (aux_lem_20013 hx h)⟩

theorem of_subgroup_complex_lem_22 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T k k₀ : ℕ} {f : aux_sym_4940 D} {u : aux_sym_3583 D.n ℝ → ℂ} (hT : aux_sym_5356 D y₀ t η Γ B T k f) (hu : aux_sym_4509 D Γ 1 k₀ u) :
    aux_sym_5356 D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold aux_sym_5356 AuxNs366 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨of_complex_lem_638 (of_complex_lem_660 (of_subgroup_complex_lem_2 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := eq_of_subgroup_complex_lem_7 hu hγ (aux_mem_lem_389 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem of_subgroup_complex_lem_4 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T K : ℕ} {F : aux_sym_4940 D} {v : aux_sym_3583 D.n ℝ → ℂ} (hT : aux_sym_5356 D y₀ t η Γ B T K F) (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) (c : ℂ) :
    aux_sym_5356 D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold aux_sym_5356 AuxNs366 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨of_complex_lem_653 (of_complex_lem_298 (h1 i l hl y hy).1 (of_complex_lem_660 (of_subgroup_complex_lem_2 aux_sym_6589) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := eq_of_subgroup_complex_lem_7 aux_sym_6589 hγ (aux_mem_lem_389 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem aux_lem_16406 (D : AuxStruct54) : D.AuxNs199 D 1 := by
  unfold AuxStruct54.AuxNs199 AuxStruct54.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : aux_sym_5046 D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem aux_lem_7788 {D : AuxStruct54} : matrixDef_334 1 (1 : aux_sym_5046 D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem exp_le_lem_301 (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem exp_le_lem_133 (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem exp_le_lem_203 (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_le_lem_193 (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := exp_le_lem_133 (2 * κ)
  have hb := exp_le_lem_301 ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have aux_sym_989 := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 aux_sym_989 hb hm ⊢
  nlinarith

theorem aux_le_lem_10373 (W k k₀ κ cS aux_sym_10316 : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316 + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (aux_sym_10316 + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have aux_sym_4074 : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ aux_sym_4074
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left aux_sym_4074 _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have aux_sym_5944 : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316 ≤ s ^ ((2 * cS + 9) * (aux_sym_10316 + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ aux_sym_10316 := Nat.pow_le_pow_left hb' aux_sym_10316
      _ = s ^ ((2 * cS + 9) * aux_sym_10316) := (pow_mul s _ aux_sym_10316).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ aux_sym_10316))
  have aux_sym_7598 : s ≤ s ^ ((2 * cS + 9) * (aux_sym_10316 + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316 + 2 ≤
      s ^ ((2 * cS + 9) * (aux_sym_10316 + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (aux_sym_10316 + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (aux_sym_10316 + 1)) * s := Nat.mul_le_mul_left _ aux_sym_4074
    rw [pow_succ]; omega
  have aux_sym_4200 : ((2 * cS + 9) * (aux_sym_10316 + 1) + 1) * cS ≤ (2 * cS + 10) * (aux_sym_10316 + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (aux_sym_10316 + 1) + 1 ≤ (2 * cS + 10) * (aux_sym_10316 + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (aux_sym_10316 + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (aux_sym_10316 + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 aux_sym_4200

theorem aux_lem_30489 : auxDef_8305 := by
  intro hS hD η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_10316, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (aux_sym_10316 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813 k k₀ κ f u₀ hk₀ hB hT h_step_36575 h_step_22970 h_step_24061
  have aux_sym_6395 : |(aux_sym_9261 D.L ℤ).det| ≤ (X : ℤ) := by unfold aux_sym_8415 at hBC; exact hBC.2.2.2.2.1
  have h_step_3241 := hD' D X hn h_step_25827 aux_sym_6395
  have hSc := hS' D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813
  have h_step_54585 : cS + 1 ≤ (2 * cS + 10) * (aux_sym_10316 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have aux_sym_6142 : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_step_55273 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_step_31253 : ∀ (K κ' : ℕ) (C : ℝ) (w : aux_sym_3583 D.n ℝ → ℂ), 0 < K → 1 ≤ C → aux_sym_4509 D Γ 1 K w →
      (∀ y ∈ D.X, aux_sym_2804 D K w y ≤ C) → ∀ y ∈ D.X, ¬ AuxNs5263 D ((X + Y + 1 + K + κ' + 2) ^ aux_sym_10316) y →
        aux_sym_2804 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_step_7003
    have aux_sym_9176 : 0 < C := by linarith
    have aux_sym_10309 : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg aux_sym_9176.le]
    have hb : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 1), aux_sym_2804 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [norm_eq_of_complex_lem_25, aux_sym_10309]
      exact (inv_mul_le_iff₀ aux_sym_9176).mpr (by linarith [hwb y (aux_iff_lem_845.mp hy)])
    have := h_step_3241 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_step_4813 (aux_lem_16406 D) (mul_one _) aux_lem_7788 hK0
      (of_subgroup_complex_lem_6 hw _) hb y (aux_iff_lem_845.mpr hy) h_step_7003
    rw [norm_eq_of_complex_lem_25, aux_sym_10309] at this
    exact (inv_mul_le_iff₀ aux_sym_9176).mp this
  have h_step_50319 : ∀ y, ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
      ¬ AuxNs5263 D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y := by
    intro y h h'
    exact h (aux_lem_10461 (Nat.pow_le_pow_left (by omega) _) h')
  have h_step_25799 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k (f i l) y ≤ 1 := by
    unfold auxDef_5024 AuxNs366 at h_step_36575; exact h_step_36575
  have h_step_54951 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [eq_of_complex_lem_434]
    have a := h_step_24061 y (aux_mem_lem_389 hy)
    have b := h_step_25799 i l hl y hy
    have c0 := le_of_complex_lem_89 D k₀ u₀ y
    have c1 := le_of_complex_lem_89 D k (f i l) y
    nlinarith
  have h_step_2469 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l),
      ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
        aux_sym_2804 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_step_7003
    rw [eq_of_complex_lem_434]
    have a := h_step_31253 k₀ (2 * κ + 2 * cS + 3) 1 u₀ aux_sym_6142 le_rfl h_step_22970 h_step_24061 y (aux_mem_lem_389 hy) (h_step_50319 y h_step_7003)
    have b := h_step_25799 i l hl y hy
    have c1 := le_of_complex_lem_89 D k (f i l) y
    rw [one_mul] at a
    calc aux_sym_2804 D k₀ u₀ y * aux_sym_2804 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_step_7668 : aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    of_subgroup_complex_lem_22 (of_subgroup_lem_17 hT (Nat.pow_le_pow_right hsB (by omega))) h_step_22970
  have h_step_10233 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316 + 2) ^ cS ≤ B :=
    le_trans (aux_le_lem_10373 (X + Y) k k₀ κ cS aux_sym_10316) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have aux_sym_5432 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_le_lem_193 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, aux_sym_4509 D Γ 1 (k₀ + k) v ∧
      (∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
        aux_sym_2804 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, complex_of_subgroup_lem, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact h_step_54951 i l hl y hy
      · rw [aux_eq_zero_lem_1268]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, aux_sym_6589, hv1, aux_sym_3543⟩ := ih (by omega)
      have h_step_6216 := of_subgroup_complex_lem_4 h_step_7668 aux_sym_6589 ((2 : ℂ) ^ j)
      have h_step_56133 : auxDef_5024 D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold auxDef_5024 AuxNs366
        intro i l hl y hy
        rw [norm_eq_of_complex_lem_25, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * aux_sym_2804 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, aux_sym_1520, hu2⟩ := hSc (k₀ + k) _ _ h_step_55273 h_step_10233 h_step_6216 h_step_56133
      unfold AuxNs366 at hu2
      have h_step_35209 : ∀ y ∈ D.X, ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
          aux_sym_2804 D (k₀ + k) u y ≤ E := by
        intro y hy h_step_7003
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_step_31253 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [aux_sym_1520 y hy]) y hy h_step_7003
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, of_subgroup_complex_lem_10 aux_sym_6589 (of_subgroup_complex_lem_6 hu _), fun i l hl y hy => ?_,
        fun y hy h_step_7003 => ?_⟩
      · by_cases h_step_7003 : AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y
        · have h2 : aux_sym_2804 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_step_7003
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : aux_sym_2804 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * aux_sym_2804 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold aux_sym_2804; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_step_2469 i l hl y hy h_step_7003
          have b := aux_sym_3543 y (aux_mem_lem_389 hy) h_step_7003
          have c := h_step_35209 y (aux_mem_lem_389 hy) h_step_7003
          have s1 := le_of_complex_lem_52 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := le_of_complex_lem_43 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [norm_eq_of_complex_lem_25, hn2] at s2
          have aux_sym_5406 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have aux_sym_1323 : (2⁻¹ : ℝ) ^ j * aux_sym_2804 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have aux_sym_1492 : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 aux_sym_5432
          nlinarith
      · have b := aux_sym_3543 y hy h_step_7003
        have c := h_step_35209 y hy h_step_7003
        have s2 := le_of_complex_lem_43 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [norm_eq_of_complex_lem_25, hn2] at s2
        have aux_sym_1323 : (2⁻¹ : ℝ) ^ j * aux_sym_2804 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, aux_sym_6589, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, aux_sym_6589, ?_⟩
  unfold auxDef_5024 AuxNs366
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (exp_le_lem_203 κ)

end aux_sym_6671.aux_sym_6529
