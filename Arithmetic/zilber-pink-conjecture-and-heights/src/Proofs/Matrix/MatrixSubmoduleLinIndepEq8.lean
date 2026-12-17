import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixFinrank21
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68

theorem aux_eq_lem_6316 {m : ℕ} : aux_sym_1372 (1 : aux_sym_5046 m ℚ) = 1 := by
  unfold aux_sym_1372; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem aux_iff_lem_90 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} : y ∈ aux_sym_4831 D (aux_sym_1372 1) ↔ y ∈ D.X := by
  simp [aux_sym_4831, aux_eq_lem_6316]

theorem aux_mem_lem_1994 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} (h : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : y ∈ D.X := by
  simp only [aux_sym_4831, Set.mem_setOf_eq] at h; exact h.1

theorem aux_le_lem_9023 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : 0 ≤ aux_decl_156 D y := by
  unfold aux_sym_10665.aux_decl_156; exact norm_nonneg _

theorem le_of_complex_lem_104 (D : AuxStruct54) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_2804 D k f y := by
  unfold aux_sym_2804; positivity

theorem aux_eq_zero_lem_1880 (D : AuxStruct54) (k : ℕ) (y : aux_sym_3583 D.n ℝ) : aux_sym_2804 D k 0 y = 0 := by
  unfold aux_sym_2804; simp

theorem le_of_complex_lem_54 (D : AuxStruct54) (k : ℕ) (f g : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D k (f - g) y ≤ aux_sym_2804 D k f y + aux_sym_2804 D k g y := by
  unfold aux_sym_2804; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem le_of_complex_lem_38 (D : AuxStruct54) (k : ℕ) (f g : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D k (f + g) y ≤ aux_sym_2804 D k f y + aux_sym_2804 D k g y := by
  unfold aux_sym_2804; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem norm_eq_of_complex_lem_10 (D : AuxStruct54) (k : ℕ) (c : ℂ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D k (c • f) y = ‖c‖ * aux_sym_2804 D k f y := by
  unfold aux_sym_2804; rw [Pi.smul_apply, norm_smul]; ring

theorem eq_of_complex_lem_137 (D : AuxStruct54) (a b : ℕ) (f g : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) :
    aux_sym_2804 D (a + b) (f * g) y = aux_sym_2804 D a f y * aux_sym_2804 D b g y := by
  unfold aux_sym_2804
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (aux_le_lem_9023 D y) a)]; ring

theorem of_complex_lem_402 {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f + g) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem of_complex_lem_762 {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f - g) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem of_complex_lem_92 {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) : D.aux_sym_8435 (f * g) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem of_complex_lem_281 {D : AuxStruct54} {f : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (c : ℂ) : D.aux_sym_8435 (c • f) := by
  unfold AuxStruct54.aux_sym_8435 at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem complex_lem_290 {D : AuxStruct54} : D.aux_sym_8435 (0 : aux_sym_3583 D.n ℝ → ℂ) := by
  unfold AuxStruct54.aux_sym_8435
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem norm_le_of_complex_lem_157 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {f g : aux_sym_3583 m ℝ → ℂ}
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

theorem norm_le_of_complex_lem_181 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {g : aux_sym_3583 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem norm_le_of_complex_lem_112 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {f g : aux_sym_3583 m ℝ → ℂ}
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

theorem norm_le_of_complex_lem_158 {m : ℕ} {S : Set (aux_sym_3583 m ℝ)} {f : aux_sym_3583 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem of_complex_lem_767 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (hg : aux_sym_10278.AuxNs462 D l g) :
    aux_sym_10278.AuxNs462 D l (f + g) := by
  unfold aux_sym_10278.AuxNs462 at *
  exact ⟨of_complex_lem_402 hf.1 hg.1, norm_le_of_complex_lem_157 hf.2 hg.2⟩

theorem of_complex_lem_572 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (hg : aux_sym_10278.AuxNs462 D l g) :
    aux_sym_10278.AuxNs462 D l (f - g) := by
  unfold aux_sym_10278.AuxNs462 at *
  refine ⟨of_complex_lem_762 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := norm_le_of_complex_lem_157 hf.2 (norm_le_of_complex_lem_181 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem of_complex_lem_484 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (hg : aux_sym_10278.AuxNs462 D l g) :
    aux_sym_10278.AuxNs462 D l (f * g) := by
  unfold aux_sym_10278.AuxNs462 at *
  exact ⟨of_complex_lem_92 hf.1 hg.1, norm_le_of_complex_lem_112 hf.2 hg.2⟩

theorem of_complex_lem_108 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {f : aux_sym_3583 D.n ℝ → ℂ} (hf : aux_sym_10278.AuxNs462 D l f) (c : ℂ) :
    aux_sym_10278.AuxNs462 D l (c • f) := by
  unfold aux_sym_10278.AuxNs462 at *
  exact ⟨of_complex_lem_281 hf.1 c, norm_le_of_complex_lem_158 c hf.2⟩

theorem complex_lem_261 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} : aux_sym_10278.AuxNs462 D l (0 : aux_sym_3583 D.n ℝ → ℂ) := by
  unfold aux_sym_10278.AuxNs462
  exact ⟨complex_lem_290, 0, 0, fun y _ => by simp⟩

theorem of_complex_lem_143 {D : AuxStruct54} {u : aux_sym_3583 D.n ℝ → ℂ} (hu : aux_sym_10278.AuxNs462 D 1 u) (l : aux_sym_5046 D.n ℚ) : aux_sym_10278.AuxNs462 D l u := by
  unfold aux_sym_10278.AuxNs462 at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (aux_iff_lem_90.mpr (aux_mem_lem_1994 hy))⟩

theorem eq_of_subgroup_complex_lem_4 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ} (aux_sym_6589 : aux_sym_4509 D Γ 1 K v)
    {γ : aux_sym_5527 D.n} (hγ : γ ∈ Γ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : v (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ K * v y := by
  unfold aux_sym_4509 at aux_sym_6589
  exact aux_sym_6589.2 γ hγ (by rw [mul_one, one_mul]) y (aux_iff_lem_90.mpr hy)

theorem of_subgroup_complex_lem {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ} (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) :
    aux_sym_10278.AuxNs462 D 1 v := by
  unfold aux_sym_4509 at aux_sym_6589; exact aux_sym_6589.1

theorem of_subgroup_complex_lem_5 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v w : aux_sym_3583 D.n ℝ → ℂ}
    (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) (hw : aux_sym_4509 D Γ 1 K w) : aux_sym_4509 D Γ 1 K (v + w) := by
  unfold aux_sym_4509
  refine ⟨of_complex_lem_767 (of_subgroup_complex_lem aux_sym_6589) (of_subgroup_complex_lem hw), fun γ hγ _ y hy => ?_⟩
  have hy' := aux_iff_lem_90.mp hy
  simp only [Pi.add_apply]
  rw [eq_of_subgroup_complex_lem_4 aux_sym_6589 hγ hy', eq_of_subgroup_complex_lem_4 hw hγ hy']; ring

theorem of_subgroup_complex_lem_23 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ}
    (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) (c : ℂ) : aux_sym_4509 D Γ 1 K (c • v) := by
  unfold aux_sym_4509
  refine ⟨of_complex_lem_108 (of_subgroup_complex_lem aux_sym_6589) c, fun γ hγ _ y hy => ?_⟩
  have hy' := aux_iff_lem_90.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [eq_of_subgroup_complex_lem_4 aux_sym_6589 hγ hy']; ring

theorem complex_of_subgroup_lem_2 {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {K : ℕ} : aux_sym_4509 D Γ 1 K (0 : aux_sym_3583 D.n ℝ → ℂ) := by
  unfold aux_sym_4509
  exact ⟨complex_lem_261, fun γ _ _ y _ => by simp⟩

theorem aux_lem_24546 {D : AuxStruct54} {Z Z' : ℕ} {y : aux_sym_3583 D.n ℝ} (h : Z ≤ Z') (hT : AuxNs5263 D Z y) : AuxNs5263 D Z' y := by
  unfold AuxNs5263 at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have aux_sym_5944 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem aux_lem_23741 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → aux_sym_5046 D.n ℚ} {x : aux_sym_3583 D.n ℝ} (h : auxDef_11276 D y₀ t η T l x) (hT : T ≤ T') : auxDef_11276 D y₀ t η T' l x := by
  unfold auxDef_11276 aux_sym_5458 at *
  obtain ⟨⟨h_step_7003, aux_sym_4289, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨aux_lem_24546 hT h_step_7003, aux_sym_4289, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem of_subgroup_lem_22 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T T' k : ℕ} {f : aux_sym_4940 D} (hT : aux_sym_5356 D y₀ t η Γ B T k f) (h : T' ≤ T) : aux_sym_5356 D y₀ t η Γ B T' k f := by
  unfold aux_sym_5356 at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (aux_lem_23741 hx h)⟩

theorem of_subgroup_complex_lem_14 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T k k₀ : ℕ} {f : aux_sym_4940 D} {u : aux_sym_3583 D.n ℝ → ℂ} (hT : aux_sym_5356 D y₀ t η Γ B T k f) (hu : aux_sym_4509 D Γ 1 k₀ u) :
    aux_sym_5356 D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold aux_sym_5356 AuxNs366 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨of_complex_lem_484 (of_complex_lem_143 (of_subgroup_complex_lem hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := eq_of_subgroup_complex_lem_4 hu hγ (aux_mem_lem_1994 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem of_subgroup_complex_lem_20 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T K : ℕ} {F : aux_sym_4940 D} {v : aux_sym_3583 D.n ℝ → ℂ} (hT : aux_sym_5356 D y₀ t η Γ B T K F) (aux_sym_6589 : aux_sym_4509 D Γ 1 K v) (c : ℂ) :
    aux_sym_5356 D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold aux_sym_5356 AuxNs366 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨of_complex_lem_108 (of_complex_lem_572 (h1 i l hl y hy).1 (of_complex_lem_143 (of_subgroup_complex_lem aux_sym_6589) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := eq_of_subgroup_complex_lem_4 aux_sym_6589 hγ (aux_mem_lem_1994 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem of_subgroup_complex_lem_16 {D : AuxStruct54} {Γ Γ' : Subgroup (aux_sym_5527 D.n)} {l : aux_sym_5046 D.n ℚ} {K : ℕ} {v : aux_sym_3583 D.n ℝ → ℂ}
    (aux_sym_6589 : aux_sym_4509 D Γ' l K v) (h : Γ ≤ Γ') : aux_sym_4509 D Γ l K v := by
  unfold aux_sym_4509 at *
  exact ⟨aux_sym_6589.1, fun γ hγ => aux_sym_6589.2 γ (h hγ)⟩

theorem sum_mem_of_complex_finset_lem_3 {D : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → aux_sym_3583 D.n ℝ → ℂ)
    (h : ∀ j ∈ s, aux_sym_10278.AuxNs462 D l (F j)) : aux_sym_10278.AuxNs462 D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (complex_lem_261 (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact of_complex_lem_767 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_eq_lem_4402 {D : AuxStruct54} {γ : aux_sym_5527 D.n} {l : aux_sym_5046 D.n ℚ} (h : aux_sym_3395 γ * l = l * aux_sym_3395 γ) : aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ = l := by
  have h1 : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 := by
    unfold aux_sym_3395
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem sum_of_subgroup_complex_lem_2 {D : AuxStruct54} {y₀ : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {η : ℝ} {Γ : Subgroup (aux_sym_5527 D.n)}
    {B T k m : ℕ} {f : Fin m → aux_sym_4940 D} (hf : ∀ j, aux_sym_5356 D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    aux_sym_5356 D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold aux_sym_5356 AuxNs366 at *
  refine ⟨fun i l hl y hy => ⟨sum_mem_of_complex_finset_lem_3 _ _ fun j _ => of_complex_lem_108 ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem norm_sum_le_of_complex_lem_3 {D : AuxStruct54} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ)
    (h : ∀ j, aux_sym_2804 D k (F j) y ≤ 1) : aux_sym_2804 D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold aux_sym_2804 at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(aux_decl_156 D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(aux_decl_156 D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(aux_decl_156 D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem le_of_log_lem_6 (s B κ d₀ K Y aux_sym_10311 aux_sym_9065 e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (aux_sym_10311 + (aux_sym_9065 + e₁) * aux_sym_10311) + 2 * (5 ^ aux_sym_10311 * 3 ^ ((aux_sym_9065 + e₁) * aux_sym_10311) * ((aux_sym_9065 + e₁) * aux_sym_10311 + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ aux_sym_9065 + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ aux_sym_10311 ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (aux_sym_9065 + e₁) * aux_sym_10311 := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have aux_sym_9897 : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans aux_sym_9897 hB
  have h_step_2664 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h_step_49886 : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have h_step_13604 : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have h_step_14704 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have h_step_16686 : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have h_step_8188 : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have h_step_39010 : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have h_step_11496 : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ aux_sym_9065 ≤ A ^ aux_sym_9065 :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) aux_sym_9065
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (aux_sym_9065 + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ aux_sym_9065 ≤ A ^ (aux_sym_9065 + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have aux_sym_7858 : (s : ℝ) ^ e₁ ≤ A ^ (aux_sym_9065 + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have aux_sym_755 : (1 : ℝ) ≤ A ^ (aux_sym_9065 + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (aux_sym_9065 + e₁) := by linarith
  have aux_sym_5406 : ((s : ℝ) + κ) ^ aux_sym_10311 ≤ 5 ^ aux_sym_10311 * A ^ m := by
    calc ((s : ℝ) + κ) ^ aux_sym_10311 ≤ (5 * A ^ (aux_sym_9065 + e₁)) ^ aux_sym_10311 := pow_le_pow_left₀ (by positivity) hsum aux_sym_10311
      _ = 5 ^ aux_sym_10311 * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have h_step_35255 : ((s : ℝ) + κ) ^ aux_sym_10311 ≤ B := by
    refine le_trans aux_sym_5406 ?_
    have h_step_49251 : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with h_step_3799 | h_step_3799
    · have aux_sym_5044 : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ aux_sym_10311 * A ^ m ≤ ((s : ℝ) ^ 3) ^ aux_sym_10311 * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 aux_sym_10311) (pow_le_pow_left₀ (by linarith) aux_sym_5044 m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (aux_sym_10311 + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := h_step_49886
    · have aux_sym_9303 : 1 ≤ L := by linarith
      have aux_sym_5044 : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) h_step_49886
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) h_step_2664
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ aux_sym_10311 * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ aux_sym_10311 * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have aux_sym_4200 := Real.pow_div_factorial_le_exp L h_step_14704 (m + 1)
      rw [h_step_13604] at aux_sym_4200
      calc (5 : ℝ) ^ aux_sym_10311 * A ^ m ≤ 5 ^ aux_sym_10311 * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) aux_sym_5044 m) (by positivity)
        _ = (5 ^ aux_sym_10311 * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := aux_sym_4200
  exact_mod_cast h_step_35255

open scoped BoundedContinuousFunction

def auxDef_1238 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ // aux_sym_10258 D B (t p.1) p.2.1 ∧ p.2.2 ∈ aux_sym_4831 D (aux_sym_1372 p.2.1)}

instance h_step_10122 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) (B : ℕ) : TopologicalSpace (auxDef_1238 D t B) := ⊥

instance h_step_1101 (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℚ) (B : ℕ) : DiscreteTopology (auxDef_1238 D t B) := ⟨rfl⟩

def complexDef_219 {D : AuxStruct54} {t : Fin 2 → aux_sym_5046 D.n ℚ} {B : ℕ} (K : ℕ) (F : aux_sym_4940 D) (p : auxDef_1238 D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(aux_decl_156 D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem norm_eq_lem_91 {D : AuxStruct54} {t : Fin 2 → aux_sym_5046 D.n ℚ} {B : ℕ} (K : ℕ) (F : aux_sym_4940 D) (p : auxDef_1238 D t B) :
    ‖complexDef_219 K F p‖ = aux_sym_2804 D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold complexDef_219 aux_sym_2804; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def complexNormDef_33 {D : AuxStruct54} {t : Fin 2 → aux_sym_5046 D.n ℚ} {B : ℕ} (K : ℕ) (F : aux_sym_4940 D) (C : ℝ)
    (h : ∀ p : auxDef_1238 D t B, ‖complexDef_219 K F p‖ ≤ C) : auxDef_1238 D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (complexDef_219 K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (complexDef_219 K F x) (complexDef_219 K F y); linarith [h x, h y]

theorem eq_of_norm_lem_18 {D : AuxStruct54} {t : Fin 2 → aux_sym_5046 D.n ℚ} {B : ℕ} (K : ℕ) (F : aux_sym_4940 D) (C : ℝ)
    (h : ∀ p : auxDef_1238 D t B, ‖complexDef_219 K F p‖ ≤ C) (p : auxDef_1238 D t B) : complexNormDef_33 K F C h p = complexDef_219 K F p := rfl

def complexSumDef_12 {D : AuxStruct54} {m : ℕ} (f : Fin m → aux_sym_4940 D) (a : Fin m → ℂ) : aux_sym_4940 D := fun i l => ∑ j, a j • f j i l

def auxDef_2055 {D : AuxStruct54} {t : Fin 2 → aux_sym_5046 D.n ℚ} {B : ℕ} (i : Fin 2) (l : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ)
    (hl : aux_sym_10258 D B (t i) l) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : auxDef_1238 D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem aux_lem_6796 : aux_sym_10665.auxDef_10560 → aux_sym_10278.auxDef_10271 → expDef_4 → expLogDef_13 → AuxNs893 → complexSumDef_59 := by
  intro h_step_41740 h_step_9985 h_step_43515 h_step_16022 h_step_53858 η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_10311, aux_sym_6289, -, hA⟩ := h_step_43515 η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_9065, h_step_32496, -, hL⟩ := h_step_16022 D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_3979, hM⟩ := h_step_9985 D₀ h_step_26491.aux_sym_10990.1 n
  obtain ⟨c, h_step_54585, aux_sym_10160, hc⟩ : ∃ c : ℕ, aux_sym_10311 ≤ c ∧ aux_sym_9065 ≤ c ∧ 3 * (aux_sym_10311 + (aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) +
      2 * (5 ^ aux_sym_10311 * 3 ^ ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) * ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311 + 1).factorial) + 1 ≤ c :=
    ⟨3 * (aux_sym_10311 + (aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) + 2 * (5 ^ aux_sym_10311 * 3 ^ ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) *
      ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311 + 1).factorial) + 1 + aux_sym_10311 + aux_sym_9065, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813 k k₀ N z f hk hk₀ hB h_step_53547 hf
  have hΓ : Γ ≤ D.aux_sym_5807 3 := h_step_4813.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_step_41740 D
  have h_step_8739 : ∀ y ∈ D.X, 0 < aux_decl_156 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have aux_sym_4074 : 2 ≤ X + Y + 2 := by omega
  have h_step_53852 : c < 2 ^ c := Nat.lt_two_pow_self
  have h_step_18364 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left aux_sym_4074 c
  have h_step_26239 : aux_sym_10311 ≤ k₀ := by omega
  have h_step_22207 : (X + 2) ^ aux_sym_9065 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) aux_sym_9065) (Nat.pow_le_pow_right (by omega) aux_sym_10160)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_step_52375, h_step_24061, h_step_7645⟩ := hL D ι X t h_step_25827 hn hBC h_step_9502 B k₀ h_step_22207
  have h_step_39483 : aux_sym_4509 D Γ 1 k₀ u₀ := of_subgroup_complex_lem_16 h_step_52375.1 hΓ
  have hde : aux_decl_190 D ≤ n := by
    unfold aux_decl_190 aux_sym_3558
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ aux_sym_3979 * Y * (k₀ + k + 1) ^ aux_decl_190 D := ⟨_, rfl⟩
  have h_step_45763 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (aux_sym_3979 + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ aux_sym_3979 ≤ (X + Y + k + k₀ + 2) ^ aux_sym_3979 := Nat.pow_le_pow_left (by omega) aux_sym_3979
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ aux_decl_190 D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ aux_sym_3979 * Y * (k₀ + k + 1) ^ aux_decl_190 D ≤ (X + Y + k + k₀ + 2) ^ aux_sym_3979 * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (aux_sym_3979 + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ aux_sym_9065 := ⟨_, rfl⟩
  have h_step_17411 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have h_step_40286 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have h_step_9480 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_step_38926 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ aux_sym_9065 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 h_step_40286)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ aux_sym_10311 ≤ B := by
    have := le_of_log_lem_6 (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y aux_sym_10311 aux_sym_9065 (aux_sym_3979 + n + 1) c (by omega) (by omega) (by omega)
      h_step_45763 (by omega) hc hB h_step_38926
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, aux_sym_4509 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_step_25827 hn hBC h_step_4813 h1 h2
  have h_step_35489 : ∀ a, aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ c) k (complexSumDef_12 f a) := fun a => sum_of_subgroup_complex_lem_2 (fun j => (hf j).1) a
  have h_step_22123 : ∀ a, aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ aux_sym_10311) k (complexSumDef_12 f a) :=
    fun a => of_subgroup_lem_22 (h_step_35489 a) (Nat.pow_le_pow_right hB1 h_step_54585)
  have h_step_36575 : ∀ j i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold auxDef_5024 AuxNs366 at this; exact this
  have h_step_49649 : ∀ a i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => norm_sum_le_of_complex_lem_3 a (fun j => f j i l) y (fun j => h_step_36575 j i l hl y hy)
  have h_step_39431 : ∀ a i l y, aux_sym_10258 D B (t i) l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → aux_sym_4509 D Γ l k (complexSumDef_12 f a i l) := by
    intro a i l y hl hy
    have h := h_step_35489 a
    unfold aux_sym_5356 AuxNs366 at h
    unfold aux_sym_4509
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [aux_eq_lem_4402 hcomm] at e
  have aux_sym_8976 : ∀ a i l y, aux_sym_10258 D B (t i) l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → ∀ M : ℝ,
      (∀ y' ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * complexSumDef_12 f a i l) y' ≤ M) →
        aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have aux_sym_8036 : (aux_sym_2804 D k (complexSumDef_12 f a i l) '' aux_sym_4831 D (aux_sym_1372 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (aux_sym_2804 D k (complexSumDef_12 f a i l) '' aux_sym_4831 D (aux_sym_1372 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_step_49649 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_step_7645 Γ Y k (complexSumDef_12 f a i l) _ i l h_step_4813 hl (h_step_39431 a i l y hl hy)).2 hk
      (isLUB_csSup aux_sym_8036 hbdd)
    calc aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ sSup (aux_sym_2804 D k (complexSumDef_12 f a i l) '' aux_sym_4831 D (aux_sym_1372 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : auxDef_1238 D t B), ‖complexDef_219 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_eq_lem_91]
    show aux_sym_2804 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [eq_of_complex_lem_137]
    have a1 := h_step_24061 _ (aux_mem_lem_1994 p.2.2)
    have a2 := h_step_36575 j _ _ p.2.1 _ p.2.2
    have a3 := le_of_complex_lem_104 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have aux_sym_6438 := le_of_complex_lem_104 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (auxDef_1238 D t B →ᵇ ℂ),
      g = fun j => complexNormDef_33 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have h_step_2441 : ∀ (a : Fin (N + 1) → ℂ) (p : auxDef_1238 D t B),
      (∑ j, a j • g j) p = complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, eq_of_norm_lem_18, complexDef_219, complexSumDef_12, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (auxDef_1238 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, aux_sym_4509 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complexDef_219 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', of_subgroup_complex_lem_5 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold complexDef_219; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, complex_of_subgroup_lem_2, fun p => by simp [complexDef_219]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, of_subgroup_complex_lem_23 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold complexDef_219; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_step_14838 : ∀ φ, φ ∈ V ↔ ∃ w, aux_sym_4509 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complexDef_219 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have h_step_51279 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, aux_sym_4509 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : auxDef_1238 D t B →ᵇ ℂ) p = complexDef_219 (k₀ + k) (fun _ _ => w) p := fun φ => (h_step_14838 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : auxDef_1238 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(aux_decl_156 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold complexDef_219; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (aux_mem_lem_1994 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => h_step_53547.2 _ (hW φ).1
    choose b hb using hb
    have h_step_3260 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_step_3260.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (auxDef_1238 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_step_1048 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h_step_40784 : ∀ i l y, aux_sym_10258 D B (t i) l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply aux_sym_8976 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (auxDef_2055 i l y' hl hy')
      rw [h_step_2441, norm_eq_lem_91] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_step_5638 : ∀ i l, complexSumDef_12 f a i l = (m : ℂ) • complexSumDef_12 f a' i l := by
      intro i l; funext y
      have h_step_11822 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [complexSumDef_12, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_step_34844 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_step_25799 : auxDef_5024 D t B k (complexSumDef_12 f a') 1 := by
      unfold auxDef_5024 AuxNs366; intro i l hl y hy
      have h1 := h_step_40784 i l y hl hy
      rw [h_step_5638, norm_eq_of_complex_lem_10, h_step_34844] at h1
      nlinarith [le_of_complex_lem_104 D k (complexSumDef_12 f a' i l) y]
    obtain ⟨v', hv', h_step_49380⟩ := hA D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813 k k₀ κ (complexSumDef_12 f a') u₀ h_step_26239 hBA (h_step_22123 a')
      h_step_25799 h_step_39483 h_step_24061
    unfold auxDef_5024 AuxNs366 at h_step_49380
    have h_step_19575 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : auxDef_1238 D t B, ‖complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p -
        complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_step_5638 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p - complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a' i l - v') p := by
        unfold complexDef_219
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(aux_decl_156 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_step_34844, norm_eq_lem_91]
      exact mul_le_mul_of_nonneg_left (h_step_49380 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : auxDef_1238 D t B, ‖complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [h_step_2441] at h2
      have h3 := norm_sub_norm_le (complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p)
        (complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨complexNormDef_33 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_step_14838 _).mpr ⟨(m : ℂ) • v', of_subgroup_complex_lem_23 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - complexNormDef_33 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, eq_of_norm_lem_18, h_step_2441]
      exact hdiff p
    have h_step_3918 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have aux_sym_5488 : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_step_39658 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log aux_sym_5488, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - complexNormDef_33 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_step_3918 hnorm (norm_nonneg _) aux_sym_5488.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_step_39658 aux_sym_5488.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ aux_sym_5488.ne', one_mul]
  have h_step_7080 := h_step_53858 (auxDef_1238 D t B →ᵇ ℂ) U V (min N d₀) h_step_51279 h_step_1048
  have h_step_32633 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_step_21558 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_step_21558.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans h_step_7080
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h_step_32633
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold AuxNs366
  intro i l hl y hy
  have aux_sym_6647 : ∀ y' ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * complexSumDef_12 f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (auxDef_2055 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [h_step_2441] at h1
    have h2 := norm_eq_lem_91 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) (auxDef_2055 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := aux_sym_8976 a i l y hl hy 0 aux_sym_6647
  rw [mul_zero] at h1
  have h2 : aux_sym_2804 D k (complexSumDef_12 f a i l) y = 0 := le_antisymm h1 (le_of_complex_lem_104 _ _ _ _)
  unfold aux_sym_2804 at h2
  have hsq : 0 < √(aux_decl_156 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (h_step_8739 y (aux_mem_lem_1994 hy)) k)
  have h3 : ‖complexSumDef_12 f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [complexSumDef_12, Finset.sum_apply] using h3

end aux_sym_6671.aux_sym_6529
