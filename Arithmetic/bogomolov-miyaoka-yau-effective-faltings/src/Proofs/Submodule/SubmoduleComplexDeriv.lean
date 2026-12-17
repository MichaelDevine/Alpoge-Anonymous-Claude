import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open Metric Set

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem aux_lem_19057 (U : aux_sym_2191 X n) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem aux_sym_2191.of_complex_lem_303 (aux_sym_8186 : AuxNs263) {U V : aux_sym_2191 X n} {J : X → ℂ} (hU : U.auxDef_10289)
    (hV : U.auxDef_8378 V J) {f : X → ℂ} (hf : U.aux_sym_8435 f) : V.aux_sym_8435 f :=
  ((aux_sym_8186.change n X U V J hU hV).2.2.2 X id 1 (aux_lem_19057 U)).2.1 f hf

private theorem aux_le_lem_7200 {d : ℕ} (w : AuxStruct22 d) (l : Fin d) (h : w l = 1) : 1 ≤ aux_sym_1914 w := by
  unfold AuxNs5459.aux_sym_1914
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem aux_le_lem_837 {d : ℕ} (w : AuxStruct22 d) {C : ℝ} (h : ‖w‖ ≤ C) : aux_sym_1914 w ≤ d * C ^ 2 := by
  unfold AuxNs5459.aux_sym_1914
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem aux_eq_lem_2454 {d : ℕ} (t : ℂ) (w : AuxStruct22 d) : aux_sym_1914 (t • w) = ‖t‖ ^ 2 * aux_sym_1914 w := by
  simp only [AuxNs5459.aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_log_eq_of_complex_lem_2 (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem norm_log_eq_of_complex_lem_3 {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem aux_lem_1455 : auxDef_7183 := by
  intro aux_sym_8186 n d N c X _ U y κ T σ a hU hy hA v
  have mod := aux_sym_8186.aux_sym_11016 n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.AuxNs670 B → B ∈ Submodule.span ℝ {B | U.AuxNs670 B} :=
    fun h => Submodule.subset_span h
  have hα : U.AuxNs670 U.α := mod.2.2.2.2.2.2.1
  have hψ : U.AuxNs670 (aux_sym_18 y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (aux_le_lem_7200 (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.AuxNs670 B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have h_step_6903 : U.AuxNs627 (U.aux_sym_113 y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨h_step_6903, (mod.2.2.2.2.2.2.2.2 _ h_step_6903).1, fun γ => ?_⟩
  obtain ⟨hch, -, h_step_16355⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.aux_sym_4197 γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, h_step_5484⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).aux_sym_94 :=
    aux_sym_2191.of_complex_lem_303 aux_sym_8186 hU hch (hA.aux_sym_5811 γ) _ _ h_step_16355
  have aux_sym_4173 : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).aux_sym_94 :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ h_step_16355
  have aux_sym_5952 : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).aux_sym_94 := hch.2.2.2.2.1.1 _ _ h_step_16355
  have h_step_7725 : Differentiable ℂ (AuxNs225 (a γ) : AuxStruct22 n → ℂ) := by
    unfold AuxNs225
    fun_prop
  have h_step_41936 : ∀ ζ ∈ (T γ).aux_sym_94, AuxNs225 (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ) (T γ).aux_sym_94 :=
    (aux_sym_5952.mul (h_step_7725.differentiableOn.inv h_step_41936)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have h_step_9809 : ∀ ζ ∈ (T γ).aux_sym_94, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have aux_sym_8036 : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨aux_sym_8036, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ aux_sym_8036 this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).aux_sym_94, |aux_sym_18 y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨aux_sym_8036, h_step_40752⟩ := h_step_9809 ζ hζ
    have hpos : 0 < aux_sym_1914 (Y ζ) := lt_of_lt_of_le one_pos (aux_le_lem_7200 _ l h_step_40752)
    have aux_sym_1515 : aux_sym_18 y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (aux_sym_1914 (Y ζ)) := by
      have hn : aux_sym_1914 (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * aux_sym_1914 (Y ζ) := by rw [← aux_eq_lem_2454, ← hY ζ hζ]
      rw [aux_sym_18, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr aux_sym_8036)) hpos.ne']
      ring
    rw [aux_sym_1515, abs_of_nonneg (Real.log_nonneg (aux_le_lem_7200 _ l h_step_40752))]
    exact Real.log_le_log hpos (aux_le_lem_837 _ (h_step_5484 ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (aux_sym_4173.zpow (Or.inl fun ζ hζ => (h_step_9809 ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (h_step_9809 ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [norm_log_eq_of_complex_lem_3 (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    norm_log_eq_of_complex_lem_3 (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), norm_log_eq_of_complex_lem_2, norm_log_eq_of_complex_lem_2, norm_log_eq_of_complex_lem_2]
  simp only [aux_sym_2191.aux_sym_113, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (aux_sym_18 y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end aux_sym_5167.aux_sym_7962.aux_sym_279
