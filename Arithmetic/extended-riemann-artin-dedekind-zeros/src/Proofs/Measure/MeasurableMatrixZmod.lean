module
public import Proofs.ZMod.ZmodNnreal12
public import Proofs.Measure.MeasurableMeasureZmod16
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodNnrealEq
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Matrix.MatrixDetFinsetMem

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasurableMatrixNs

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

theorem of_nnreal_lem_409 {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 n b) (hc : aux_sym_9833.AuxNs5949 n c) :
    auxDef_3059 n (a • nnrealDef_146 r b c) := by
  intro i
  obtain ⟨aux_sym_4348, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨aux_sym_7610, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := aux_sym_4348 m
    have h2 := aux_sym_7610 m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_146]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_146]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [nnrealDef_146, hbz m hm, hcz m hm]

theorem of_nnreal_lem_380 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 n b)
    (hc : aux_sym_9833.AuxNs5949 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    auxDef_3059 n ((3 * a) • nnrealDef_140 r a b c) := by
  intro i
  obtain ⟨aux_sym_4348, -, hba, hbz⟩ := hb
  obtain ⟨aux_sym_7610, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |aux_sym_7793 r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := aux_sym_4348 m
    have h2 := aux_sym_7610 m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * aux_sym_7793 r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_140]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i ≤ |aux_sym_7793 r i| := by
          calc (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i ≤ |(1 - 2 * μ / (3 * a)) * aux_sym_7793 r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |aux_sym_7793 r i| := abs_mul _ _
            _ ≤ 1 * |aux_sym_7793 r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |aux_sym_7793 r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, nnrealDef_140]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [nnrealDef_140, hbz m hm, hcz m hm]

theorem zmod_finset_lem_3 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    (T : 𝔅 → aux_decl_584 r) (hT : ∀ β, auxDef_3059 n (T β)) (t : ℤ) :
    w.aux_decl_413 P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => aux_sym_8814 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun β => zmodDef_34 (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_21 w P h7]
  congr 1
  set F : aux_sym_1797 → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => aux_sym_8814 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have h_step_33499 : AuxNs2909 F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => aux_sym_8814 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [aux_sym_8814]
        map_add' := fun g g' => by
          funext x
          simp [aux_sym_8814, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => aux_sym_8814 (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show aux_sym_8814 _ (aux_sym_8814 _ _) x.2 = g x
        rw [aux_sym_8814, aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]⟩
    exact aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).eq_zero_of_zmod_lem_25 (n := n) (E := fun x ω => F ω x) h_step_33499
  unfold aux_sym_9833.Cone.aux_decl_413 zmodDef_34 aux_sym_9833.Cone.aux_decl_413
  rw [← Finset.univ_product_univ, aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_400 hfl]
  intro x
  exact hmem x _ (aux_sym_9833.Cone.aux_sym_6999 _ (hT x.1 x.2))

end aux_sym_10207.AuxNs214.MeasurableMatrixNs
