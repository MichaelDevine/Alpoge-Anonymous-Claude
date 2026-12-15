import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical Matrix

namespace MatrixLinearNs566

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem tensor_liouville_eq_lem_944 : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem matrix_linear_lt_lem_356 (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem matrix_lt_lem_112 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def abelianHeightsDef_316 (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → IsMultiplicativeSpectrumPoint K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem lin_indep_prop_of_matrix_det_lem_2 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (abelianHeightsDef_316 (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [abelianHeightsDef_316, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have core_arithmetic_eq_lem_15176 : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have diff_det_eq_of_matrix_lem_6 : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact diff_det_eq_of_matrix_lem_6 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_15176⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem card_eq_lem_10 : Fintype.card (Fin (r + 1)) = finrank K (IsMultiplicativeSpectrumPoint K r) := by
  simp [Module.finrank_prod]

theorem matrix_linear_prop_of_matrix_det_lem_12 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (IsMultiplicativeSpectrumPoint K r), IsMatrixEqPred64 ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (lin_indep_prop_of_matrix_det_lem_2 ε hε) card_eq_lem_10, ?_, ?_⟩
  · intro i
    simp [abelianHeightsDef_316]
  · simp [abelianHeightsDef_316]

theorem schemes_curves_iff_lem_34 {M : Submodule K (IsMultiplicativeSpectrumPoint K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [tensor_liouville_eq_lem_944]; exact M.zero_mem
  | add a c _ _ ha hc => rw [matrix_linear_lt_lem_356]; exact M.add_mem ha hc
  | smul c a _ ha => rw [matrix_lt_lem_112]; exact M.smul_mem _ ha

theorem matrix_linear_eq_of_submodule_lem_110 {M : Submodule K (IsMultiplicativeSpectrumPoint K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (h_mem_hyp_2074 : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : IsMultiplicativeSpectrumPoint K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : IsMultiplicativeSpectrumPoint K r) ∈ M := by
    intro v
    have core_arithmetic_eq_lem_15176 : ((v, 0) : IsMultiplicativeSpectrumPoint K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [core_arithmetic_eq_lem_15176]
    exact M.sum_mem fun j _ => M.smul_mem _ (schemes_curves_iff_lem_34 E hE (h_mem_hyp_2074 ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : IsMultiplicativeSpectrumPoint K r) = (c / σ) • ((w, σ) : IsMultiplicativeSpectrumPoint K r) + ((v - (c / σ) • w, 0) : IsMultiplicativeSpectrumPoint K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem submodule_mem_lem_2 {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : ArtinGaloisNs206) (convexMeasureDef_662 : IsAbelianHeightsExistsPred240) (hL : CoreArithmeticValuesNs L t)
    (hx : CoreArithmeticValuesNs Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (IsMultiplicativeSpectrumPoint K r)} {D PolynomialRingsNs2010 PolynomialRingsNs1076 : ArtinGaloisNs28 K} (hS : PolynomialRingsNs1658 A A' κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076) :
    Submodule.span K (G : Set (IsMultiplicativeSpectrumPoint K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.artin_galois_eq_lem_5900 hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((convexMeasureDef_662 K ⊤).2.1 D u hu).1
  have h_ne_zero_hyp_2022 := ((convexMeasureDef_662 K ⊤).2.1 PolynomialRingsNs2010 θ hθ).1
  have hy0 := ((convexMeasureDef_662 K ⊤).2.1 (-PolynomialRingsNs1076) y hy).1
  set M := Submodule.span K (G : Set (IsMultiplicativeSpectrumPoint K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (IsMultiplicativeSpectrumPoint K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, h_step_hyp_2712⟩ := hS.val_fld_1726.1 b
  have h_mem_hyp_2074 : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := h_step_hyp_2712 (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact matrix_linear_eq_of_submodule_lem_110 _ hE h_mem_hyp_2074 w (mul_ne_zero (mul_ne_zero hu0 h_ne_zero_hyp_2022) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end MatrixLinearNs566

theorem matrix_linear_eq_lem_11622 : IsMatrixLinearEqPred1882 := by
  intro k h_step_hyp_7048 convexMeasureDef_662 L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 hS
  exact ⟨MatrixLinearNs566.submodule_mem_lem_2 k convexMeasureDef_662 hL hx hS, fun ε hε => MatrixLinearNs566.matrix_linear_prop_of_matrix_det_lem_12 ε hε⟩
