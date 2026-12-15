module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
import Proofs.CoreArithmetic.DualTensorLiouville10

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Ω] {g : ℕ}

namespace SchemesCurvesNs20

theorem schemes_curves_eq_lem_3798 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    sum_eq_lem_32 L ψ T = ψ • sum_eq_lem_32 L 1 T := by
  simp [sum_eq_lem_32, smul_smul]

theorem artin_galois_eq_lem_2908 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    sum_eq_lem_32 L (-ψ) T = -sum_eq_lem_32 L ψ T := by
  simp [sum_eq_lem_32, neg_smul]

theorem schemes_curves_eq_zero_lem_150 {s : ArtinGaloisDefsNs6} {w : Valuation Ω ℝ≥0} (h : CoreArithmeticNs1794 s w) : IsArtinGaloisExistsPred20 s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem matrix_linear_ne_zero_lem_174 (hB : MatrixLinearRelationsNs) {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent ArtinGaloisStruct462 T) (hψ : ψ ≠ 0) : sum_eq_lem_32 ArtinGaloisStruct462 ψ T ≠ 0 := by
  rw [schemes_curves_eq_lem_3798]
  exact smul_ne_zero hψ ((hB ArtinGaloisStruct462 K n T).2.1.1 hT)

theorem schemes_curves_prop_lem_1574 (hB : MatrixLinearRelationsNs) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : IsFrame w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : sum_eq_lem_32 ArtinGaloisStruct462 α V = sum_eq_lem_32 ArtinGaloisStruct462 β U ∨ sum_eq_lem_32 ArtinGaloisStruct462 α V = -sum_eq_lem_32 ArtinGaloisStruct462 β U)
    (hβ : β ≠ 0) (hw : w α = w β) : IsFrame w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have diff_det_eq_of_matrix_lem_6 : ∀ φ : Ω, sum_eq_lem_32 ArtinGaloisStruct462 φ V = sum_eq_lem_32 ArtinGaloisStruct462 (φ * A.det) U := fun φ => (hB ArtinGaloisStruct462 Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, sum_eq_lem_32 ArtinGaloisStruct462 ψ U = sum_eq_lem_32 ArtinGaloisStruct462 ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB ArtinGaloisStruct462 Ω n U).2.2 hU.basis).1 (sum_eq_lem_32 ArtinGaloisStruct462 ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have zmodDef_48 : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((diff_det_eq_of_matrix_lem_6 α).symm.trans h)]
    · rw [uniq _ _ (((diff_det_eq_of_matrix_lem_6 α).symm.trans h).trans (artin_galois_eq_lem_2908 β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have h_le_hyp_12580 : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, zmodDef_48, hw]
  have h_det_ne_zero_hyp_64 : A.det ≠ 0 := fun h₀ => by simp [h₀] at h_le_hyp_12580
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have h_mem_hyp_2742 : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_det_ne_zero_hyp_64, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, h_le_hyp_12580, inv_one, one_mul]
    exact hadj i j
  have h_step_hyp_40914 : ∀ j, KaehlerDifferential.D ArtinGaloisStruct462 Ω (U j) = ∑ k, N j k • KaehlerDifferential.D ArtinGaloisStruct462 Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, h_mem_hyp_2742]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB ArtinGaloisStruct462 Ω n U).2.2 hU.basis).2.1 V ((hB ArtinGaloisStruct462 Ω n V).2.1.2 ?_)
    rw [diff_det_eq_of_matrix_lem_6 1, one_mul, schemes_curves_eq_lem_3798]
    exact smul_ne_zero h_det_ne_zero_hyp_64 ((hB ArtinGaloisStruct462 Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [h_step_hyp_40914, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end SchemesCurvesNs20

public theorem schemes_curves_eq_lem_3906 (hP : SchemesCurvesNs56) (a b : F →ₐ[ArtinGaloisStruct462] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : LinearRecurrenceNs4 ArtinGaloisStruct462 x) (h : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ T) (h' : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ' T') :
    IsMatrixMatrixExistsPred26 a b φ x = sum_eq_lem_32 ArtinGaloisStruct462 (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[ArtinGaloisStruct462] Ω) := fun j => bif j then b else a
  let e : Fin (g + g) ≃ Bool × Fin g := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm
  have key := hP Bool (fun _ => F) Ω i g (g + g) e (fun _ => φ) (fun j => bif j then ψ' else ψ) (fun _ => x)
    (fun j => bif j then T' else T) (fun _ => hx) (fun j => by cases j <;> assumption)
  have vec : ∀ y y' : Fin g → F, (fun n => i (e n).1 ((bif (e n).1 then y' else y) (e n).2)) =
      Fin.append (a ∘ y) (b ∘ y') := by
    intro y y'
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n <;>
      simp only [e, i, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left, Fin.append_right] <;> simp
  calc IsMatrixMatrixExistsPred26 a b φ x = sum_eq_lem_32 ArtinGaloisStruct462 (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold IsMatrixMatrixExistsPred26
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = sum_eq_lem_32 ArtinGaloisStruct462 (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem schemes_curves_eq_lem_1748 : IsCoreArithmeticEqPred372 := by
  intro K h_mem_hyp_2840 F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ h_step_hyp_63322 hw h_supp_mem_hyp_54 h₁ h₂
  have weak := SchemesCurvesNs20.schemes_curves_eq_zero_lem_150 hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.core_arithmetic_eq_lem_4258 F s (mvpolyPolyDerivDef_50 w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.core_arithmetic_eq_lem_4258 F s (mvpolyPolyDerivDef_50 w b) g).2 _ _ h₂
  subst v₁ v₂
  have wittSubspaceDef_840 : IsFrame w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (h_mem_hyp_2840 F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 h_supp_mem_hyp_54
  have h_step_hyp_1088 : CoreArithmeticNs1794 s (mvpolyPolyDerivDef_50 w c) := hw.tensorLiouvilleDef_10 c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, ArtinGaloisStruct134 s (mvpolyPolyDerivDef_50 w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower ArtinGaloisStruct462 F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.core_arithmetic_eq_lem_15168 F Φ s w g (g + g) x _ hx wittSubspaceDef_840.basis (K.core_arithmetic_eq_lem_8938 Φ s w _ _ hw wittSubspaceDef_840)
    exact (K.core_arithmetic_eq_lem_4258 F s (mvpolyPolyDerivDef_50 w c) g).1 T' h_step_hyp_1088 hT' hG
  obtain ⟨h_step_hyp_37786, e₃, -⟩ := ((K.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g T₃).2.2 c₃.frame.basis).1 (sum_eq_lem_32 ArtinGaloisStruct462 φ x)
  refine ⟨mvpolyPolyDerivDef_50 w c h_step_hyp_37786, ⟨h_step_hyp_1088, T₃, h_step_hyp_37786, c₃.frame, e₃, rfl⟩, ?_⟩
  have coreArithmeticDef_2424 : IsMatrixMatrixExistsPred26 a b φ x = sum_eq_lem_32 ArtinGaloisStruct462 (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    schemes_curves_eq_lem_3906 K.core_arithmetic_eq_lem_23826 a b hx e₁ e₂
  have polynomial_rings_eq_lem_934 : IsMatrixMatrixExistsPred26 c b φ x = sum_eq_lem_32 ArtinGaloisStruct462 (c h_step_hyp_37786 * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    schemes_curves_eq_lem_3906 K.core_arithmetic_eq_lem_23826 c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[ArtinGaloisStruct462] Φ} {T : Fin g → F}, IsFrame (mvpolyPolyDerivDef_50 w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have h_ne_zero_hyp_1916 : sum_eq_lem_32 ArtinGaloisStruct462 φ x ≠ 0 := SchemesCurvesNs20.matrix_linear_ne_zero_lem_174 K.core_arithmetic_eq_lem_16476 hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_1916 (by rw [e₁]; simp [sum_eq_lem_32])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_1916 (by rw [e₂]; simp [sum_eq_lem_32])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have h_eq_hyp_9490 := fun ω t => (K.core_arithmetic_eq_lem_4258 Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c h_step_hyp_37786 * b ψ₂) := by
    have wittSubspaceDef_592 : IsArtinGaloisExistsPred332 s w (IsMatrixMatrixExistsPred26 a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, wittSubspaceDef_840, coreArithmeticDef_2424, rfl⟩
    rcases h_step_hyp_63322 with h | h
    · exact (h_eq_hyp_9490 _ _ wittSubspaceDef_592).2 _ _ (integral c₃.frame) (by rw [← h, polynomial_rings_eq_lem_934])
    · have := (h_eq_hyp_9490 _ _ wittSubspaceDef_592).2 _ (-(c h_step_hyp_37786 * b ψ₂)) (integral c₃.frame)
        (by rw [SchemesCurvesNs20.artin_galois_eq_lem_2908, ← polynomial_rings_eq_lem_934, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have h_le_hyp_8690 : mvpolyPolyDerivDef_50 w a ψ₁ ≤ mvpolyPolyDerivDef_50 w c h_step_hyp_37786 := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨h_le_hyp_8690, fun hf => le_antisymm ?_ h_le_hyp_8690, fun heq => ?_⟩
  · have h_eq_hyp_4314 := (h_mem_hyp_2840 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have h_ne_hyp_412 : IsArtinGaloisExistsPred332 s w (IsMatrixMatrixExistsPred26 c b φ x) (w (c h_step_hyp_37786 * b ψ₂)) := ⟨hw, _, _, h_eq_hyp_4314, polynomial_rings_eq_lem_934, rfl⟩
    have le₂ : w (c h_step_hyp_37786 * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases h_step_hyp_63322 with h | h
      · exact (h_eq_hyp_9490 _ _ h_ne_hyp_412).2 _ _ (integral c₁.frame) (by rw [h, coreArithmeticDef_2424])
      · have := (h_eq_hyp_9490 _ _ h_ne_hyp_412).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, coreArithmeticDef_2424, SchemesCurvesNs20.artin_galois_eq_lem_2908])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (h_mem_hyp_2840 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (SchemesCurvesNs20.schemes_curves_prop_lem_1574 K.core_arithmetic_eq_lem_16476 wittSubspaceDef_840
      (integral c₃.frame) (by rw [← coreArithmeticDef_2424, ← polynomial_rings_eq_lem_934]; exact h_step_hyp_63322)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
