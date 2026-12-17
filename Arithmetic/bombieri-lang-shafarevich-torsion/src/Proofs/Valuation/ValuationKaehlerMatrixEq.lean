module
public import Proofs.General.AuxDefs20
import Proofs.Valuation.ValuationRingHomAlgHom

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Ω] {g : ℕ}

namespace AuxNs132

theorem aux_eq_lem_15464 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    aux_sym_198 L ψ T = ψ • aux_sym_198 L 1 T := by
  simp [aux_sym_198, smul_smul]

theorem aux_eq_lem_4813 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    aux_sym_198 L (-ψ) T = -aux_sym_198 L ψ T := by
  simp [aux_sym_198, neg_smul]

theorem aux_lem_26304 {s : aux_sym_3292} {w : Valuation Ω ℝ≥0} (h : AuxNs3083 s w) : valuationAlgHomNnrealDef s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem aux_ne_zero_lem_216 (hB : AuxNs1400) {K : Type} [Field K] [Algebra aux_sym_7787 K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent aux_sym_7787 T) (hψ : ψ ≠ 0) : aux_sym_198 aux_sym_7787 ψ T ≠ 0 := by
  rw [aux_eq_lem_15464]
  exact smul_ne_zero hψ ((hB aux_sym_7787 K n T).2.1.1 hT)

theorem of_valuation_nnreal_lem_15 (hB : AuxNs1400) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : AuxNs564 w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : aux_sym_198 aux_sym_7787 α V = aux_sym_198 aux_sym_7787 β U ∨ aux_sym_198 aux_sym_7787 α V = -aux_sym_198 aux_sym_7787 β U)
    (hβ : β ≠ 0) (hw : w α = w β) : AuxNs564 w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have aux_sym_6395 : ∀ φ : Ω, aux_sym_198 aux_sym_7787 φ V = aux_sym_198 aux_sym_7787 (φ * A.det) U := fun φ => (hB aux_sym_7787 Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, aux_sym_198 aux_sym_7787 ψ U = aux_sym_198 aux_sym_7787 ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB aux_sym_7787 Ω n U).2.2 hU.basis).1 (aux_sym_198 aux_sym_7787 ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have aux_sym_1515 : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((aux_sym_6395 α).symm.trans h)]
    · rw [uniq _ _ (((aux_sym_6395 α).symm.trans h).trans (aux_eq_lem_4813 β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have h_step_45134 : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, aux_sym_1515, hw]
  have h_step_53626 : A.det ≠ 0 := fun h₀ => by simp [h₀] at h_step_45134
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have h_step_35558 : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_step_53626, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, h_step_45134, inv_one, one_mul]
    exact hadj i j
  have h_step_36136 : ∀ j, KaehlerDifferential.D aux_sym_7787 Ω (U j) = ∑ k, N j k • KaehlerDifferential.D aux_sym_7787 Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, h_step_35558]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB aux_sym_7787 Ω n U).2.2 hU.basis).2.1 V ((hB aux_sym_7787 Ω n V).2.1.2 ?_)
    rw [aux_sym_6395 1, one_mul, aux_eq_lem_15464]
    exact smul_ne_zero h_step_53626 ((hB aux_sym_7787 Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [h_step_36136, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end AuxNs132

public theorem eq_of_alg_hom_lem_285 (hP : AuxNs590) (a b : F →ₐ[aux_sym_7787] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : AuxNs146 aux_sym_7787 x) (h : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ T) (h' : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ' T') :
    auxDef_13617 a b φ x = aux_sym_198 aux_sym_7787 (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[aux_sym_7787] Ω) := fun j => bif j then b else a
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
  calc auxDef_13617 a b φ x = aux_sym_198 aux_sym_7787 (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold auxDef_13617
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = aux_sym_198 aux_sym_7787 (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem aux_lem_14161 : auxDef_1816 := by
  intro K h_step_36822 F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ h_step_56076 hw h_step_31574 h₁ h₂
  have weak := AuxNs132.aux_lem_26304 hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.aux_sym_2018 F s (aux_sym_6637 w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.aux_sym_2018 F s (aux_sym_6637 w b) g).2 _ _ h₂
  subst v₁ v₂
  have aux_sym_8902 : AuxNs564 w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (h_step_36822 F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 h_step_31574
  have h_step_909 : AuxNs3083 s (aux_sym_6637 w c) := hw.aux_sym_254 c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, ValuationNnrealStruct s (aux_sym_6637 w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower aux_sym_7787 F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.aux_sym_6584 F Φ s w g (g + g) x _ hx aux_sym_8902.basis (K.aux_sym_3934 Φ s w _ _ hw aux_sym_8902)
    exact (K.aux_sym_2018 F s (aux_sym_6637 w c) g).1 T' h_step_909 hT' hG
  obtain ⟨h_step_33367, e₃, -⟩ := ((K.aux_sym_7109 aux_sym_7787 F g T₃).2.2 c₃.frame.basis).1 (aux_sym_198 aux_sym_7787 φ x)
  refine ⟨aux_sym_6637 w c h_step_33367, ⟨h_step_909, T₃, h_step_33367, c₃.frame, e₃, rfl⟩, ?_⟩
  have aux_sym_9199 : auxDef_13617 a b φ x = aux_sym_198 aux_sym_7787 (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    eq_of_alg_hom_lem_285 K.aux_sym_10189 a b hx e₁ e₂
  have aux_sym_1632 : auxDef_13617 c b φ x = aux_sym_198 aux_sym_7787 (c h_step_33367 * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    eq_of_alg_hom_lem_285 K.aux_sym_10189 c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[aux_sym_7787] Φ} {T : Fin g → F}, AuxNs564 (aux_sym_6637 w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have h_step_51401 : aux_sym_198 aux_sym_7787 φ x ≠ 0 := AuxNs132.aux_ne_zero_lem_216 K.aux_sym_7109 hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact h_step_51401 (by rw [e₁]; simp [aux_sym_198])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact h_step_51401 (by rw [e₂]; simp [aux_sym_198])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have h_step_54207 := fun ω t => (K.aux_sym_2018 Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c h_step_33367 * b ψ₂) := by
    have aux_sym_6170 : valuationNnrealDef_17 s w (auxDef_13617 a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, aux_sym_8902, aux_sym_9199, rfl⟩
    rcases h_step_56076 with h | h
    · exact (h_step_54207 _ _ aux_sym_6170).2 _ _ (integral c₃.frame) (by rw [← h, aux_sym_1632])
    · have := (h_step_54207 _ _ aux_sym_6170).2 _ (-(c h_step_33367 * b ψ₂)) (integral c₃.frame)
        (by rw [AuxNs132.aux_eq_lem_4813, ← aux_sym_1632, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have h_step_31091 : aux_sym_6637 w a ψ₁ ≤ aux_sym_6637 w c h_step_33367 := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨h_step_31091, fun hf => le_antisymm ?_ h_step_31091, fun heq => ?_⟩
  · have h_step_24492 := (h_step_36822 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have h_step_50721 : valuationNnrealDef_17 s w (auxDef_13617 c b φ x) (w (c h_step_33367 * b ψ₂)) := ⟨hw, _, _, h_step_24492, aux_sym_1632, rfl⟩
    have le₂ : w (c h_step_33367 * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases h_step_56076 with h | h
      · exact (h_step_54207 _ _ h_step_50721).2 _ _ (integral c₁.frame) (by rw [h, aux_sym_9199])
      · have := (h_step_54207 _ _ h_step_50721).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, aux_sym_9199, AuxNs132.aux_eq_lem_4813])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (h_step_36822 F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (AuxNs132.of_valuation_nnreal_lem_15 K.aux_sym_7109 aux_sym_8902
      (integral c₃.frame) (by rw [← aux_sym_9199, ← aux_sym_1632]; exact h_step_56076)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end aux_sym_5167.aux_sym_6953.AuxNs4104
