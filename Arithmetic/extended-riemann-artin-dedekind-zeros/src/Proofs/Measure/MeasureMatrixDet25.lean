module

public import Proofs.Measure.MeasureZmodDist57
public import Proofs.Measure.MeasureDistLogLe14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434.MeasureMatrixNs44

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs124

theorem of_nnreal_lem_323 {L : Type*} [aux_sym_7861 L] {y : aux_sym_6440 L} {r R : ℝ} (hy : aux_sym_740 y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).AuxNs381 R := by
  have hw : y.AuxNs381 r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem dist_le_lem_148 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (hM : aux_sym_127 (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (aux_sym_6589 : v.AuxNs381 (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (aux_sym_10033.aux_decl_664 R x) x ≤ 1 + 2 * ε := by
  have hc : aux_sym_6440.aux_decl_133 (R : ℝ≥0) v = v := aux_sym_6440.AuxNs381.aux_eq_lem_10710 (R := (R : ℝ≥0)) (by simpa using aux_sym_6589)
  have hlip : dist (aux_sym_6440.aux_decl_133 (R : ℝ≥0) x) v ≤ dist x v := by
    have := (aux_sym_6440.of_nnreal_lem_366 (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have h_step_43166 : dist (aux_sym_6440.aux_decl_133 (R : ℝ≥0) x) (aux_sym_10033.aux_decl_664 R x) ≤ 1 := by
    have := aux_sym_6440.dist_le_lem_299 (L := M.Sub Unit) (θ := 0) one_pos (aux_sym_6440.aux_decl_133 (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [aux_sym_10033.aux_decl_664] using this
  calc dist (aux_sym_10033.aux_decl_664 R x) x ≤ dist (aux_sym_10033.aux_decl_664 R x) (aux_sym_6440.aux_decl_133 (R : ℝ≥0) x) + dist (aux_sym_6440.aux_decl_133 (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (aux_sym_6440.aux_decl_133 (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add h_step_43166 (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem aux_le_lem_9563 {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one aux_sym_4786]; linarith
  nlinarith

theorem dist_nnreal_le_lem_5 (hS : expNnrealDef_4) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z →
      ∃ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := dist_nnreal_le_lem_18 hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J k ν hν hH σ' _ R hR₁ _ Z aux_sym_5944 => ?_⟩
  have hz : ∀ u, dist (aux_sym_10033.aux_decl_664 R (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z))
      (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_step_10179 J (ν u) (hH u)).2.2.2.1 Z aux_sym_5944
    refine dist_le_lem_148 w.A.mass (v := σ' • y) (of_nnreal_lem_323 hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => aux_sym_3825 (ν u)
            det := fun u => by simp [aux_sym_3825, Matrix.det_fin_two]
            aux_sym_6434 := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [aux_sym_3825, eq_comm] using this
            z := fun u => aux_sym_10033.aux_decl_664 R (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => aux_sym_10033.aux_lem_6400 R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end aux_sym_10207.aux_sym_5838.AuxNs5434.MeasureMatrixNs44

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs124

theorem dist_nnreal_le_lem_16 (hS : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z →
      ∃ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := MeasureMatrixNs44.dist_nnreal_le_lem_5 hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J k ν hν hH σ' h1 R hR₁ hR₂ Z aux_sym_5944
    => ?_⟩
  obtain ⟨D, hg, h_step_30612, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_step_10179 J ν hν hH σ' h1 R hR₁ hR₂ Z aux_sym_5944
  have h_step_2030 := MeasureMatrixNs44.aux_le_lem_9563 sc.aux_sym_5686 σ'.coe_nonneg
  exact ⟨D, hg, h_step_30612, fun u => (hd u).trans (by linarith)⟩

end aux_sym_10207.aux_sym_5838.AuxNs5434
