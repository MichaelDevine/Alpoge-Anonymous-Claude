module
public import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasurableMeasureIntegralEq38

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1686
variable (w : AuxNs1686)

theorem dist_le_lem_28 {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.aux_sym_49 x R B e)
    (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.AuxNs1526 (y ⊞₂ z) ∧
      aux_sym_740 (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : AuxNs26) (K : ℝ), 0 < K → ω.AuxNs6603 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.auxDef_6224 P (y ⊞₂ z)) (w.A.auxDef_6224 P y ⊞₂ w.A.auxDef_6224 P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_step_24935⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, aux_sym_706, aux_sym_6822, h_step_23599⟩ := aux_sym_4249.aux_sym_1256.dist_log_le_lem_22 w.aux_sym_8186 hy₀ hz₀ hδ hS hS'
  have h_step_12408 : 0 ≤ R := aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_189 hy₀.range (aux_sym_4249.aux_sym_1256.aux_eq_lem_4943 _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω f aux_sym_706 hK (aux_sym_6822 ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(h_step_23599 P).1.trans hSK, (h_step_23599 P).2.trans (by linarith)⟩

theorem dist_sqrt_le_lem_4 {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.aux_sym_49 x R B e)
    (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : AuxNs26) (h : ω.AuxNs6603 ε fun P => dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_step_24935⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, aux_sym_706, aux_sym_6822, h_step_23599⟩ := aux_sym_4249.aux_sym_1256.dist_log_le_lem_22 w.aux_sym_8186 hy₀ hz₀ hδ hS hS'
  have h_step_12408 : 0 ≤ R := aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_189 hy₀.range (aux_sym_4249.aux_sym_1256.aux_eq_lem_4943 _)
  have hS0 : 0 ≤ S := by linarith
  have hm := AuxNs26.lt_of_log_sum_lem ω f aux_sym_706 hK (aux_sym_6822 ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := aux_sym_4249.aux_sym_1256.aux_lem_20003 P y x
  have aux_sym_4352 := aux_sym_4249.aux_sym_1256.aux_lem_20003 P x' z
  have h_step_30032 : dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') (w.A.auxDef_6224 P z)
    rw [dist_comm x' z] at aux_sym_4352
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) ^ 2 + 8 * S * K := (h_step_23599 P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have aux_sym_4074 : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) := dist_nonneg
  have aux_sym_6653 : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem dist_le_lem_162 (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') ≤ dist x x' := by
  exact aux_sym_4249.aux_sym_1256.aux_lem_20003 P x x'

theorem aux_sym_49.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.aux_sym_49 x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.aux_sym_49 x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem aux_sym_49.of_dist_lem_15 {x x' : w.A.M.F} {R B e r : ℝ} (h : w.aux_sym_49 x R B e) (hx : dist x x' ≤ r) :
    w.aux_sym_49 x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end AuxNs1686

end aux_sym_9833
