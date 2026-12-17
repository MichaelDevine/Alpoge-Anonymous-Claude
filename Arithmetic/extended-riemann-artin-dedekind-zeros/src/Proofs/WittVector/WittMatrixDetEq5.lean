module

public import Proofs.WittVector.WittMatrixDet28
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs3820

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_20 {n : ℕ} (hn : 0 < n) {x y : AuxNs265 p} (hxy : (p : AuxNs265 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : AuxNs265 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem witt_eq_of_matrix_lem_3 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (AuxNs265 p)}
    (hgh : ∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => witt_eq_lem_20 hn (hgh a b)

theorem det_eq_lem_57 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (AuxNs265 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem of_matrix_lem_45 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (AuxNs265 p)} {g : Matrix B B (AuxNs265 p)}
    (hL : AuxNs564 L) (hg : IsUnit g.det) : AuxNs564 (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← det_eq_lem_57]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold AuxNs564
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem of_matrix_lem_226 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (AuxNs265 p)) {g h : Matrix B B (AuxNs265 p)}
    (hgh : ∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : AuxNs265 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end AuxNs3820

open AuxNs3820 in
theorem aux_lem_8515 : AuxNs3820 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨aux_sym_6395, aux_sym_4717⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a aux_sym_5944 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, det_eq_lem_57, ← witt_eq_of_matrix_lem_3 hn hgh, ← det_eq_lem_57]
    exact (aux_sym_6395.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, h_step_42453⟩ := aux_sym_4717 Z L a aux_sym_5944 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_step_31441⟩ := h_step_42453 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) aux_sym_5944 (of_matrix_lem_45 (hL i) aux_sym_6395) (of_matrix_lem_226 (L i) hgh)
    have hi : aux_sym_7087 (aux_sym_2222 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_step_31441 i
    rw [hc] at hi
    exact hi

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
