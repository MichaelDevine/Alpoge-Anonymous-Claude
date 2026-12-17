module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDistDefs2
public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Measure.MeasureFilterEnnrealEq11

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs3135

variable {p : ℕ} [Fact p.Prime]

theorem matrix_lem_148 (σ : Type) [Fintype σ] [DecidableEq σ] : AuxNs564 (1 : Matrix σ σ (AuxNs265 p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (AuxNs265 p)) α l).coeff 0) = fun α => Pi.single α (1 : aux_sym_1256.aux_sym_7932 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold AuxNs564
  rw [key]
  convert (Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem aux_le_lem_6153 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem le_of_dist_lem_12 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |aux_sym_6129 x y - aux_sym_6129 x' y'| ≤ aux_sym_2804 x * ε + (aux_sym_2804 y + ε) * ε := by
  have first : |aux_sym_6129 x y - aux_sym_6129 x y'| ≤ aux_sym_2804 x * ε :=
    (aux_le_lem_3977 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (aux_sym_6881 x))
  have hny : aux_sym_2804 y' ≤ aux_sym_2804 y + ε := by
    have := dist_triangle y' y 0
    simp only [aux_sym_10020.aux_sym_2804] at *
    linarith
  have second : |aux_sym_6129 x y' - aux_sym_6129 x' y'| ≤ (aux_sym_2804 y + ε) * ε := by
    rw [aux_sym_876 x y', aux_sym_876 x' y']
    exact (aux_le_lem_3977 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((aux_sym_6881 y').trans hny))
  calc |aux_sym_6129 x y - aux_sym_6129 x' y'| = |(aux_sym_6129 x y - aux_sym_6129 x y') + (aux_sym_6129 x y' - aux_sym_6129 x' y')| := by ring_nf
    _ ≤ |aux_sym_6129 x y - aux_sym_6129 x y'| + |aux_sym_6129 x y' - aux_sym_6129 x' y'| := abs_add_le _ _
    _ ≤ aux_sym_2804 x * ε + (aux_sym_2804 y + ε) * ε := add_le_add first second

end AuxNs3135

open AuxNs3135 in
theorem aux_lem_5533 : AuxNs3135 := by
  intro h_step_10567 p _ _ W n ζ ξ κ _ _ hex h_step_39066 aux_sym_6778 A σ _ _ _ _ Z w a b aux_sym_5944 hw
  obtain ⟨κ₁, l, h_step_1297⟩ := hex.zeta
  obtain ⟨E, hE, h_step_42453⟩ := aux_sym_6778 (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (AuxNs265 p)))
    (fun i => if i then a else b) aux_sym_5944 hw fun _ => matrix_lem_148 σ
  have hG := h_step_1297.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |aux_sym_6129 (ξ Z w a) (ξ Z w b) - G| ≤
      (aux_sym_2804 (ξ Z w a) + aux_sym_2804 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := h_step_42453 ε hε
    have h_step_30885 : ∀ c : σ × Fin n → ℝ≥0, aux_sym_7087 (aux_sym_2222 hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (aux_sym_2222 hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_step_39066.base E c hE] at h
      exact (h_step_10567 p W.M fun _ => aux_sym_2222 hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have aux_sym_572 := h_step_30885 a (by simpa using hN true)
    have aux_sym_3338 := h_step_30885 b (by simpa using hN false)
    have hip : aux_sym_6129 (aux_sym_2222 hΦ (ζ E a)) (aux_sym_2222 hΦ (ζ E b)) = G := by
      rw [aux_sym_3844.aux_eq_lem_15852]; exact hG
    have := le_of_dist_lem_12 (ξ Z w a) (ξ Z w b) _ _ aux_sym_572 aux_sym_3338
    rw [hip] at this
    nlinarith
  have h0 := aux_le_lem_6153 (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
