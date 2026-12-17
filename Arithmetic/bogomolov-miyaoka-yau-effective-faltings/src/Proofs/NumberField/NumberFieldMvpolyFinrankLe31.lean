module
public import Proofs.NumberField.NumberFieldDerivationMvpoly34
import Proofs.NumberField.NumberFieldMvpolyFinrankLe37

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
  aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_1085 aux_sym_10705 aux_sym_6400 aux_lem_585 aeval_eq_lem_158 aux_le_lem_6255
  log_le_lem_384)

namespace aux_sym_7242

theorem aux_le_lem_6327 {g s : ℕ} {G : ℕ → ℕ} (hG : AuxNs5212 (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.aux_sym_266 g
  have h2 := hG.aux_sym_266 (G g)
  refine ⟨(hG.aux_le_lem_5421 (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.aux_le_lem_5421 ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end aux_sym_7242

theorem aux_lem_17032 : AuxNs5494.aux_sym_7242 := by
  intro hS s N e err hC h_step_1806 h_step_15831 g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, h_step_32314, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := aux_sym_7242.aux_le_lem_6327 hG hs
  have aux_sym_6613 : m ≤ g := by have := hB.2.1; omega
  have h_step_14704 := log_le_lem_384 F
  have h_step_4308 := h_step_1806 g (finrank ℚ F) _ h_step_14704
  have aux_sym_6804 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have aux_sym_5417 : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast aux_sym_6613); linarith) aux_sym_6804
  have h_step_38414 : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_4308) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have aux_sym_6647 : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [aux_sym_6647, logHeight_zero, zero_div]
    have h1 := AuxNs552.le_of_number_field_lem_43 P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.logSumDef_13 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) aux_sym_6804
    beta_reduce
    linarith
  rcases Dual.aux_sym_3478 hS h_step_15831 hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.logSumDef_13 (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (aux_sym_1085 P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (h_step_32314 g (aux_sym_1085 P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.aux_sym_582 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.aux_sym_7162 _ (aux_sym_10705 hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.aux_sym_7162 _ (aux_sym_10705 ((hG.aux_sym_582 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.aux_lem_253 hB.1.2.1 hss hz.aux_sym_7162 (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine aux_le_lem_6255 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := aeval_eq_lem_158 z P.x hxA (p i)
    have hj := aeval_eq_lem_158 z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← aux_lem_585 z hi.1 (hmem j), ← aux_lem_585 z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end aux_sym_5167.AuxNs5494
