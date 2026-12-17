module
public import Proofs.NumberField.NumberFieldDerivationMvpoly34
import Proofs.NumberField.NumberFieldMvpolyFinrankLe37

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
  aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_1085 aux_sym_10705 aux_sym_9639 aux_sym_6400 log_le_lem_384)

namespace AuxNs4406

theorem aux_sym_2127 {g s : ℕ} {G : ℕ → ℕ} (hG : AuxNs5212 (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.aux_sym_266 g
  have h2 := hG.aux_sym_266 (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.aux_le_lem_5683 hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.aux_le_lem_5421 ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end AuxNs4406

theorem aux_lem_32363 : AuxNs5494.AuxNs4406 := by
  intro hS s N e err hC h_step_1806 h_step_15831 g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, h_step_32314, hHG, h_step_16026, hs⟩ := hC g
  have hK := AuxNs4406.aux_sym_2127 hG hs
  have aux_sym_6613 : m ≤ g := by have := hB.2.1; omega
  rcases Dual.aux_sym_3478 hS h_step_15831 hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (h_step_32314 g (aux_sym_1085 P b) T m 0 _ _ hT hB' hD).1
  have h_step_22058 : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have h_step_47354 : g ≤ G g := by have := hG.aux_sym_266 g; omega
  have h_step_5858 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have h_step_18801 : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    h_step_16026 (G g) (aux_sym_1085 P b) T (fun i => f i / δ ^ m) hT (aux_sym_9639 h_step_47354 hB.1) hA h_step_5858 F z
      (fun x hx => hz.aux_sym_7162 x (aux_sym_10705 h_step_22058 hx))
  have h_step_14704 := log_le_lem_384 F
  have h_step_4308 := h_step_1806 g (finrank ℚ F) _ h_step_14704
  have aux_sym_6804 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := AuxNs552.le_of_number_field_lem_43 P (z.val ∘ P.x)
  have aux_sym_8602 : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) aux_sym_6653.le
  have h_step_24047 : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg h_step_4308 aux_sym_6653.le
  have aux_sym_5336 : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have aux_sym_5555 : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have aux_sym_3657 : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have h_step_37854 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.logSumDef_13 (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ aux_sym_6653]
      calc logHeight (z.val ∘ P.x) ≤ _ := h_step_18801
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ aux_sym_6653.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have aux_sym_10642 : z.val 0 = 0 := by
        rw [aux_sym_6400 z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, aux_sym_10642]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.logSumDef_13 (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_4308) aux_sym_6653.le
      have aux_sym_10146 : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) aux_sym_6804
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.logSumDef_13 (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (aux_sym_1085 P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have h_step_30459 : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH h_step_37854
    have aux_sym_7858 := mul_le_mul_of_nonneg_right h_step_30459 aux_sym_8602
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right aux_sym_5336 ht
  have f2 := mul_le_mul_of_nonneg_right aux_sym_3657 aux_sym_6804
  have aux_sym_2616 : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right aux_sym_5336 h_step_24047
  have aux_sym_9157 : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [aux_sym_9157] at key
  nlinarith

end aux_sym_5167.AuxNs5494
