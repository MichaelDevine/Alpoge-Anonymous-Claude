module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.NumberField.NumberFieldMvpolyFinrankEq12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
open aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159 Real

namespace AuxNs3343

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem aux_sym_2227 (hS : AuxNs57 a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.aux_sym_266 g; omega
  have hpos : 1 ≤ G g := by have := hG.aux_sym_266 g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have h_step_21305 : G^[2 * (j + 1) * G g] g ≤ s := (hS.aux_sym_3857 h3 g).trans hs
  refine ⟨h_step_21305, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.aux_le_lem_5421 (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans h_step_21305
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.aux_le_lem_9459 _ g).trans h_step_21305))

theorem aeval_ne_zero_lem_5 (hG : AuxNs5212 a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : auxDef_11380 a P T) (hP : auxDef_4018 g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : AuxStruct13 P.K F}
    (hz : auxDef_12161 s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.aux_sym_266 g; have := hG.aux_sym_266 (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (AuxNs416.AuxNs5360.aux_sym_10705 hg (hP.2.2.1 b))
  have hq : AuxNs6360 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : aux_sym_9536 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.aux_lem_253 hT.1.1 hs hz ha hj)
  rwa [(aux_sym_7242.aeval_eq_lem_158 z P.x hx (P.g j)).2] at h0

end AuxNs3343

open AuxNs3343 in
theorem aux_lem_22059 : AuxNs3343 := by
  intro hPL hC a G G' hS h_step_32314 h_step_44322 g j s N E P T m k r f hT h_step_43326 hD hf aux_sym_706 hs F _ _ z hz
  have hG := hS.1
  obtain ⟨h_step_21305, h_step_958, hjs, aux_sym_4939⟩ := aux_sym_2227 hS hs
  have h_step_22058 : G g ≤ s := le_trans (by have := hG.aux_sym_266 (G g); omega) h_step_958
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) aux_sym_4939 : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : aux_sym_9762 F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : aux_sym_9762 F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : aux_sym_9762 F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : aux_sym_9762 F → ℝ := fun w => numberFieldDef_215 P (z.val ∘ P.x) w
  set B : aux_sym_9762 F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : aux_sym_9762 F, ∃ u, AuxNs564 s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => h_step_44322 g j₁ s N E P T m k r f hT h_step_43326 hD hf aux_sym_706 (by rw [hj₁]; exact h_step_21305) F z w hz
  obtain ⟨-, h_step_3501⟩ := h_step_32314 g P T m k r f hT h_step_43326 hD
  obtain ⟨hcf, hcs⟩ := h_step_3501 F z (AuxNs416.AuxNs5360.aux_lem_19923 h_step_22058 hz.aux_sym_7162)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have aux_sym_4153 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := AuxNs4844.norm_log_eq_lem hPL (z.val ∘ f)
  have aux_sym_2090 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    AuxNs4844.norm_log_eq_lem hPL (z.val ∘ P.x)
  have h_step_25932 : mt.support.Finite :=
    AuxNs4844.of_aeval_lem_12 hC P _ (aeval_ne_zero_lem_5 hG hT h_step_43326.1 h_step_958 hz.aux_sym_7162)
  have h_step_27344 : ∑ᶠ w, mt w = finrank ℚ F * P.logSumDef_13 (z.val ∘ P.x) := AuxNs4844.finrank_sum_eq_lem_6 hC P _
  have hBf : B.support.Finite := AuxNs4844.log_lem_65 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine AuxNs416.AuxNs5360.aux_le_lem_113 hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, aux_sym_7242.aux_sym_6400 z (one_mem _)]
    exact map_one z.φ
  have h_step_33088 : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_step_24276 : S.Finite := (((aux_sym_4153.1.union aux_sym_2090.1).union hcf).union h_step_25932).union hBf
  have h_step_18726 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_step_24276.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← AuxNs4844.sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).1]
    exact aux_sym_4153.2
  have e2 : ∑ w ∈ h_step_24276.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← AuxNs4844.sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.1]
    exact aux_sym_2090.2
  have aux_sym_7858 : ∑ w ∈ h_step_24276.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← AuxNs4844.sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.2.1]
    exact hcs'
  have aux_sym_755 : ∑ w ∈ h_step_24276.toFinset, mt w = finrank ℚ F * P.logSumDef_13 (z.val ∘ P.x) := by
    rw [← AuxNs4844.sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.2.2.1]
    exact h_step_27344
  have aux_sym_6595 : ∑ w ∈ h_step_24276.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← AuxNs4844.sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.2.2.2]
    exact hN N
  set aux_sym_9083 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set aux_sym_6077 := P.logSumDef_13 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have aux_sym_5952 : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have h_step_51548 : (0 : ℝ) < G g := by exact_mod_cast aux_sym_4939
  have h_step_52772 : (∑ w ∈ h_step_24276.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [aux_sym_5952, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ h_step_24276.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right aux_sym_7858 (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have h_step_36846 : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have h_step_52840 : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have h_step_27621 : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le h_step_33088
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have h_step_37235 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | h_step_8699
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_step_24276.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_step_24276.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, aux_sym_6595] at hsum
    have key : aux_sym_9083 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc aux_sym_9083 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [h_step_37235]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast h_step_8699
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : aux_sym_9762 F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with h_step_45010
    have h_step_6812 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h_step_18726 w hw
      simp only [h_step_45010, h1, h2, h3, h4]
      ring
    have h_step_5917 : ℓ.support.Finite := h_step_24276.subset fun w hw => by
      by_contra hn
      exact hw (h_step_6812 w hn)
    have hbound : ∀ w : aux_sym_9762 F, ∃ u, AuxNs564 s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, aux_sym_6184, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_step_45557 : log (w.bound (N * N)) = 2 * B w := by
        rw [aux_sym_6184, Real.log_mul (by linarith) (by linarith)]
        ring
      have h_step_7393 : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [h_step_45557]
      simp only [h_step_45010]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ h_step_5917 hbound
    rw [AuxNs4844.sum_eq_lem_693 h_step_24276 h_step_6812] at hl
    have hsplit : ∑ w ∈ h_step_24276.toFinset, ℓ w =
        (aux_sym_9083 - k * X - (∑ w ∈ h_step_24276.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * aux_sym_6077 := by
      rw [← e1, ← e2, ← aux_sym_755]
      simp only [h_step_45010, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have aux_sym_6804 : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul aux_sym_6804 aux_sym_6804]
      ring
    rw [hsplit, hNN] at hl
    have aux_sym_1323 : aux_sym_9083 - k * X - (∑ w ∈ h_step_24276.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * aux_sym_6077 + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_step_43326.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have h_step_46079 : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_step_16289 : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le h_step_27621
    have key : aux_sym_9083 ≤ m * aux_sym_6077 * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have h_step_24047 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc aux_sym_9083 ≤ m * aux_sym_6077 * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * aux_sym_6077 * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [h_step_37235, h_step_24047]
      _ = _ := by ring

end aux_sym_5167.AuxNs5494
