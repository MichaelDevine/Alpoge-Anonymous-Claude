module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly94
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe11
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_1085 derivation_ne_zero_lem_3 of_derivation_lem_147 aux_lem_7501 aux_sym_10705
  aux_sym_9639 aux_sym_6400 aux_lem_585 aeval_eq_lem_158 aux_le_lem_6255 log_le_lem_384)

private theorem of_derivation_lem_86 {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (h_step_4656 : ∀ u : Fin P.n → P.K, P.aux_sym_10671 u = (aux_sym_1085 P b).aux_sym_10671 u * δ)
    (h : aevalDef_11 P m k f) : aevalDef_11 (aux_sym_1085 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have aux_sym_5952 := h_step_4656 u
  refine ⟨u, fun h0 => hu (by rw [aux_sym_5952]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (aux_sym_1085 P b).aux_sym_10671 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (aux_sym_1085 P b).aux_sym_10671 u ^ m) = f / (P.x c ^ k * P.aux_sym_10671 u ^ m) := by
    rw [aux_sym_5952]
    ring
  rw [e]
  exact hmem

private theorem aux_sym_33 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_4500 : AuxNs32.AuxNs263 G) (h_step_32314 : numberFieldFinrankNormDef_3 G)
    (hGE : auxDef_3011 G) (hHG : numberFieldFinrankLogDef_51 G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (h_step_49295 : numberFieldFinrankNormDef_6 e err) (he : ∀ g d, G g ≤ e g d) (h_step_1806 : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : auxDef_12992 g P T m k f)
    (hF : ∀ i, aevalDef_11 P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : AuxNs3351 P.x y) :
    aux_sym_6190 (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ aux_sym_6190 (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have h_step_55255 := hB.1
  have hg : g ≤ G g := (hG.aux_sym_117 g).le
  by_cases hf : f = 0
  · right; right
    have aux_sym_6647 : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [aux_sym_6647, logHeight_zero, zero_div]
    have h1 := (AuxNs6103.aux_lem_6597 P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := h_step_1806 (G g) (finrank ℚ F) _ (log_le_lem_384 F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have aux_sym_10106 : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have h_step_21241 : (0 : ℝ) ≤ m * P.logSumDef_13 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h_step_256 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg aux_sym_10106 (div_nonneg h2 h4)
    have h_step_42554 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, h_step_4656⟩ := derivation_ne_zero_lem_3 P T h_step_55255
  have hB' : auxDef_12992 g (aux_sym_1085 P b) T m k fun i => f i / δ ^ m := of_derivation_lem_147 h_step_4656 hB
  have hF' : ∀ i, aevalDef_11 (aux_sym_1085 P b) m k (f i / δ ^ m) := fun i => of_derivation_lem_86 h_step_4656 (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (aux_sym_9639 (hg.trans hle) h_step_55255) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err h_step_49295 g (aux_sym_1085 P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.logSumDef_13 (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (h_step_32314 g (aux_sym_1085 P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (aux_sym_10705 hle (hA i))
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (aux_sym_10705 ((he (G g) d).trans (Nat.le_add_right _ _)) ((h_step_4500.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have h_step_32359 : z.val 1 = 1 := by rw [aux_sym_6400 z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := aux_lem_585 z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, h_step_32359] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (aux_sym_10705 (hg.trans hle) (h_step_55255.2.2.1 c))
  have aux_sym_1515 : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine aux_le_lem_6255 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := aeval_eq_lem_158 z P.x hxA (p i)
    have hj := aeval_eq_lem_158 z P.x hxA (p j)
    rw [aux_sym_1515] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← aux_lem_585 z hi.1 (hmem j), ← aux_lem_585 z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem aux_le_lem_5544 {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.aux_le_lem_6 h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.aux_sym_266 h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.aux_le_lem_6 h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.aux_sym_351 (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.aux_sym_266 h3 (hG.up h1 (by norm_num))
  have aux_sym_5270 : g ≤ G^[0] g := le_rfl
  have aux_sym_5336 : G g ≤ G^[0 + 1] g := hG.aux_le_lem_6 aux_sym_5270
  have aux_sym_5555 : G (G g) ≤ G^[0 + 1 + 1] g := hG.aux_le_lem_6 aux_sym_5336
  have aux_sym_3657 : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.aux_sym_266 aux_sym_5555 (hG.up aux_sym_5336 (by norm_num))
  exact ⟨hL.le (hG.aux_sym_266 h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.aux_le_lem_6 h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.aux_le_lem_6 aux_sym_3657) (by norm_num), hL.le aux_sym_5555 (by norm_num)⟩

theorem aux_lem_17032 : aux_sym_5167.aux_sym_6159.aux_sym_7242 := by
  intro G G' hL h_step_4500 h_step_32314 hGE hHG
  have hG := hL.1
  refine ⟨fun h_step_49295 => ?_, fun h_step_49295 => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have aux_sym_6613 : m ≤ g := by have := hB.2.1; omega
    have h_step_2030 := aux_le_lem_5544 hL g (finrank ℚ F)
    rcases aux_sym_33 hG h_step_4500 h_step_32314 hGE hHG _ _ h_step_49295 (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (aux_lem_7501 h_step_2030.2.2.2.1 hE)
    · exact Or.inl (aux_lem_7501 h_step_2030.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have h_step_14704 := log_le_lem_384 F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast aux_sym_6613
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_step_2030.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have aux_sym_7098 : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have aux_sym_9858 : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have aux_sym_6613 : m ≤ g := by have := hB.2.1; omega
    have h_step_2030 := aux_le_lem_5544 hL g (finrank ℚ F)
    rcases aux_sym_33 hG h_step_4500 h_step_32314 hGE hHG _ _ h_step_49295 (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (aux_lem_7501 h_step_2030.2.1 hE)
    · exact Or.inl (aux_lem_7501 h_step_2030.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast aux_sym_6613
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_step_2030.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end aux_sym_5167.aux_sym_6159
