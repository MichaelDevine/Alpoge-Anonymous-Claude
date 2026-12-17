import Proofs.NumberField.NumberFieldPlaceMvpoly13
import Proofs.NumberField.NumberFieldMvpolyFinrank10

noncomputable section
namespace aux_sym_5167.AuxNs395.AuxNs1571
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.AuxNs6103 (AuxNs5265 numberFieldFinrankAevalDef_3 aux_sym_280)

private theorem aux_le_lem_8524 {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_step_49295 : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have aux_sym_6653 : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have aux_sym_5417 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT aux_sym_6653.le
  rw [div_le_iff₀ aux_sym_6653]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem finrank_aeval_le_of_number_field_lem_3 (hsum : AuxNs5265) (h_step_40890 : numberFieldFinrankAevalDef_3) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (h_step_40482 : auxDef_11679 a G) (hBC : numberFieldPlaceAevalDef G) (h_step_36822 : AuxNs1112 E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : aux_sym_280 P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (h_step_35907 : auxDef_5423 P T) (h_step_55255 : auxDef_4018 g P T)
    (h𝒞 : auxDef_12278 g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : AuxNs3351 P.x y) (ha : P.M + 1 ≤ a) (h_step_47354 : g ≤ G g) (h_step_35702 : G (G g) ≤ C)
    (h_step_20001 : E g ≤ C) (aux_sym_9176 : 0 ≤ auxDef_26 C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * auxDef_26 (E g) F + (m + 2) * R ≤ auxDef_26 C F) :
    aux_sym_6190 C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + auxDef_26 C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have h_step_13241 := h_step_40890 P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have aux_sym_6647 : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [aux_sym_6647, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_step_13241.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases h_step_40482 (G g) P T ha (aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aux_sym_9639 h_step_47354 h_step_55255) F y hy with hex | ⟨z, h_step_28206, hzx⟩
  · exact .inl (aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aux_lem_7501 h_step_35702 hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, h_step_2433, h_step_34161, hR, hu, aux_sym_5952, hb⟩ := hBC g P T m k N f 𝒞 hf h_step_55255 h_step_35907 h𝒞
  rcases h_step_36822 g P T (Fin n) u h_step_55255 h_step_35907 (by simpa using hn) hu aux_sym_5952 F z h_step_28206 with hex | hfr
  · refine .inl (aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aux_lem_7501 h_step_20001 ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, h_step_15536, h_step_43379, hg, aux_sym_7233, h_step_19602, hloc⟩ := hb F z h_step_28206
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => h_step_28206 _ (h_step_34161 i)
  have h_step_47421 : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aeval_eq_lem_158 z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have h_step_9400 : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aux_lem_585 z (h_step_47421 i).1 (hfA j),
      aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aux_lem_585 z (h_step_47421 j).1 (hfA i), (h_step_47421 i).2, (h_step_47421 j).2] at this
  have hpf := aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409.aux_le_lem_6255 hy0 h_step_9400
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have h_step_5812 := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.aux_sym_10671 (u a))) (fun a i => z.val (u a i)) (AuxNs6103.numberFieldPlaceAevalDef_2 P y) aux_sym_7233 h_step_19602
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) h_step_15536 h_step_43379 (h_step_13241.2.2 hg) hloc
  have aux_sym_6822 : ∑ l : Fin m, aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β)))
      (fun β i => z.val (u β i)) (aux_sym_7233 l) (h_step_19602 l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * auxDef_26 (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * auxDef_26 (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (aux_sym_7233 l) (h_step_19602 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_step_13241.1]
  exact aux_le_lem_8524 hd hh hR hm (hpf.trans h_step_5812) aux_sym_6822 (hC R h_step_2433)

end aux_sym_5167.AuxNs395.AuxNs1571
