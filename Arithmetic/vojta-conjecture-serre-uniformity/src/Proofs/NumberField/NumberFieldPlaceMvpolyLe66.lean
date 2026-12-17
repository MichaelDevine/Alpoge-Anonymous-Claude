import Proofs.NumberField.NumberFieldPlaceFinrankNeZero4
import Proofs.NumberField.NumberFieldMvpolyPoly45

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D aux_sym_349 aux_sym_5167.D.AuxNs6790

variable {F : Type} [Field F] [NumberField F]

theorem exp_le_lem_191 {μ h X Z M U₂ U₁ : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h) (h_step_9377 : μ * Real.exp h ≤ 2 * X)
    (h_step_45997 : X ≤ 3 * μ * Real.exp h) (aux_sym_5944 : Z ≤ 2 * X) (hM : M ≤ 9 * μ ^ 2) (hU₂ : U₂ ≤ μ * X) (h_step_1054 : 0 ≤ Z)
    (hU₁ : U₁ * X ≤ M + U₂ * Z) : U₁ ≤ (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h := by
  have h_step_47748 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hX : 0 < X := by nlinarith [Real.exp_pos h]
  have a1 : 9 * μ ^ 2 ≤ 18 * μ * X := by nlinarith
  have a2 : U₂ * Z ≤ μ * X * (2 * X) := mul_le_mul hU₂ aux_sym_5944 h_step_1054 (by nlinarith)
  have h2 : U₁ * X ≤ (18 * μ + 2 * μ * X) * X := by nlinarith
  have h3 := le_of_mul_le_mul_right h2 hX
  have aux_sym_8407 : 2 * μ * X ≤ 2 * μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h_step_45997 (by linarith)
  have aux_sym_6691 : 18 * μ ≤ 18 * μ ^ 2 * Real.exp h := by nlinarith
  nlinarith

theorem le_of_place_exp_lem_4 (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) {μ h E : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h)
    (hE : 1 ≤ E) (h3μ : 3 * μ ≤ Real.exp (2 * E)) (x z m₀ u₁ aux_sym_2424 : 𝓞 F) (hz : (z : F) = t * x)
    (hxw : ∀ w : InfinitePlace F, μ * Real.exp h ≤ 2 * w (x : F) ∧ w (x : F) ≤ 3 * μ * Real.exp h)
    (h_step_53620 : ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * μ ^ 2 ∧ w (aux_sym_2424 : F) ≤ μ * w (x : F))
    (hrel : m₀ = u₁ * x + aux_sym_2424 * z) :
    aux_sym_2211 x ≤ h + 2 * E ∧ aux_sym_2211 z ≤ h + 2 * E + 1 ∧ aux_sym_2211 m₀ ≤ 4 * E ∧ aux_sym_2211 u₁ ≤ h + 4 * E + 2 ∧ aux_sym_2211 aux_sym_2424 ≤ h + 4 * E := by
  have h_step_48009 := Real.exp_pos h
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_step_24773 := exp_le_lem_13
  have aux_sym_4384 : (3 * μ) * (3 * μ) ≤ Real.exp (4 * E) := by
    have := mul_le_mul h3μ h3μ (by positivity) (Real.exp_pos _).le
    rwa [← Real.exp_add, show 2 * E + 2 * E = 4 * E by ring] at this
  have hzt : ∀ w : InfinitePlace F, w (z : F) ≤ 2 * w (x : F) := by
    intro w
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right (ht w) (apply_nonneg w _)
  have hxW : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * E) := by
    intro w
    rw [Real.exp_add]
    have h1 := (hxw w).2
    have h2 := mul_le_mul_of_nonneg_right h3μ h_step_48009.le
    linarith
  refine ⟨aux_sym_5167.F.le_of_place_exp_lem_2 x _ (by linarith) hxW, aux_sym_5167.F.le_of_place_exp_lem_2 z _ (by linarith) fun w => ?_,
    aux_sym_5167.F.le_of_place_exp_lem_2 m₀ _ (by linarith) fun w => ?_, aux_sym_5167.F.le_of_place_exp_lem_2 u₁ _ (by linarith) fun w => ?_,
    aux_sym_5167.F.le_of_place_exp_lem_2 aux_sym_2424 _ (by linarith) fun w => ?_⟩
  · rw [Real.exp_add (h + 2 * E)]
    have h1 := hzt w
    have h2 := hxW w
    have h3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos (h + 2 * E)).le
    linarith
  · have := (h_step_53620 w).1
    nlinarith
  · have e : (u₁ : F) * x = m₀ - aux_sym_2424 * z := by rw [hrel]; push_cast; ring
    have h1 : w (u₁ : F) * w (x : F) ≤ w (m₀ :      F) + w (aux_sym_2424 : F) * w (z : F) := by
      rw [← map_mul, e]
      refine (AbsoluteValue.sub_le_add _ _ _).trans ?_
      rw [map_mul]
      exact le_rfl
    have h4 := exp_le_lem_191 hμ hh (hxw                   w).1 (hxw w).2 (hzt w) (h_step_53620 w).1 (h_step_53620 w).2 (apply_nonneg w _) h1
    have h5 : (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h ≤ Real.exp 2 * Real.exp (4 * E) * Real.exp h := by
      have := mul_le_mul (by linarith : (8 / 3      : ℝ) ≤ Real.exp 2) aux_sym_4384 (by positivity) (Real.exp_pos 2).le
      exact mul_le_mul_of_nonneg_right this h_step_48009.le
    have e2 : Real.exp (h + 4 * E + 2) = Real.exp   2 * Real.exp (4 * E) * Real.exp h := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e2]
    linarith
  · rw [Real.exp_add]
    have h1 := (h_step_53620 w).2
    have h2 := (hxw w).2
    have h3 : μ * w (x : F) ≤ μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right aux_sym_4384 h_step_48009.le
    nlinarith

theorem mvpoly_coeff_le_lem_4 (m₀ : 𝓞 F) (m : Fin 5 →₀ ℕ) :
    aux_sym_2211 ((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) (𝓞 F)).coeff m) ≤ aux_sym_2211 m₀ + 2 := by
  have h_step_40395 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h_step_26865 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
      𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · rw [MvPolynomial.coeff_X]
      split_ifs
      · simpa using h_step_40395.le
      · simp [NumberField.house]
    · simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
      house ((m₀ : 𝓞 F) : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · simp [NumberField.house]
  have h_step_20972 := exp_le_lem_274 m₀
  have h_step_17229 : 0 ≤ aux_sym_2211 m₀ := Real.log_nonneg (le_max_left _ _)
  have h_step_24773 := exp_le_lem_13
  have e0 : 1 ≤ Real.exp (aux_sym_2211 m₀) := Real.one_le_exp h_step_17229
  have aux_sym_755 : 6 * Real.exp (aux_sym_2211 m₀) ≤ Real.exp 2 * Real.exp (aux_sym_2211 m₀) :=
    mul_le_mul_of_nonneg_right h_step_24773 (Real.exp_pos _).le
  have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
      MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤ Real.exp (aux_sym_2211 m₀ + 2) := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
    push_cast
    calc _ ≤ house _ + house _ + house _ := by
          refine (aux_le_lem_9123 _ _).trans ?_
          gcongr
          exact aux_le_lem_9123 _ _
      _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_step_26865 3 0, h_step_26865 4 2]
      _ ≤ Real.exp 2 * Real.exp (aux_sym_2211 m₀) := by linarith
      _ = Real.exp (aux_sym_2211 m₀ + 2) := by rw [← Real.exp_add, add_comm]
  exact aux_le_lem_2355 _ (by linarith) hb

theorem coeff_le_of_mvpoly_lem_6 {a N : ℕ} {Λ : ℝ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : AuxNs6769 a N G) (hΛ : 0 ≤ Λ)
    (hs : ∀ i m, aux_sym_2211 ((G.coeff i).coeff m) ≤ Λ) (m : Fin 5 →₀ ℕ) : aux_sym_2211 ((auxDef_1973 G).coeff m) ≤ N + Λ := by
  have hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (exp_le_lem_274 _).trans (Real.exp_le_exp.2 (hs i m))
  have hb := coeff_le_of_number_field_mvpoly_lem hG (Real.exp_pos Λ).le hc m
  have hb' : house (((auxDef_1973 G).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
    refine hb.trans ?_
    rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (N : ℝ)]
  exact aux_le_lem_2355 _ (by positivity) hb'

theorem le_of_exp_lem_35 {a N : ℕ} {Λ B : ℝ} (y : 𝓞 F) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hy : house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * Real.exp B ^ a)) :
    aux_sym_2211 y ≤ N + a * N + Λ + a * B := by
  have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * B) := by
    refine hy.trans ?_
    have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
    have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
    have aux_sym_7858 : Real.exp B ^ a = Real.exp (a * B) := (Real.exp_nat_mul _ _).symm
    rw [aux_sym_7858]
    calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * B))
        ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * B)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  exact aux_le_lem_2355 _ (by positivity) hb

end aux_sym_5167.aux_sym_10058
