import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

namespace AuxNs336

theorem aux_lem_358 (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (h_step_21851 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (h_step_21050 : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have h_step_20214 : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 h_step_21050)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have aux_sym_7858 : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 aux_sym_7858 hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have h_step_20214 : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR h_step_20214]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right h_step_21050 hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have h_step_12408 : 0 ≤ R := by linarith
  have aux_sym_10106 : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right h_step_21851 h_step_12408]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h_step_12408 hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem aux_lem_14571 (Z : AuxNs4519 K W N) (A A₁ : Submodule K W) :
    aux_sym_92 Z 0 A ⊤ = aux_sym_92 Z 0 A A₁ + aux_sym_92 Z 0 A₁ ⊤ := by
  simp only [aux_sym_92, map_sub, zero_mul, add_zero]
  ring

theorem le_of_submodule_lem_71 (Z : AuxNs4519 K W N) (aux_sym_5944 : Z.AuxNs263) (A : Submodule K W) :
    0 ≤ aux_sym_92 Z 0 A ⊤ := by
  have := aux_sym_5944.pos A
  simp only [aux_sym_92, map_sub, zero_mul, add_zero]
  linarith

theorem aux_decl_21 (hI : AuxNs73) (hF : AuxNs5869) (Z : AuxNs4519 K W N) (aux_sym_5944 : Z.AuxNs263) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → aux_sym_92 Z 0 A A'' ≤ a * aux_sym_332 A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * aux_sym_92 Z 0 A ⊤ := by
  have := aux_sym_5944.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [aux_sym_92]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z aux_sym_5944
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have h_step_2914 : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ aux_sym_332 A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt h_step_2914
    simp only [aux_sym_332]
    linarith
  have h_step_41509 := le_of_submodule_lem_71 Z aux_sym_5944 A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < aux_sym_332 A ⊤)
    linarith
  set R := aux_sym_332 A (⊤ : Submodule K W) with h_step_40938
  set G := aux_sym_92 Z 0 A ⊤ with h_step_15761
  set aux_sym_2312 : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < aux_sym_2312 := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / aux_sym_2312) with h_step_55017
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have h_step_21851 : η ≤ 1 := min_le_left _ _
  have h_step_39752 : η * aux_sym_2312 ≤ ε := by
    have : η ≤ ε / aux_sym_2312 := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, aux_sym_4448, hμ, -, aux_sym_10764, hdisc⟩ := hF K W N Z aux_sym_5944 A htop η hη
  have h_step_10082 : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have h_step_37835 : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ aux_sym_332 A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt h_step_10082
    simp only [aux_sym_332]
    linarith
  have hrR : aux_sym_332 A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [h_step_40938, aux_sym_332]
    linarith
  have h_step_38333 := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) aux_sym_10764
  have h_step_21050 : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [aux_sym_4448] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have h_step_21151 : Z.B Z.H (Z.c A₁ - Z.c A) = μ * aux_sym_332 A A₁ := by
    rw [← aux_sym_4448]
    simp only [aux_sym_92, zero_mul, add_zero]
  rw [h_step_21151] at hidx
  have hx : Z.B Z.H Z.H * aux_sym_332 A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * aux_sym_332 A A₁) ^ 2 := by
    simp only [aux_sym_8326] at hdisc
    nlinarith
  have hg0 := le_of_submodule_lem_71 Z aux_sym_5944 A₁
  have h_step_26399 : G = μ * aux_sym_332 A A₁ + aux_sym_92 Z 0 A₁ ⊤ := by
    rw [h_step_15761, aux_lem_14571 Z A A₁, aux_sym_4448]
  have key := aux_lem_358 (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (aux_sym_332 A A₁) R G
    (aux_sym_92 Z 0 A₁ ⊤) hη h_step_21851 ha hr1 hrR h_step_26399 hg0 h_step_21050 hμ hx h_step_38333
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end AuxNs336

theorem AuxNs336 : AuxNs4973 := by
  intro hI hF K W N _ _ _ _ _ Z aux_sym_5944 A a hA
  exact AuxNs336.aux_decl_21 hI hF Z aux_sym_5944 _ A rfl a hA

end aux_sym_5167.AuxNs6225.aux_sym_25
