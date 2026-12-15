import Proofs.PolynomialRings.WittSubspaceNs1034PolynomialRingsMvpolyPart2
import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94Part2

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm.WittSubspaceNs612 WittSubspaceNs1034
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1166 (DegStruct8 card_le_lem_500)
open Fintype (card)

def WittSubspaceNs1034.CoreArithmeticModelNs2 (Q z i x : ℕ) : Prop := x ≤ (Q + 2) ^ (z + 2) ^ i

namespace WittSubspaceNs1034.CoreArithmeticModelNs2
variable {Q z i j x x' : ℕ}

theorem mono (h : CoreArithmeticModelNs2 Q z i x) (hij : i ≤ j) : CoreArithmeticModelNs2 Q z j x :=
  le_trans h (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij))

theorem core_arithmetic_le_lem_78 (h : x ≤ z + 2) : CoreArithmeticModelNs2 Q z 1 x :=
  (Nat.lt_pow_self (by omega : 1 < Q + 2)).le.trans
      (Nat.pow_le_pow_right (by omega) (by rwa [pow_one]))

theorem pow (h : CoreArithmeticModelNs2 Q z i x) {e : ℕ} (he : e ≤ z + 2) : CoreArithmeticModelNs2 Q z (i + 1) (x ^ e) :=
  (Nat.pow_le_pow_left h e).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)))

theorem mul (h : CoreArithmeticModelNs2 Q z i x) (h' : CoreArithmeticModelNs2 Q z j x') : CoreArithmeticModelNs2 Q z (max i j + 1) (x * x') :=
  (Nat.mul_le_mul (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
    ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))

theorem add (h : CoreArithmeticModelNs2 Q z i x) (h' : CoreArithmeticModelNs2 Q z j x') : CoreArithmeticModelNs2 Q z (max i j + 1) (x + x') :=
  (Nat.add_le_add (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
      ((two_mul _).ge.trans
    ((Nat.mul_le_mul_right _ ((Nat.le_add_left 2 Q).trans
        (Nat.le_self_pow (by positivity) _))).trans
      ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))))

theorem constants_2 {G : ℕ → ℕ} {g₀ g n k b a' κ E m c₀ W Γ h k' y : ℕ}
    (submodule_mem_lem_284 : ∀ x, G x ≤ (x + 2) ^ G 0) (h₀ : G 0 ≤ z)
    (h₁ : 2 ≤ z) (h₂ : g₀ ≤ z) (h₃ : n + k + b + a' + κ + E ≤ g₀) (h₄ : m ≤ z) (h₅ : y ≤ z)
    (hg : g = g₀ + (Q + 1))
    (hc : c₀ ≤ G (g + n + k + b + a' + κ + E)) (hW : W = κ * k + G m + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hh : h = g * g + g + 4) (hk : k' = G (g + n + k + b + a' + κ + E + Γ) +
        (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G m + k + G g * (k + 1) + m * (W + G m) + m.factorial + h)) :
    CoreArithmeticModelNs2 Q z 100 (2 * g * (G m + 1)) ∧ CoreArithmeticModelNs2 Q z 100 (G h * (k' + 2) ^ y) := by
  have o : ∀ x, (h : x ≤ z + 2 := by omega) → CoreArithmeticModelNs2 Q z 1 x := fun _ => core_arithmetic_le_lem_78
  have app : ∀ {i x}, CoreArithmeticModelNs2 Q z i x → CoreArithmeticModelNs2 Q z (max i 1 + 1 + 1) (G x) := fun h =>
    le_trans (submodule_mem_lem_284 _) ((h.add (o 2)).pow (by omega))
  have matrixLinearDef_900 : CoreArithmeticModelNs2 Q z 2 g := hg ▸ ((o g₀).add (j := 0) ((Nat.le_succ _).trans (pow_one _).ge)).mono
      (by decide)
  have lm := (app (o m)).mono (j := 3) (by decide)
  have inj_eq_lem_382 := ((((((matrixLinearDef_900.add (o n)).add (o k)).add (o b)).add (o a')).add (o κ)).add (o E)).mono
      (j := 8) (by decide)
  have lc := (mul (le_trans hc (app inj_eq_lem_382)) (o k)).mono (j := 11) (by decide)
  have ideal_mem_lem_64 : CoreArithmeticModelNs2 Q z 5 W := hW ▸ ((((o κ).mul (o k)).add lm).add (o 2)).mono (by decide)
  have h_step_hyp_38224 : CoreArithmeticModelNs2 Q z 14 Γ := hΓ ▸ (((o 2).mul matrixLinearDef_900).mul
      ((lc.add ((o a').mul (ideal_mem_lem_64.add (o 1)))).add (o 1))).mono (by decide)
  have abs_exists_lem_148 := ((app matrixLinearDef_900).mul (o (k + 1))).mono (j := 5) (by decide)
  have logHeightFinrankDef_2 : CoreArithmeticModelNs2 Q z 5 h := hh ▸ (((matrixLinearDef_900.mul matrixLinearDef_900).add matrixLinearDef_900).add (o 4)).mono (by decide)
  have mvpoly_poly_le_of_submodule_lem : CoreArithmeticModelNs2 Q z 2 m.factorial := (Nat.factorial_le_pow m).trans ((o m).pow (by omega))
  have l₁ := ((((lc.add (o 4)).add ((o E).mul abs_exists_lem_148)).add ((o 2).mul ideal_mem_lem_64)).add lm).mono (j := 15)
      (by decide)
  have l₂ := (((((l₁.add (o k)).add abs_exists_lem_148).add ((o m).mul (ideal_mem_lem_64.add lm))).add mvpoly_poly_le_of_submodule_lem).add logHeightFinrankDef_2).mono (j := 20)
      (by decide)
  have h_step_hyp_27198 : CoreArithmeticModelNs2 Q z 21 k' := hk ▸ ((app (inj_eq_lem_382.add h_step_hyp_38224)).add l₂).mono (by decide)
  exact ⟨(((o 2).mul matrixLinearDef_900).mul (lm.add (o 1))).mono (by decide),
    ((app logHeightFinrankDef_2).mul ((h_step_hyp_27198.add (o 2)).pow (by omega))).mono (by decide)⟩

end WittSubspaceNs1034.CoreArithmeticModelNs2

set_option maxHeartbeats 800000 in
theorem polynomial_rings_le_lem_304 : IsWittSubspaceLePred122 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 cancel a G G' step submodule_mem_lem_284 wide algebra short bound γ α β σ _ _ _ _ den num e u n k b a' κ
      E g₀ Q r hσ hn hsize
    hden hnum h_eq_hyp_6570
  classical
  have poly : ∀ x c, c ≤ (a + 10) ^ 2 → (x + 2) ^ c ≤ G x := fun x c hc => le_trans
    ((Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) hc)) (step.1.2 x)
  have hundred : 100 ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
  have up : ∀ x, x ≤ G x := fun x => le_trans (by omega)
      ((pow_one _).ge.trans (poly x 1 (by omega)))
  obtain ⟨g, h_step_hyp_50890⟩ : ∃ g, g = g₀ + (Q + 1) := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : 1 ≤ g * r := h_eq_hyp_6570.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Q + 1 ≤ g))
    (pos_of_mul_pos_right (one_pos.trans_le h_eq_hyp_6570) (by positivity)).le)
  have IsMvpolyPolyCardExistsPred10 : ∀ {P : MvPolynomial (γ ⊕ α) ℤ}, Bounded2 g₀ P → Bounded2 g P := fun h =>
    ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  set μ := DegStruct8 σ κ with hμ
  obtain ⟨c₀, h_le_hyp_8882, hc₀⟩ := algebra g n k b a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + b + a' + κ + E + Γ) +
      (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  obtain ⟨ρ', h_step_hyp_42170, h_le_hyp_10960⟩ := wide (MvpolyPolyAbsStruct α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn (by omega)
  set N := card (MvpolyPolyAbsStruct α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 with hN
  have lm : m ≤ G g₀ := (card_le_lem_500 σ κ).trans
      (((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hσ)).trans
    (poly g₀ a ((Nat.le_add_right a 10).trans (Nat.le_self_pow two_ne_zero _))))
  have idealNormIdealDiscrDef_2 : N ≤ G (G g₀) := by
    refine le_trans ?_ (poly _ 3 (by omega))
    have := up g₀
    have := Nat.mul_le_mul lm lm
    simp only [hN, MvpolyPolyAbsStruct, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_unit,
      ← hm]
    rw [show (G g₀ + 2) ^ 3 = G g₀ ^ 3 + 6 * (G g₀ * G g₀) + 12 * G g₀ + 8 by ring, ← mul_assoc]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = G (G (G g₀)) := ⟨_, rfl⟩
  have h_le_hyp_6238 : G N ≤ z := hz ▸ step.1.1 idealNormIdealDiscrDef_2
  have z₁ : G g₀ ≤ z := hz ▸ (up _).trans (up _)
  have z₀ := up g₀
  have z₂ : 2 ≤ G g₀ := le_trans (by omega) ((pow_one _).ge.trans (poly g₀ 1 (by omega)))
  have top : G z ≤ G' g₀ := hz ▸ (Function.id_le_iterate_of_id_le up 5 _).trans (step.2 g₀)
  have val_fld_6034 : G N ≤ G' g₀ := h_le_hyp_6238.trans ((up z).trans top)
  have fin : ∀ {x}, CoreArithmeticModelNs2 Q z 100 x → x ≤ (Q + 2) ^ G' g₀ := fun h =>
    le_trans h (Nat.pow_le_pow_right (Nat.succ_pos _) ((poly z 100 hundred).trans top))
  obtain ⟨val_fld_5668, hL2⟩ := (CoreArithmeticModelNs2.constants_2 (fun x => by simpa using submodule_mem_lem_284 0 x)
      ((step.1.1 (Nat.zero_le g₀)).trans z₁) (z₂.trans z₁)
    (z₀.trans z₁) (show n + k + b + a' + κ + E ≤ g₀ by omega)
        (lm.trans z₁) h_le_hyp_6238 h_step_hyp_50890 h_le_hyp_8882 hW hΓ hh hk').imp fin fin
  clear hW hΓ hh hk' hN hcs
  have one : 1 ≤ G' g₀ := by
    have := up z
    omega
  have h_le_hyp_3652 : 1 ≤ G h := (up h).trans' (Nat.succ_pos _)
  have h_le_hyp_12620 : (0 : ℝ) ≤ ((k' : ℝ) + 2) ^ G N := by positivity
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_12620 (not_lt.1 hle)
    linarith
  have h_le_hyp_5210 : (1 : ℝ) ≤ G h := by exact_mod_cast h_le_hyp_3652
  have h_lt_hyp_1482 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_lt_hyp_894 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_lt_hyp_2194 (by linarith))
  have h_le_hyp_10326 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_step_hyp_20148 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤
        1 / (2 * g * (cs + 1)))
      h_lt_hyp_1482.le
    rwa [one_div_mul_cancel h_lt_hyp_1482.ne'] at this
  have h_step_hyp_11380 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h)
        (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have h_le_hyp_794 : ρ ≤ ρ' := by nlinarith
  have h_le_hyp_11490 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := one_le_pow₀ (by linarith [Q.cast_nonneg (α := ℝ)])
  refine ⟨ρ, ?_, ?_⟩
  · have h_ne_zero_hyp_712 : (0 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_ne_zero_hyp_712, mul_min_of_nonneg _ _ h_ne_zero_hyp_712]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_lt_hyp_1482, one_mul]
      exact_mod_cast val_fld_5668
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * (k' + 2) ^ G N : ℕ) : ℝ) ≤ ((Q    + 2) ^ G' g₀ : ℕ) := Nat.cast_le.2 hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_step_hyp_42170 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_eq_hyp_6070 h_step_hyp_14332
  have h_lt_hyp_1466 : 0 ≤ J := by
    have h1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (G' g₀)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.IsLogPrimeEqPred)) h_lt_hyp_894.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, matrix_linear_eq_lem_10524, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_986 witt_subspace_eq_of_mvpoly_poly_lem_350 cancel up bound short den num e u n k
      b a' κ E g c₀ W Γ
    k' (G' g₀) (1 / g) ρ ρ' hn hg (IsMvpolyPolyCardExistsPred10 hden) (fun l => IsMvpolyPolyCardExistsPred10 (hnum l)) (by omega)
        (by omega) hc₀ rfl rfl le_rfl h_le_hyp_10960
    (by omega) val_fld_6034 h_lt_hyp_894 h_le_hyp_10326 h_step_hyp_20148 h_step_hyp_11380 h_le_hyp_794 hr₀ F J γ' c z τ M hP hγ' h_eq_hyp_6070 h_step_hyp_14332
  exact ⟨H, hH, hhom, fun i => (matrix_linear_eq_lem_10524 i).trans (mul_le_mul_of_nonneg_right hr₀r h_lt_hyp_1466), matrix_linear_eq_of_mvpoly_poly_lem_12⟩

end Arithmetic2.RelativeForm
