module
public import Proofs.NumberField.NumberFieldMvpolyPoly76
public import Proofs.Polynomial.PolyPrimeLog
public import Proofs.Polynomial.PolyPrimeCoprime2
public import Proofs.NumberField.NumberFieldMvpolyPoly77

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField

theorem aux_lem_1548 (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768) (hE : polyDef_169)
    (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (n + 1) δ A) : polyLogCoeffDef n δ A := by
  intro g hg hsep B hB a b hab aux_sym_8036 h_step_7003
  have hb : b ≠ 0 := left_ne_zero_of_mul aux_sym_8036
  have key := hF ℚ (Module.finrank_self ℚ) (auxDef_618 g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ aux_sym_8036)
    (by rw [hQ.1, hR a b hab hb]; exact h_step_7003)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (auxDef_618 g) a b _ hab aux_sym_8036 (hE g a b)
  push_cast at key
  linarith

theorem poly_le_lem_96 (hS : AuxNs5345) (h3 : polyFinsetDef_7) (hW : AuxNs863) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : polyLogCoeffDef (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (auxDef_3628 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - auxDef_898 f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < auxDef_898 f.natDegree A := by unfold auxDef_898; positivity
  have h_step_29774 : auxDef_898 f.natDegree A ≤ 1 / 2 := (h_step_48707 hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (polyPrimeEvalDef_15 f) _ l₀ M hη h_step_29774 hM
  exact ⟨C, fun X => hC X⟩
where
  h_step_48707 {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : auxDef_898 r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h_step_21241 : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold auxDef_898
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem poly_le_lem_31 (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768) (hE : polyDef_169)
    (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (aux_sym_10652 : AuxNs5345) (h3 : polyFinsetDef_7) (hW : AuxNs863)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (auxDef_3628 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - auxDef_898 f.natDegree A) :=
  poly_le_lem_96 aux_sym_10652 h3 hW hsep hr (aux_lem_1548 hH hS hC hE hT hR hQ (by omega) hF)

theorem poly_le_lem_76 (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768) (hE : polyDef_169)
    (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (aux_sym_10652 : AuxNs5345) (h3 : polyFinsetDef_7) (hW : AuxNs863)
    (hM : polyDef_165) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(polyFinsetCardDef_6 f k X : ℝ) - polySumDef_29 f k * X| ≤ C * (X : ℝ) ^ (1 - auxDef_898 f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold auxDef_898; positivity) (poly_le_lem_96.h_step_48707 hr)
    (poly_le_lem_31 hH hS hC hE hT hR hQ aux_sym_10652 h3 hW hsep hr hF)

theorem prime_eval_of_poly_lem_3 (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768)
    (hE : polyDef_169) (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (aux_sym_10652 : AuxNs5345) (h3 : polyFinsetDef_7)
    (hW : AuxNs863) (hP : polyPrimeEvalDef_21) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : polyPrimeEvalDef_14 f) {A : ℝ}
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold auxDef_898; positivity) (poly_le_lem_96.h_step_48707 hr)
    (poly_le_lem_31 hH hS hC hE hT hR hQ aux_sym_10652 h3 hW hsep hr hF)

theorem aux_lem_12750 (hH : numberFieldPolyDef_10) (hS : AuxNs5890) (hC : AuxNs3739)
    (hE : numberFieldPolyAevalDef_3) (hT : AuxNs1444) (hB : AuxNs2570) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 d (n + 1) δ A) : numberFieldPolyFinrankDef_53 d n δ A := by
  intro F _ _ hd g hg hsep B h_step_14542 x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (h_step_14542 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases h_step_7003 : A * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b)
  · have aux_sym_1515 : aux_sym_5167.AuxNs477.auxDef_426 (mvpolyPolyFinsetDef_15 g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (mvpolyPolyFinsetDef_15 g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B h_step_14542) a b hb aux_sym_1515 h_step_7003
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * aux_sym_4157.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_step_7003)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem tendsto_nhds_lt_of_poly_lem (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768)
    (hE : polyDef_169) (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (aux_sym_10652 : AuxNs5345) (h3 : polyFinsetDef_7)
    (hW : AuxNs863) (hD : AuxNs1003) (hA : AuxNs6613) (h_step_46808 : primeCoprimeTendstoDef) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (polyPrimeEvalDef_14 f → 0 < c) ∧ Filter.Tendsto (polyCardDef f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (polyPrimeFinsetDef_14 f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD h_step_46808 f _ hsep hr (by unfold auxDef_898; positivity) (poly_le_lem_96.h_step_48707 hr)
    (poly_le_lem_31 hH hS hC hE hT hR hQ aux_sym_10652 h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((auxDef_13184 z).totient : ℝ) := fun z => by
    have : 0 < auxDef_13184 z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have aux_sym_1561 : ∀ z, c₀ ≤ polyCardDef f z := fun z => by
    unfold polyCardDef
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 aux_sym_1561)

end aux_sym_5167.AuxNs6011
