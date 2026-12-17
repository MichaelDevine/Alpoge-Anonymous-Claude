import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs5254

theorem aux_sym_10705 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (aux_lem_31905 _ Empty g g' P P).1 h hb, h0⟩

theorem aeval_le_lem_5 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end AuxNs5254

theorem AuxNs5254 : auxDef_7576 := by
  intro hPL G G' h_step_51950 h_step_4500 h_step_6393 h_step_54536 g d m X hy hm
  obtain ⟨H, h_step_8519, h_step_53716, h_step_18469⟩ := h_step_6393 g d X hy
  have hG : aux_sym_8606 G := h_step_51950.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.aux_sym_117 g; omega)
  have hy₁ : X.AuxStruct302 (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => AuxNs5254.aux_sym_10705 hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, h_step_26873⟩ := h_step_54536 (g * G g) d X hy₁
  have h_step_31128 : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply h_step_8519
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.AuxNs2025 m f → ∀ l O, auxDef_12910 X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨aux_sym_2075, aux_sym_5417⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O aux_sym_2075
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (aux_sym_5417 u)) m)
    obtain ⟨⟨-, hz⟩, h_step_8231, -⟩ := hO 0
    have h_step_26672 : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have h_step_6087 : O.valuation (X.τ l)⁻¹ < 1 := by simpa using h_step_8231
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (h_step_31128 l)).2 h_step_6087)
    have hH := AuxNs5254.aeval_le_lem_5 O X.τ l h_step_26672 hl H
    have aux_sym_8921 : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul h_step_53716.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl aux_sym_8921
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with h_step_47321
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : AuxNs1828 := AuxNs1828.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have h_step_32240 : AuxNs32.AuxNs2804 G := h_step_4500.1
  have h_step_50180 : AuxNs32.aux_sym_309 G := h_step_4500.2.1
  have h_step_52148 : ∀ k, aux_sym_9536 (G (g * G g)) X.τ (X.τ k) := fun k =>
    (h_step_32240 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have aux_sym_8407 : G g ≤ G^[1] g := le_rfl
  have aux_sym_3389 : g ≤ G^[1] g := hG.aux_sym_582 1 g
  have aux_sym_6691 : g * G g ≤ G^[2] g := hG.aux_sym_351 aux_sym_3389 aux_sym_8407
  have aux_sym_5404 : G (g * G g) ≤ G^[3] g := hG.aux_le_lem_6 aux_sym_6691
  have aux_sym_9087 : G (G (g * G g)) ≤ G^[4] g := hG.aux_le_lem_6 aux_sym_5404
  have aux_sym_6184 : aux_sym_388 (G (g * G g)) (H ^ m) := by
    have := (aux_lem_31905 _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 h_step_53716 m
    refine (aux_lem_31905 _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.aux_sym_117 _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.aux_sym_582 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact h_step_51950.le (i := 3) aux_sym_5404 (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, aux_sym_9536 (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_step_52148 k
    have hq : AuxNs6360 (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_, 
        (aux_lem_31905 (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          aux_sym_6184 some,
        ?_, ?_⟩
      · have h1 := (aux_lem_31905 (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (aux_lem_31905 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.aux_sym_117 (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_step_47321] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, h_step_47321]
        rw [this]; simp [w]; field_simp
    have := (h_step_50180 E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact AuxNs5254.aux_sym_10705 (h_step_51950.le (i := 4) aux_sym_9087 (by norm_num)) this
  · intro f hf
    have hx := h_step_26873 (c * f) (h_step_18469 m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end aux_sym_5167.aux_sym_7962.AuxNs2938
