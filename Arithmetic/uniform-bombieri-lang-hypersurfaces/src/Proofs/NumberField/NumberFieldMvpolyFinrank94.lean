import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly112
import Proofs.NumberField.NumberFieldMvpolyPolyEq32
import Proofs.NumberField.NumberFieldMvpolyFinrank108

namespace aux_sym_5167.AuxNs3700

open MvPolynomial NumberField Height Module V.aux_sym_7037 AuxNs228

def aux_sym_6058 (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → AuxNs2966 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M), g ≤ s → AuxStruct29 s B e ![] →
    X.AuxNs32 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.AuxNs2938 B a 0 X.x

theorem aux_lem_5631 {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → AuxNs2966 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (aux_sym_10126 : auxDef_27) (aux_sym_3750 : mvpolyAevalDef_43 G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M), g ≤ s →
      AuxStruct29 s B e ![] → X.AuxNs32 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, auxDef_4963 X B v) :
    aux_sym_6058 G' Q := by
  intro g s M r B e X aux_sym_7356 hd hX ne pos hQ
  obtain ⟨v, aux_sym_6589, hm⟩ := many g s M r B e X aux_sym_7356 hd hX ne pos hQ
  refine ⟨_, ?_, aux_sym_10126 M r _ v B X hm (aux_sym_3750 s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.aux_le_lem_110
  have two : s + 2 ≤ G^[1] s := hG.aux_le_lem_2123 s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.aux_sym_266 two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.aux_sym_351 (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.aux_sym_32 (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.aux_sym_351 (hG.aux_sym_351 (hG.up a (by norm_num)) aux_sym_6589) (hG.up b (by norm_num))
  have d := hG.aux_sym_266 c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.aux_sym_351 (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.aux_sym_32 (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem of_mvpoly_lem_46 {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → AuxNs2966 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : aux_sym_8606 G) (hL : Lift G₁ G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_7831 : AuxNs228.AuxNs279 G G₁) (aux_sym_4057 : numberFieldMvpolyFinrankDef_10 G)
    (aux_sym_7269 : aux_sym_6058 G Q) : numberFieldMvpolyFinrankDef_53 G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := aux_sym_7831 (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.aux_le_lem_2123 _
    exact b.trans (hL.le (h₁.aux_le_lem_6 (le_trans (by omega) (h₁.aux_sym_266 two two))) (by norm_num))
  have hc := aux_le_lem_3612 (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have aux_sym_7356 : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.aux_le_lem_2123 s
  obtain ⟨m, hm, aux_sym_2994⟩ : ∃ m ≤ G s, X.AuxNs2938 B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.aux_eq_lem_163 n₀ O hO.1) hO.2.1⟩
    refine aux_sym_7269 g s M r B e X aux_sym_7356 ⟨by omega, fun j => ⟨(hd.2.1 j).1, aux_sym_6714 aux_sym_7356 (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 X.auxDef_4941 s _ X.x X.T ρ rfl hX (aux_sym_6714 aux_sym_7356 hρ) h
    exact free ⟨H, H₀, aux_sym_6714 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.aux_le_lem_6 (hG.aux_sym_266 (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (aux_sym_4057 (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, aux_sym_6714 (by omega) (hd.2.1 j).2⟩, fun i => aux_sym_6714 (by omega) (mvpoly_lem_226 i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using aux_sym_2994.aux_sym_2188) F y sp).resolve_left
    fun h => free (aux_lem_7501 (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.aux_sym_266 hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.aux_le_lem_2123 _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have aux_sym_8482 : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right aux_sym_8482 hc, mul_le_mul_of_nonneg_right aux_sym_8482 hh]

end aux_sym_5167.AuxNs3700
