import Proofs.NumberField.NumberFieldMvpolyFinrank93
import Proofs.NumberField.NumberFieldMvpolyFinrank97

namespace aux_sym_5167.AuxNs1180

open MvPolynomial NumberField Height Module V.aux_sym_7037 AuxNs228 AuxNs3700 AuxNs3108

variable {G G₁ G' : ℕ → ℕ}

def numberFieldFinrankLogDef_111 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : AuxNs2966 M), AuxStruct29 g B e ![] → X.AuxNs32 g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → mvpolyDef_62 X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y → aux_sym_6190 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * aux_decl_297 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem aux_lem_7618 {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * aux_decl_297 B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * aux_decl_297 B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (aux_le_lem_9288 F)))

theorem of_mvpoly_lem_306 {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : AuxStruct29 g B e ![])
    (h : g ≤ s) : AuxStruct29 s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, aux_sym_6714 h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem aux_lem_20194 {m₀ : ℕ → ℕ} (levels : AuxNs896 m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : AuxNs4873.LevelWithInternal G) : numberFieldFinrankLogDef_111 G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.aux_le_lem_110
  have two : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have aux_sym_4175 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.AuxNs6166 B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.aux_eq_lem_163 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.aux_le_lem_6 (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.aux_le_lem_6 (hG.aux_sym_266
    (hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.aux_sym_582 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.aux_le_lem_6 le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (of_mvpoly_lem_306 hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (aux_lem_7501 ha) fun h => h.trans (aux_lem_7618 ha hb)

theorem aux_lem_10872 (hG : aux_sym_8606 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_7831 : AuxNs279 G G₁)
    (field : numberFieldFinrankLogDef_111 G) : aevalDef_24 G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := aux_sym_7831 (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.aux_le_lem_6 (h₁.aux_le_lem_2123 g))
  have top : s ≤ G₁^[2] g := (hG.aux_sym_582 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → mvpolyDef_62 X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.aux_le_lem_6 (h₁.aux_sym_266 (top.trans
      (h₁.aux_sym_3857 le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.aux_sym_582 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (of_mvpoly_lem_306 hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (aux_lem_7501 one h)).trans (aux_lem_7618 (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 X.auxDef_4941 s _ X.x X.T ρ rfl hX (aux_sym_6714 (by omega) hρ) h
  exact free ⟨H, H₀, aux_sym_6714 one H₁, H₂ F y sp zero⟩

end aux_sym_5167.AuxNs1180
