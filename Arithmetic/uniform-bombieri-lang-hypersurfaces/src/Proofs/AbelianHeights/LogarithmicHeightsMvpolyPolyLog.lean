import Proofs.AbelianHeights.LogarithmicHeightsAbelianHeightsEq
import Proofs.AbelianHeights.ProjectiveHeightsAbelianHeights62

namespace Arithmetic2.LogarithmicHeights

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer Brody AbelianHeightsNs264

variable {G G₁ G' : ℕ → ℕ}

def IsMvpolyPolyLogHeightExistsPred60 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : ConvexMeasureIncNs M), Data2 g B e ![] → X.PolynomialRingsNs10 g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → IsValMvpolyPolyExistsPred X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count_2 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem core_arithmetic_le_lem_1612 {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * count_2 B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * count_2 B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (polynomial_rings_le_lem_1688 F)))

theorem abelian_heights_prop_of_mvpoly_poly_lem_76 {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : Data2 g B e ![])
    (h : g ≤ s) : Data2 s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, witt_subspace_prop_of_mvpoly_poly_lem_190 h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem WittSubspaceStruct202 {m₀ : ℕ → ℕ} (levels : WittSubspaceNs138 m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : ProjectiveHeights.LevelWith G) : IsMvpolyPolyLogHeightExistsPred60 G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.abs_le_lem_20
  have two : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have core_arithmetic_eq_lem_9458 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.AbelianHeightsNs520 B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.convex_measure_eq_lem_86 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.abelian_heights_le_lem_2 (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14
    (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.abelian_heights_le_lem_2 le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (abelian_heights_prop_of_mvpoly_poly_lem_76 hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (abelian_heights_prop_lem_178 ha) fun h => h.trans (core_arithmetic_le_lem_1612 ha hb)

theorem abs_lt_lem_188 (hG : CoreArithmeticNs3170 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (core_arithmetic_eq_lem_18102 : PolynomialRingsNs70 G G₁)
    (field : IsMvpolyPolyLogHeightExistsPred60 G) : IsMvpolyPolyExistsPred206 G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := core_arithmetic_eq_lem_18102 (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.abelian_heights_le_lem_2 (h₁.witt_subspace_le_lem_236 g))
  have top : s ≤ G₁^[2] g := (hG.core_arithmetic_le_lem_262 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → IsValMvpolyPolyExistsPred X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.abelian_heights_le_lem_2 (h₁.log_le_lem_14 (top.trans
      (h₁.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.core_arithmetic_le_lem_262 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (abelian_heights_prop_of_mvpoly_poly_lem_76 hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (abelian_heights_prop_lem_178 one h)).trans (core_arithmetic_le_lem_1612 (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 X.artinGaloisDef_576 s _ X.x X.T ρ rfl hX (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hρ) h
  exact free ⟨H, H₀, witt_subspace_prop_of_mvpoly_poly_lem_190 one H₁, H₂ F y sp zero⟩

end Arithmetic2.LogarithmicHeights
