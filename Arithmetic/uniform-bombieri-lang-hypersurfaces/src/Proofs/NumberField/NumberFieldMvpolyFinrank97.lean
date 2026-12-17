import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly114
import Proofs.NumberField.NumberFieldMvpolyFinrank94
import Proofs.NumberField.NumberFieldDerivationPolyLe2

namespace aux_sym_5167.AuxNs4873

open MvPolynomial NumberField Height Module V.aux_sym_7037 AuxNs228 AuxNs3700 AuxNs3108

variable {K G G₁ G' : ℕ → ℕ}

theorem aux_lem_2771 (mono : mvpolyDef_181) (aux_sym_10126 : auxDef_27) (adj : auxDef_163) (lift : Lift K G) (aux_sym_3750 : mvpolyAevalDef_43 K)
    (hL : Lift G G') (aux_sym_4057 : numberFieldMvpolyFinrankDef_23 G) : LevelWithInternal G' := by
  intro g M r m B e X f hd hX m₀ hm ne sec ind F _ _ y hy
  have hG := hL.1
  have hM := hd.1
  have hn := X.aux_le_lem_110
  obtain ⟨a, ha, s, q, s₀, q₀, aux_sym_2994⟩ : ∃ a ≤ G g, X.AuxNs2938 B a 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.aux_eq_lem_163 n₀ O hO.1) hO.2.1⟩
    have two : g + 2 ≤ K^[1] g := lift.1.aux_le_lem_2123 g
    exact aux_lem_5631 (Q := fun g X B => ∃ v ≤ K^[4] g, auxDef_4963 X B v) lift aux_sym_10126 aux_sym_3750
      (fun _ _ _ _ _ _ _ aux_sym_7356 _ _ _ _ ⟨v, aux_sym_6589, h⟩ => ⟨v, aux_sym_6589.trans (lift.1.aux_sym_3857 le_rfl aux_sym_7356), h⟩) g g M r B e X le_rfl
      hd hX ne n₀ ⟨_, lift.1.up (lift.1.aux_sym_32 (lift.1.aux_sym_351 (show X.n ≤ K^[1] g by omega) (hm.trans (by omega)))
        (lift.1.up (show X.n ≤ K^[1] g by omega) (by norm_num))) (by norm_num), mono M r m B X f n₀ m₀ sec ind⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X.n + 3 := ⟨_, rfl⟩
  obtain ⟨w, w₀, hw⟩ := adj M r (M + 1) (a * t) 0 B e X (fun i => X.x i ^ t) (fun j => (hd.2.1 j).1) ne
    ⟨s, q ^ t, s₀, pow_ne_zero _ q₀, fun i => by
      have := (aux_sym_2994 i).pow t
      rwa [mul_pow, ← pow_mul, mul_comm s t, pow_mul, mul_right_comm, zero_mul, zero_mul, ← zero_mul s] at this⟩
  have two : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have four : 2 * g + 4 ≤ G^[2] g := le_trans (by omega) (hG.aux_sym_266 two two)
  have wt : a * t ≤ G^[3] g := hG.aux_sym_351 (hG.up (i := 1) ha (by norm_num)) (by omega)
  have aux_sym_7269 : a * t + (2 * g + 4) ≤ G^[4] g := hG.aux_sym_266 wt (hG.up four (by norm_num))
  have hb : G (G^[4] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.aux_le_lem_6 (hG.aux_sym_266
    (hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.aux_sym_582 4 _)))) (by norm_num)
  have ha' : G^[4] g ≤ G' g := hL.le le_rfl (by norm_num)
  have he : G (G^[4] g) ≤ G' g := hL.le (hG.aux_le_lem_6 le_rfl) (by norm_num)
  generalize G^[4] g = u at *
  refine (aux_sym_4057 u M r (M + 1) (a * t + 1) (0 + (X.n + 1)) B e (fun i => MvPolynomial.X i ^ t) X w
    ⟨by omega, fun j => ⟨(hd.2.1 j).1, aux_sym_6714 (by omega) (hd.2.1 j).2⟩,
      fun i => aux_sym_6714 (by omega) (aux_lem_9332 (mvpoly_lem_226 i) t)⟩ (hX.mono (by omega)) (by omega) ne w₀
    (fun i => by simpa only [map_pow, aeval_X] using hw i) F y hy).imp (aux_lem_7501 he) fun h => ?_
  rw [aeval_eq_of_number_field_lem] at h
  simp only [aeval_X] at h
  have hc : 0 ≤ aux_decl_297 B e y := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have one : (1 / ((u : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have r₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show a * t + 1 ≤ G' g by omega)) hc
  have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hb) (zero_le_one.trans (aux_le_lem_9288 F))
  have r₃ := mul_le_mul_of_nonneg_right one (logHeight_nonneg y)
  have r₄ : (t : ℝ) = X.n + 3 := by exact_mod_cast ht
  rw [r₄, show ((0 + (X.n + 1) : ℕ) : ℝ) = X.n + 1 by simp] at h
  change _ * logHeight y ≤ _ at h
  linarith

def numberFieldFinrankLogDef_111 (G : ℕ → ℕ) : Prop := ∀ (g M : ℕ) (X : AuxNs2966 M), M ≤ g → X.AuxNs32 g → (0 < X.n → AuxNs5782.AuxNs1889 X.K) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y → aux_sym_6190 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem aux_lem_20194 {m₀ : ℕ → ℕ} (levels : AuxNs896 m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : LevelWithInternal G) : numberFieldFinrankLogDef_111 G' := by
  intro g M X hM hX gen F _ _ y hy
  have hG := hL.1
  have hn := X.aux_le_lem_110
  have two : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have aux_sym_4175 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.AuxNs6166 (fun _ : Fin 1 => 1) m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.aux_eq_lem_163 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M X n₀ (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.aux_le_lem_6 (show X.n ≤ G^[1] g by omega)), fun i => (reg i).aux_lem_157, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.aux_le_lem_6 (hG.aux_sym_266
    (hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.aux_sym_582 2 _)))) (by norm_num)
  refine (level (G^[2] g) M 1 m (fun _ => 1) (fun _ => 0) X f
    ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, aux_sym_413⟩, (·.elim0)⟩ (hX.mono (by omega)) m₁ m₂ ⟨0, by simp⟩ sec
    ind F y hy).imp (aux_lem_7501 (hL.le (hG.aux_le_lem_6 le_rfl) (by norm_num))) fun h => ?_
  rw [show aux_decl_297 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [aux_decl_297], mul_zero,
    zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (aux_le_lem_9288 F)))

theorem aux_lem_10872 (hG : aux_sym_8606 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_7831 : AuxNs279 G G₁)
    (field : numberFieldFinrankLogDef_111 G) : aevalDef_24 G' := by
  intro g M hM F _ _ y hy
  obtain ⟨s, X, a, b, hX, sp, free⟩ := aux_sym_7831 (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : s ≤ G₁^[2] g := (hG.aux_sym_582 9 s).trans (b.trans (h₁.aux_le_lem_6 (h₁.aux_le_lem_2123 g)))
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → AuxNs5782.AuxNs1889 X.K
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.aux_le_lem_6 (h₁.aux_sym_266 (top.trans
      (h₁.aux_sym_3857 le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.aux_sym_582 2 _))))) (by norm_num)
    exact .inl (((field s M X (by omega) hX gen F y sp).resolve_left fun h => free (aux_lem_7501 one h)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (aux_le_lem_9288 F))))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 X.auxDef_4941 s _ X.x X.T ρ rfl hX (aux_sym_6714 (by omega) hρ) h
  exact free ⟨H, H₀, aux_sym_6714 one H₁, H₂ F y sp zero⟩

end aux_sym_5167.AuxNs4873
