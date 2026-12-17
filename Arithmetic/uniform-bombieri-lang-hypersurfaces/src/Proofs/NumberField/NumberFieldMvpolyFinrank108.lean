import Proofs.NumberField.NumberFieldMvpolyFinrank95
import Proofs.NumberField.NumberFieldMvpolyMatrix94

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField Height Module V.aux_sym_7037

variable {M r N : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ}

theorem AuxNs2966.AuxNs6166.aux_lem_506 {X : AuxNs2966 M} {m k : ℕ} {f : X.K} (h : X.AuxNs6166 B m k f) (l : ℕ) :
    X.AuxNs6166 B m (k + l) f := fun O b a c d => (h O b a c d).imp fun u hu => ⟨hu.1, by
  convert mul_mem (pow_mem (d 0) l) hu.2.1 using 1
  rw [X.one, pow_add, one_div, inv_pow]
  field_simp, hu.2.2⟩

theorem AuxNs2966.AuxNs2938.aux_sym_2188 {X : AuxNs2966 M} {a b : ℕ} {v : Fin N → X.K} (h : X.AuxNs2938 B a b v) : X.mvpolyDef_343 B a b v := by
  obtain ⟨s, q, hs, hq, h⟩ := h
  refine fun t => ⟨s, q ^ t, hs, pow_ne_zero t hq, fun i => ?_⟩
  convert ((h i).pow t).aux_lem_506 s using 1 <;> ring

theorem aux_lem_14364 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : ∃ t, 0 < t ∧ t * g + t + g + 4 ≤ G^[6] g ∧
    2 * g + 1 ≤ G^[6] g ∧ (t : ℝ) * (1 / (g + 1)) = 2 * (g + 3) := by
  have two : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have four : g + 4 ≤ G^[2] g := le_trans (by omega) (hG.aux_sym_266 two two)
  have h : 2 * (g + 1) * (g + 3) ≤ G^[3] g := hG.aux_sym_351 (le_trans (by omega) (hG.aux_sym_266 two two)) (by omega)
  have h' := hG.aux_sym_266 (hG.aux_sym_266 (hG.aux_sym_351 h (hG.aux_sym_582 3 g)) (hG.up h (by norm_num))) (hG.up four (by norm_num))
  refine ⟨2 * (g + 1) * (g + 3), by positivity, h', hG.up (le_trans (by omega) (hG.aux_sym_266 two two)) (by norm_num), ?_⟩
  push_cast
  field_simp

variable {G G' : ℕ → ℕ}

theorem aux_lem_239 (hL : Lift G G') (g d : ℕ) : G (G^[6] g + d) ≤ G' (g + d) := hL.le (hL.1.aux_le_lem_6 (hL.1.aux_sym_266
  (hL.1.aux_sym_3857 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hL.1.aux_sym_582 6 _)))) (by norm_num)

theorem aux_lem_26090 (adj : auxDef_163) (hL : Lift G G') (aux_sym_4057 : numberFieldMvpolyFinrankDef_5 G) : numberFieldMvpolyFinrankDef_10 G' := by
  intro g M r N a b B e p X hd hX hab ne aux_sym_2188 F _ _ y hy
  obtain ⟨t, t₀, ht, -, hε⟩ := aux_lem_14364 hL.1 g
  obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) ne (aux_sym_2188 t)
  have hn : X.n ≤ g + 1 := by have := X.aux_le_lem_110; have := hd.1; omega
  refine (aux_sym_4057 (G^[6] g) M r N (a * t + 1) (b * t + 1 + (X.n + 1)) B e _ X q (hd.pow t (by omega) (by omega))
    (hX.mono (by omega)) (by nlinarith) ne hq (fun i => by simpa only [map_pow] using sec i) F y hy).imp
    (aux_lem_7501 (aux_lem_239 hL g _)) fun h => ?_
  rw [aeval_eq_of_number_field_lem] at h
  have t₁ : (1 : ℝ) ≤ t := Nat.one_le_cast.2 t₀
  have hb : (G (G^[6] g + finrank ℚ F) : ℝ) ≤ t * G' (g + finrank ℚ F) :=
    (Nat.cast_le.2 (aux_lem_239 hL g _)).trans (le_mul_of_one_le_left (by positivity) t₁)
  have one : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le t₁)
  rw [mul_add (t : ℝ), mul_add (t : ℝ), ← mul_assoc, ← mul_assoc, mul_add (t : ℝ), mul_add (t : ℝ), hε]
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (aux_le_lem_3612 y))
    (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y))) hb

theorem aux_lem_13729 (adj : auxDef_163) (hL : Lift G G') (transfer : numberFieldMvpolyFinrankDef_30 G) : numberFieldMvpolyFinrankDef_105 G' := by
  intro g M r N a b B e p hd hab F _ _ y hy ne aux_sym_2188
  obtain ⟨t, t₀, ht, aux_sym_7269, hε⟩ := aux_lem_14364 hL.1 g
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine (transfer (G^[6] g) M r N B e p (a + 1 / (g + 1)) (b + 1 / (g + 1) / 2)
    (by simpa using hd.pow 1 (g' := G^[6] g) (by omega) (by omega)) (by positivity) (by positivity) F y hy ne
    fun X pos sp rel => ?_).trans ?_
  · obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) (ne.imp fun l hl h => hl (sp _ h))
      (aux_sym_2188 X pos sp (fun ρ h => rel ρ (aux_sym_6714 (by omega) h)) t)
    have hn : X.n ≤ g + 1 := by have := X.aux_le_lem_110; have := hd.1; omega
    have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
    refine ⟨t, _, _, q, t₀, by nlinarith, ?_, ?_, hq, sec⟩ <;> push_cast <;> linarith
  · have : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 / (g + 1) / 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : (g + 1) * 2 ≤ G^[6] g + 1))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y)))
      (Nat.cast_le.2 (aux_lem_239 hL g _))

end aux_sym_5167.AuxNs228
