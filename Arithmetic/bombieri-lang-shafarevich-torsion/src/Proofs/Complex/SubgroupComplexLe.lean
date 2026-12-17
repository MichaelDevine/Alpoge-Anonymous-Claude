import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29

namespace AuxNs4304.AuxNs98

open AuxNs2092.K AuxNs3983

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem aux_sym_582 (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((aux_decl_739 e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [aux_decl_739]; omega) (ih (aux_decl_739 e C d G x))

private theorem AuxNs4488.mono {g k} {X : AuxNs3983 g k Γ} {D D' H H'} (h : X.AuxNs4488 D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.AuxNs4488 D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem aux_sym_4905 : AuxNs2969 → AuxNs4722 → AuxNs4224 → AuxNs5894 → AuxNs962 → auxDef_13673 := by
  intro rules aux_sym_555 zero restrict low e C aux_sym_8652 G Γ X d a η i₀ hd fixed height
  have h_step_565 := height.1
  suffices key : ∀ j g k (Y : AuxNs3983 g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.AuxNs437 → 0 < ν →
      ν • a - φ.real b ∈ X.auxDef_170 → X.AuxNs329 a ((aux_decl_739 e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.aux_decl_6 X) a 1 1 G.lt_succ_self le_rfl Hom.aux_lem_18461 one_pos (by simp [Hom.aux_decl_6])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ h_step_20693 hb
    have up := aux_sym_582 (e := e) (C := C) (d := d) (G := G) j (aux_decl_739 e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * sumDef_54 e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ h_step_20693.ne' hb
    obtain ⟨p₁, p₂⟩ := aux_sym_555 _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, h_step_20693, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.auxDef_2291 (sumDef_220 e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ h_step_20693
      refine ⟨ν, h_step_20693, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, AuxNs4488.mono
        (low e C aux_sym_8652 _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) h_step_565
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (sumDef_220 e C d (G + k)) (G + k + sumDef_220 e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos h_step_20693 (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (aux_sym_5676 (G + k + sumDef_220 e C d (G + k))).factorial) (φ.aux_mem_lem_2211 hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end AuxNs4304.AuxNs98
