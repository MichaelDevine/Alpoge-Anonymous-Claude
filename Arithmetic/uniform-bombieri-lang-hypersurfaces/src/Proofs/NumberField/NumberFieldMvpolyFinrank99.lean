import Proofs.NumberField.NumberFieldMvpolyMatrix94
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation31

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField Height Module aux_sym_4157 V.aux_sym_7037

theorem aux_lem_17664 : auxDef_5045 := by
  intro G₀ G G' le hL aux_sym_8186 aux_sym_4057 g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.aux_sym_582 i g
  have two : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have hM := hd.1
  have hn := X.aux_le_lem_110
  let P := AuxNs6495.aux_sym_352 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), AuxNs6495.aux_sym_84 X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => AuxNs6495.aux_eq_lem_9535 w (X.aux_ne_zero_lem_678 i)
  have size : ∀ b, aux_sym_9536 g (X.x ∘ X.T) (AuxNs6495.aux_sym_84 X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := AuxNs6495.aux_ne_zero_lem_39 X.one b
    rw [hc _ _ X.one]
    exact hX c
  have aux_sym_1352 : ∀ {s}, aux_sym_388 g s → aux_sym_388 (G^[5] g) (AuxNs6495.aux_decl_178 X.x s) := fun h =>
    aux_sym_6714 (hG.up (hG.aux_sym_266 (up 0) (by simp)) (by norm_num)) (AuxNs6495.aux_decl_408 h)
  have quot : ∀ i, AuxNs6360 (G^[5] g) (AuxNs6495.aux_sym_84 X.x X.x) (aeval X.x (p i) * q / X.aux_sym_219 (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : aux_sym_9536 (G (G^[3] g)) X.auxDef_4941.y (aeval X.x (p i) * q / X.aux_sym_219 (X.x ∘ X.T) ^ m) := by
      refine (aux_sym_8186.2.1 X.auxDef_4941 _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, aux_sym_413,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [aux_sym_10705 (up 3) hs, aux_sym_10705 (up 3) (hX b)]
      · refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 (aux_sym_10023 (hd.2.2 i) _) (mvpoly_lem_226 _)) (aux_lem_9332
          ((aux_lem_31905 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => mvpoly_lem_226 _).2 m))
        refine hG.aux_sym_266 (hG.up (le_trans (by omega) two) (by norm_num)) (hG.aux_sym_351 (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.prod_eq_lem_112]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have aux_sym_7269 : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.aux_sym_117 _).le
    rw [← h₅]
    exact aux_sym_8186.2.2.2.2.1 X.auxDef_4941 _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) aux_sym_7269),
      (Fintype.card_fin _).trans_le (le_trans (by omega) aux_sym_7269), fun b => aux_sym_10705 (le_trans (by omega) aux_sym_7269) (size b)⟩
      h₄ (P.intermediate_field_fld_3.ge trivial)
  have h₀ := AuxNs6495.aux_lem_98 hy
  have h₁ := AuxNs6495.aux_lem_6361 hy X.one
  have key := aux_sym_4057 (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => AuxNs6495.aux_decl_178 X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact aux_sym_10705 (up 5) (size b),
      fun j => aux_sym_1352 (hd.2.1 j).2⟩, hG.up (hG.aux_sym_266 (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := AuxNs6495.aux_sym_7565 X.one O b hb
      obtain ⟨u, u₁, aux_sym_2424, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at aux_sym_2424, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => aux_sym_1352 (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (AuxNs6495.aux_decl_178 X.x (p i)) = _ from AuxNs6495.aeval_eq_of_mvpoly_lem_27 (fun _ h => h) _]
      field_simp)
    F (AuxNs6495.aux_sym_84 X.x y) (AuxNs6495.aux_sym_3745 hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.aux_le_lem_6 (hG.aux_sym_266
    (hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.aux_sym_582 5 _))))
  refine key.imp (fun h => aux_lem_7501 (hL.le hb (by norm_num)) (by rwa [comp] at h)) fun h => ?_
  have hc : P.logSumDef_13 (AuxNs6495.aux_sym_84 X.x y) = aux_decl_297 B e y / d := by
    simp only [Pair.logSumDef_13, aux_decl_297, P, AuxNs6495.aeval_eq_of_mvpoly_lem_27 h₀, AuxNs6495.iff_of_valuation_lem_13 _ X.one h₀ h₁]
    rfl
  simp only [AuxNs6495.aeval_eq_of_mvpoly_lem_27 h₀] at h
  rw [hc, AuxNs6495.eq_of_number_field_lem_14 h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.aux_sym_351 ((Nat.le_add_left _ _).trans (hG.aux_sym_582 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * (aux_decl_297 B e y + Real.log |(discr F : ℝ)|) +
    (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y + d * G₀ (G^[5] g + d) ≤ _ by linarith))
  field_simp
  ring

end aux_sym_5167.AuxNs228
