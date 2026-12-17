module
public import Proofs.NumberField.NumberFieldDerivationMvpoly21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype

namespace AuxNs5564

theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem aux_ne_zero_lem_772 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : AuxNs318 s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem aux_lem_24034 (hC : AuxNs6826) (hS : AuxNs6842) (hE : mvpolyAevalDef_68)
    (hH : numberFieldFinrankLogDef_13) : AuxNs5564 := by
  intro h_step_49295 G G' hL hT hSB h_step_36498 E s ρ b ι α β γ _ _ _ _ _ w θ u v T aux_sym_10797 hcard hy h1 hu aux_sym_6589 h_step_11312 F _ _ x aux_sym_8921 hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := h_step_36498 E s ρ ι α β γ w θ u v T aux_sym_10797 (by omega) hy h1 hu aux_sym_6589
  have h_step_5138 := h_step_49295 ι α β γ E.K s (G s) ρ b n w θ u v π h1 h_step_11312
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine aux_lem_7501 (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 aux_sym_10797 hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.aux_sym_266 (hG.aux_sym_582 1 s) le_rfl
    exact ((hG.aux_le_lem_9759 3 h2).trans (hG.aux_sym_3857 (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, h_step_16711, hnum⟩ := π.aux_sym_1139 F x hx hoff
  obtain ⟨i₀, j₀, aux_sym_2202⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, aux_sym_8385, -⟩ := aux_sym_2202 F t y (Units.mk0 _ hΔ) rfl h_step_16711
  simp only [hx', Option.elim, one_mul] at hunit aux_sym_8385
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have aux_sym_10642 : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have aux_sym_2511 : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, h_step_16711, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have aux_sym_9449 : t ≠ 0 := aux_ne_zero_lem_772 π hΔ h_step_16711 (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have h_step_51916 : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h_step_6888 := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm h_step_5138
  have h_step_40194 := hC ι α β γ E.K (G s) ρ n (s + 1)
    (auxDef_2607 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have h_step_14151 := hSB _ 1 (s + 1) _ _ _ h_step_40194 one_pos (by omega) (by omega) (by omega) h_step_6888 s ρ (by omega)
  have h_step_3961 : (π.aux_decl_194 (s + 1)).aux_sym_1161 t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.aux_decl_194 (s + 1)).I, aeval ((π.aux_decl_194 (s + 1)).aux_sym_1161 t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [h_step_3961]
    erw [map_mul, aeval_eval_eq_of_mvpoly_lem_72, h_step_16711, mul_zero]
  have h_step_31042 : ∃ c, aeval ((π.aux_decl_194 (s + 1)).aux_sym_1161 t fun _ => y) ((π.aux_decl_194 (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [h_step_3961]
    show aeval _ (rename Sum.inl π.Δ * mvpolyPolyEvalDef_7 (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, aeval_eval_eq_of_mvpoly_lem_72, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ aux_sym_2511
  have hW : (fun f => aeval ((π.aux_decl_194 (s + 1)).aux_sym_1161 t fun _ => y) ((π.aux_decl_194 (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [h_step_3961]
    show aeval _ ((mvpolyPolyEvalDef_7 (π.num (some (v f.1))) * mvpolyPolyEvalDef_7 (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, aeval_eval_eq_of_mvpoly_lem_72, aeval_eval_eq_of_mvpoly_lem_72, hnum, hnum]
    rfl
  have hB := h_step_14151 F F aux_sym_8921 t (fun _ => y) hrel h_step_31042 aux_sym_9449
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (auxDef_2607 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => aux_sym_10642 (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [aux_sym_8385 j]; simp [aux_sym_3969]) hB
  have s1 : s ≤ G^[1] s := hG.aux_sym_582 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.aux_le_lem_2123 s)
  have aux_sym_5555 : 1000 ≤ G^[2] s := hG.aux_le_lem_4309 s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have h_step_11541 : G (auxDef_2607 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.aux_sym_1341 g1
    have e2 : s + 1 ≤ G^[2] s := hG.aux_sym_266 s1 (le_trans (by norm_num) c1)
    have aux_sym_7858 : b * (s + 1) ≤ G^[3] s := hG.aux_sym_351 (U (le_trans (by omega) s1) (by norm_num)) e2
    have aux_sym_755 : π.F.natDegree * π.wt ≤ G^[2] s := hG.aux_sym_351 (h_step_51916.trans g1) (hwt.trans g1)
    have aux_sym_6595 : s + 2 ^ G s ≤ G^[3] s := hG.aux_sym_266 (U s1 (by norm_num)) e1
    have aux_sym_8197 : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.aux_sym_266 aux_sym_6595 aux_sym_7858
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.aux_sym_266 aux_sym_8197 (U aux_sym_755 (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.aux_sym_351 (le_trans (by norm_num) aux_sym_5555) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.aux_sym_266 f1 (U (le_trans (by norm_num) aux_sym_5555) (by norm_num))
    have aux_sym_2616 : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.aux_sym_32 f2 (U (le_trans (by norm_num) aux_sym_5555) (by norm_num))
    have aux_sym_9157 : s + 1 + 1 ≤ G^[3] s := hG.aux_sym_266 e2 (le_trans (by norm_num) aux_sym_5555)
    have aux_sym_3991 : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.aux_sym_351 (U aux_sym_9157 (by norm_num)) (U aux_sym_2616 (by norm_num))
    have aux_sym_2362 : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.aux_sym_1341 aux_sym_3991
    have aux_sym_6272 : card γ * card α ≤ G^[2] s := hG.aux_sym_351 (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : auxDef_2607 (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.aux_sym_266 (U aux_sym_6272 (by norm_num)) aux_sym_2362
    have hN := hG.aux_sym_266 hcone (U hp0 (by norm_num))
    have h_step_256 := hG.aux_sym_266 hN (U s1 (by norm_num))
    have h_step_42554 := hG.aux_sym_266 h_step_256 (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.aux_le_lem_6 h_step_42554
  generalize G (auxDef_2607 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK h_step_11541
  have aux_sym_1276 : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have aux_sym_5336 : s * (s * s) ≤ G^[3] s := hG.aux_sym_351 (U s1 (by norm_num)) (hG.aux_sym_351 s1 s1)
    have aux_sym_1630 : 2 * (s * (s * s)) ≤ G^[4] s := hG.aux_sym_351 (le_trans (by norm_num) (U aux_sym_5555 (by norm_num))) aux_sym_5336
    have aux_sym_3657 : 2 * (G s + 1) ≤ G^[3] s :=
      hG.aux_sym_351 (le_trans (by norm_num) aux_sym_5555) (hG.aux_sym_266 g1 (le_trans (by norm_num) c1))
    have aux_sym_9236 : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.aux_sym_266 h_step_11541 (U aux_sym_1630 (by norm_num))
    have aux_sym_4183 : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.aux_sym_266 aux_sym_9236 (U aux_sym_3657 (by norm_num))
    have aux_sym_7150 := hG.aux_sym_351 (U s1 (by norm_num)) aux_sym_4183
    exact (aux_sym_7150.trans (hG.aux_sym_3857 (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have h_step_24792 : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast h_step_24792)
  have aux_sym_1247 : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have aux_sym_7933 : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have aux_sym_2187 : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast aux_sym_8921) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast aux_sym_1276

end AuxNs5564

end aux_sym_5167.aux_sym_6953.AuxNs6656
