import Proofs.MvPolynomial.MvpolyPolyMatrix200
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology
open aux_sym_7836 (AuxNs781 aux_sym_225 AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_10665.P (aux_sym_10006)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
variable [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e}
theorem aux_lem_20998 (alg : auxDef_9491) (aux_sym_10622 : auxDef_4396) (aux_sym_6849 : F.aux_sym_11004) : auxDef_4961 := fun red aux_sym_7769 _ _ aux_sym_1028 aux_sym_8277 aux_sym_4002 pr pos nb aux_sym_9748 ho aux_sym_3011 D C g aux_sym_10991 => by
  obtain ⟨n₁, h, red⟩ := red D C g aux_sym_10991
  obtain ⟨n₂, -, aux_sym_7769⟩ := aux_sym_7769 D C g aux_sym_10991
  obtain ⟨n₃, -, pos⟩ := pos D C g aux_sym_10991
  obtain ⟨n₄, -, nb⟩ := nb D C g aux_sym_10991
  obtain ⟨h_step_18959, -, aux_sym_9748⟩ := aux_sym_9748 D C g aux_sym_10991
  obtain ⟨n, -, ho⟩ := ho D C g aux_sym_10991
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + h_step_18959), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 aux_sym_886 G A B w aux_sym_6886 hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨h_step_54303, d⟩ := aux_sym_7769 p e o (by omega) Λ P h b 1 mk ⟨_, (aux_lem_26682 e.hH.1 m).1, (aux_lem_26682 e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have aux_sym_543 := (nb P h_step_54303).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at aux_sym_543
  obtain ⟨v₁, u₁⟩ := aux_sym_543 (aux_lem_2307 (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, aux_sym_2424, u₃, mv, aux_sym_2926⟩ := aux_sym_886.aux_sym_8492 N P h b h₁ Q Λ h_step_54303 Δ mk aux_sym_6886.y.1 (d.symm ▸ (aux_mem_lem_1077 w).2) aux_sym_6886.y.2
  obtain ⟨k, h_step_5194, g₄, u₄⟩ := aux_sym_6886.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 aux_decl_168.one_lt
  have p0 := one_pos.trans p1'
  have aux_sym_1137 := pow_pos aux_decl_168.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, aux_sym_6612, r1, r2, aux_sym_1252⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : aux_sym_3628 e} {Δ : AuxNs444 Λ P} {ρ U v g}, Δ.aux_sym_7508 ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.aux_sym_7508 (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 aux_sym_6612)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace aux_sym_2424 := on aux_sym_2424 (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 aux_sym_6612)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := aux_lem_21125 (P := P) (B.1.symm ▸ aux_mem_lem_2615)
  rw [B.1] at a₁
  have a₄ := aux_lem_21125 k
  have aux_sym_6170 := aux_lem_4423 G.1
  obtain ⟨x, x1, ω, β₀, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_3011 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (aux_sym_10622 D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have aux_sym_6682 : ∀ S : Set (aux_sym_3583 D.n ℝ), S ⊆ aux_sym_1032 (D.aux_sym_5807 M) S := fun S z a => ⟨1, one_mem _, z, a, (aux_sym_10665.P.aux_sym_324 z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V aux_sym_2424.1 aux_sym_2424.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, h_step_17806, rfl, h_step_33222⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P h_step_54303).2 _ V v₂ 1 aux_sym_2424).1).1 M _ _ _ a₂
    have q := (aux_sym_9748 p e o (by omega) M _ Λ P h_step_54303 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) aux_sym_2424 a₂).1 _ (cl U _ aux_sym_6170)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ h_step_17806
    obtain ⟨δ, h_step_52365, aux_sym_2499⟩ := aux_sym_1028 D _ F x s₂ Λ M U _ aux_sym_6170 (q fun Z w l d => d.2.mono fun z a =>
      aux_sym_6682 _ ((aux_sym_4002 D _ U t _ Λ _ (aux_lem_2847 B G A)).1 ⟨_, of_complex_lem_916 l z, a⟩))
    have s₃ := aux_lem_31210 s₂ h_step_17806.1 h_step_33222
    obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_sym_6849 D D _ U _ (aux_lem_9989 (aux_lem_5129 h_step_17806.1 (aux_lem_11085 h_step_52365))) aux_sym_6170
    obtain ⟨ε, h_step_49238, z, aux_sym_7014, aux_sym_619⟩ := ((aux_sym_9748 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z h_step_5194 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ aux_sym_7635)
      (fun W w l' t => (aux_sym_8277 D _ F' _ s₃ Λ _ (aux_lem_26682 e.hH.1 u₃.2.2.2.2.1).1 (aux_lem_11706 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => aux_sym_6682 _ (aux_sym_4725.le ((aux_sym_2499 ⟨W, c, aux_lem_28338 d (aux_lem_33225 h_step_17806.1) (by
          rw [← h_step_33222, Matrix.mul_assoc, ← K.aux_eq_lem_12289, aux_eq_lem_8832 h_step_17806.1, K.aux_eq_lem_8533, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (aux_lem_12298 _ _ z).trans (by rw [aux_eq_lem_2869, a.2, ← aux_lem_12298, aux_eq_lem_8832 h_step_17806.1, aux_lem_7875])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [aux_eq_zero_lem_1359], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z h_step_5194 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, aux_sym_2634, rfl⟩ := aux_sym_4725.ge aux_sym_7014
    exact ⟨z, aux_sym_2634, _, aux_lem_21163 aux_decl_168 h_step_17806 h_step_49238 h_step_52365, by rw [aux_sym_619, mul_assoc, aux_lem_12298, aux_eq_lem_2869]; rfl⟩
  have aux_sym_5336 := aux_eq_lem_16587 h3 k.1
  refine ⟨x, x1, ω, _, Z.E * aux_decl_38 β₀, aux_lem_15787 (aux_lem_17792 h3 k) (aux_mem_lem_856 aux_sym_8407.1 (aux_lem_19064 three_pos (aux_sym_2605.2 fun q => by
    rw [aux_eq_lem_7028]; exact (aux_sym_2605.1 aux_sym_8407.2 q).trans (aux_sym_2605.1 k.2.1 q)))), aux_sym_5404, ⟨β₀, aux_sym_8407.1, aux_sym_6691, by
      rw [inv_eq_right_inv (B := aux_sym_4055 p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (aux_sym_4055 p β₀), aux_eq_lem_12394 aux_sym_8407.1, one_mul, aux_sym_5336]),
        ← mul_assoc, aux_eq_lem_12394 aux_sym_8407.1, one_mul], rfl⟩, fun M l => ⟨(aux_sym_9087 M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨aux_sym_3055, -⟩, β, h_step_39726, h_step_6302⟩ := aux_sym_9087 M l
  have aux_sym_9368 := aux_sym_10665.P.aux_sym_9938 (aux_iff_lem_611.1 aux_sym_3055).1 x1.1
  generalize aux_sym_47 (ω M) x = z at h_step_6302 aux_sym_9368
  rw [← aux_sym_1252] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have aux_sym_9222 : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right aux_decl_168.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have aux_sym_8421 := fun i h => (Nat.pow_le_pow_right (i := i) (aux_sym_6612.trans_le t1) h).trans hE
  have e1 := (aux_sym_9222 (2 * N + 2 * N) 4 (by omega)).trans (aux_sym_8421 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((aux_decl_168.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (aux_sym_8421 1 (by omega)))
  have aux_sym_7858 : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (aux_sym_9222 _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (aux_sym_9222 _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact aux_sym_8421 _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q h_step_54303 Δ r _ a P V V' Z v₁ v₂ v₃ h_step_5194 1 1 g₃ g₄ _ _ _ _ l aux_sym_6612 hb u₁ aux_sym_2424 u₃ u₄
      ⟨α⁻¹, aux_lem_33225 a1, by rw [a2, ← aux_lem_12298, aux_eq_lem_14076 a1, aux_lem_7875], by rw [a3, ← mul_assoc, aux_eq_lem_12667 a1, one_mul], by
        rw [← aux_sym_6438, Matrix.mul_assoc, ← K.aux_eq_lem_12289, aux_eq_lem_8832 a1, K.aux_eq_lem_8533, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (aux_sym_2926 i j).1) (a₁ M) (a₄ M) κ f m F or
    refine aux_sym_4865 l c1 h_step_39726 (by rw [one_mul, aux_sym_5336]) e1 aux_sym_9368 ((h_step_6302 ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := aux_sym_7858 1 m (pow_pos aux_decl_168.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have h_step_31205 : β⁻¹ ∈ aux_sym_4240 D (2 * N) M Z.a⁻¹ := ⟨aux_lem_33225 h_step_39726.1, aux_sym_2605.2 fun q => aux_lem_10189 (aux_sym_2605.1 h_step_39726.2 q) (norm_nonneg _)
    (aux_eq_lem_12667 h_step_39726.1) (aux_eq_lem_4967 h3 k.1) (aux_lem_9608 aux_decl_168 (aux_lem_33225 h_step_39726.1)) (K.aux_lem_12701 (aux_lem_17792 h3 k))⟩
  obtain ⟨i, Ψ, i0, aux_sym_7635, aux_sym_11010, aux_sym_7854⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, h_step_31205⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ h_step_54303 r _ a Z V' V P h_step_5194 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l aux_sym_6612 hb u₄ u₃ aux_sym_2424 u₁ mv
    (fun i j => by rw [mul_one]; exact (aux_sym_2926 i j).2) (a₄ M) (a₁ M) _ Ψ m aux_sym_11010 (((aux_sym_7854 _ (h_step_6302 ▸ h_step_39726.1.2.1.2 z aux_sym_9368)).1 _ h_step_31205).2 m (by
      rwa [h_step_6302, ← aux_lem_12298, aux_eq_lem_14076 h_step_39726.1, aux_lem_7875]))
  obtain ⟨β'', d1, d2⟩ := (aux_sym_7854 (aux_sym_79 β' P.y) (c1.1.2.1.2 _ aux_sym_6170.1)).2
  refine aux_sym_4865 l d1 c1 (by rw [inv_one, mul_one, aux_sym_5336]) e1 aux_sym_6170.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [aux_sym_7858 i m aux_sym_7635, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]
end aux_sym_6671.aux_sym_5162.Q
