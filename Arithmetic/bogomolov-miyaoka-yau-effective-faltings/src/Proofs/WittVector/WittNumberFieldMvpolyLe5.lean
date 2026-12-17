import Proofs.NumberField.NumberFieldPlaceMvpoly91
import Proofs.NumberField.NumberFieldMvpolyLog5
import Proofs.NumberField.NumberFieldFinrankNormEq3

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module

namespace AuxNs3911

theorem aux_le_lem_2929 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * aux_sym_5667 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_step_43330 : (q : ℝ) ≤ 2 * ((aux_sym_5667 k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ aux_sym_5667 k * θ := by
  set K : ℝ := ((aux_sym_5667 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, aux_sym_5667]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_30515 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have aux_sym_4074 : 0 ≤ s ^ 2 := sq_nonneg _
  have h_step_23956 : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right aux_sym_4074 hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_step_54337 : 0 ≤ θ := le_trans (sq_nonneg _) h_step_23956
  have aux_sym_4352 : r ^ 2 = θ := Real.sq_sqrt h_step_54337
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_step_23956
  have hr0 : 0 < r := by linarith
  have h_step_8588 : K * θ ≤ r ^ 3 := by rw [← aux_sym_4352]; nlinarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have aux_sym_5417 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log aux_sym_2439 h_step_43330
    have h_step_21439 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_step_23956 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log h_step_21439 h_step_8588
    rw [Real.log_pow] at e2
    have aux_sym_7858 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have h_step_37700 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have h_step_54092 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right h_step_54092 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← aux_sym_4352]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem aeval_eq_of_mvpoly_lem_13 {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem mvpoly_lem_236 {σ' : Type} (j : ℕ) (s : σ') :
    AuxNs5151.AuxNs2886 ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem card_of_mvpoly_finset_lem_2 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, AuxNs5151.AuxNs2886 (ρ i) (2 ^ k)) (hΛ : ∀ f, AuxNs5151.AuxNs2886 (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, AuxNs5151.AuxNs2886 (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    AuxNs5151.AuxNs2886 (mvpolyFinsetDef_4 ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((AuxNs5151.card_of_mvpoly_finset_lem_3 k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((AuxNs5151.mvpoly_lem_252 _).aux_sym_60 (AuxNs5151.mvpoly_lem_252 _)).aux_sym_60
        (mvpoly_lem_236 j _)).mono (by nlinarith)
    · exact (((AuxNs5151.mvpoly_lem_252 _).aux_sym_60 ((AuxNs5151.mvpoly_lem_252 _).aux_lem_387 _)).aux_sym_60
        ((AuxNs5151.mvpoly_lem_252 _).aux_lem_387 _)).mono (by nlinarith)
  · simp only [mvpolyFinsetDef_4]
    split_ifs with hψ
    · exact (((AuxNs5151.mvpoly_lem_252 _).aux_lem_387 _).aux_sym_60
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).aux_lem_387 _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem mvpoly_le_of_finset_lem_3 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (mvpolyFinsetDef_4 ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have h_step_26865 : ∀ s t : auxDef_3233 ι Φ Ψ, (X s * X t : MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    AuxNs5151.mvpoly_le_lem_225 s (by rw [totalDegree_X])
  have hX : ∀ s : auxDef_3233 ι Φ Ψ, (X s : MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have h_step_34167 : ∀ s : auxDef_3233 ι Φ Ψ, ((j : MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (auxDef_3233 ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (AuxNs5151.mvpoly_le_of_finset_lem k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((h_step_34167 _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_step_26865 _ _).trans (by omega)))) ((h_step_26865 _ _).trans (by omega)))
  · simp only [mvpolyFinsetDef_4]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((h_step_26865 _ _).trans (by omega))
        ((AuxNs5151.mvpoly_le_lem_225 _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem aux_le_lem_2232 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * aux_sym_5667 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ aux_sym_5667 k * θ := by
  have h_step_1917 : Q * (4 * k + 3) ≤ 100 * aux_sym_5667 k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : aux_sym_5667 k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * aux_sym_5667 k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < aux_sym_5667 k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * aux_sym_5667 k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast h_step_1917.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_54337 : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ aux_sym_5667 k := by exact_mod_cast (show 1 ≤ aux_sym_5667 k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ aux_sym_5667 k * θ := le_mul_of_one_le_left h_step_54337 hK

end AuxNs3911

set_option maxHeartbeats 1000000 in
theorem aux_lem_22781 : AuxNs3911 := by
  intro h_step_34117 h_step_41450 h_step_6888 h_step_41544 h_step_1039 E n a B hE hn ha h_step_9538
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ h_step_3048 hak hx aux_sym_4336
  by_contra hlt
  push_neg at hlt
  have aux_sym_9068 : 3 ≤ k := ha.trans hak
  have h_step_547 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := h_step_34117 F ι κ Φ Ψ n k c hn h_step_547
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, h_step_27861, h_step_26818, h_step_7969, h_step_26951, aux_sym_1515⟩ := h_step_6888 F ι κ Φ Ψ n k c H x hn aux_sym_9068 h_step_547 hx
  set k' : ℕ := aux_sym_5667 k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with aux_sym_5952
  set t : ℝ := c.θ / J with ht
  have aux_sym_1538 : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ aux_sym_1538
  have h_step_50015 : ((auxDef_13794 B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_1538 (by omega)) (by positivity)) hlt
  have h_step_31661 : (((100 * aux_sym_5667 k * (B (aux_sym_5667 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have h_step_9919 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have h_step_37396 : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * aux_sym_5667 k * (B (aux_sym_5667 k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) h_step_31661
  have h_step_54337 : 0 < c.θ := by linarith
  have h_step_35628 : 0 < J := by positivity
  have aux_sym_799 : t = 1 / k' := by rw [ht, aux_sym_5952]; field_simp
  have aux_sym_9449 : 0 ≤ t := by rw [aux_sym_799]; positivity
  let τ : auxDef_3233 ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → auxDef_3233 ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let aux_sym_5312 : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set aux_sym_8984 : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have h_step_48183 := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_3630 F
  have h_step_4305 : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_step_54209 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have h_step_14487 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_step_45329 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_37289 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_2871 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have h_step_4429 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [h_step_14487]; push_cast; ring
  have h_step_49420 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have h_step_2881 : c.θ ≤ J := by rw [aux_sym_5952]; exact le_mul_of_one_le_left h_step_54337.le h_step_9919
  have h_step_34513 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have aux_sym_5406 : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ h_step_54337.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left h_step_2871 (by positivity)
  have hp0 := aux_sym_5406 0
  have hp1 := aux_sym_5406 1
  have hp2 := aux_sym_5406 2
  have hp3 := aux_sym_5406 3
  norm_num at hp0 hp1 hp2 hp3
  have aux_sym_6822 : numberFieldFinrankLogDef_47 n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have h_step_32069 : Fintype.card (auxDef_3233 ι Φ Ψ) ≤ 7 * a := by
    simp only [auxDef_3233, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [h_step_3048]
  have h_step_7409 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [h_step_3048]
  have h_step_23733 : B k' ≤ auxDef_13794 B k := by
    unfold auxDef_13794
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h_step_29197 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 h_step_23733
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (auxDef_13794 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := h_step_2881
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → numberFieldFinrankLogDef_47 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 h_step_54337.le; linarith
    · rw [aux_sym_799, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have h_step_35355 : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → numberFieldFinrankLogDef_47 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [h_step_4429]; linarith
  have h_step_41619 : (k' : ℝ) / 4 * t = 1 / 4 := by rw [aux_sym_799]; field_simp
  have hτ : ∀ l, numberFieldFinrankLogDef_47 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have h_step_24143 : numberFieldFinrankLogDef_47 n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [h_step_4429]; linarith) le_rfl
      rwa [h_step_41619] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact h_step_35355 (c.w l) h1 (by omega)
    · show numberFieldFinrankLogDef_47 n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using h_step_35355 1 le_rfl (by omega)
      · exact h_step_24143
    · exact h_step_24143
    · cases b
      · have h_step_42583 := h_step_4305 f
        exact h_step_35355 (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact h_step_24143
    · show numberFieldFinrankLogDef_47 n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using h_step_35355 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [h_step_4429]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact h_step_24143
    · have h_step_42583 := h_step_4305 f
      exact h_step_35355 (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have aux_sym_8036 := H.ne
  have h_step_34085 : aux_sym_8984 ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_8036.2.2.1 aux_sym_8036.2.2.2) aux_sym_8036.2.1) ha₁) hM₁) hβ
  have h_step_47490 : ∀ y : 𝓞 F, y ≠ 0 → aux_sym_4393 y ≤ aux_sym_2211 y := fun y hy => (h_step_48183 y y hy hy).2.1
  have h_step_50858 : aux_sym_4393 H.U ≤ 14 * k ^ 3 * c.θ := (h_step_47490 _ aux_sym_8036.2.1).trans H.small.2.2.2.1
  have h_step_53455 : aux_sym_4393 a₁ ≤ 2 * c.θ := (h_step_47490 _ ha₁).trans h_step_26818
  have h_step_25017 : ∀ aux_sym_4775 < 2, g aux_sym_4775 ≤ k' ∧ aux_sym_5312 aux_sym_4775 ∣ aux_sym_8984 ∧ aux_sym_4393 (aux_sym_5312 aux_sym_4775) ≤ J / 4 ∧ 0 ≤ γ aux_sym_4775 ∧
      γ aux_sym_4775 + 1 / k' ≤ g aux_sym_4775 * (aux_sym_4393 (aux_sym_5312 aux_sym_4775) / J) := by
    intro aux_sym_4775 h_step_34372
    have h_step_28526 : J = k' * c.θ := aux_sym_5952
    have h_step_28776 : (1 : ℝ) / k' = c.θ / J := by rw [h_step_28526]; field_simp
    interval_cases aux_sym_4775
    · simp only [g, aux_sym_5312, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_step_28526, h_step_4429]; linarith
      · have hp := H.place.2
        rw [← aux_sym_799, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ h_step_35628.le
        push_cast at hp ⊢; linarith
    · simp only [g, aux_sym_5312, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_step_28526, h_step_4429]; linarith
      · rw [h_step_28776, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (aux_sym_4393 a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * aux_sym_4393 a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ h_step_35628.le
        push_cast
        have := mul_le_mul_of_nonneg_left h_step_27861 (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have h_step_51913 : aux_sym_4393 aux_sym_8984 ≤ k' * J := by
    have e1 := (h_step_48183 _ _ aux_sym_8036.2.2.1 aux_sym_8036.2.2.2).2.2.1
    have n1 := mul_ne_zero aux_sym_8036.2.2.1 aux_sym_8036.2.2.2
    have e2 := (h_step_48183 _ _ n1 aux_sym_8036.2.1).2.2.1
    have aux_sym_6544 := mul_ne_zero n1 aux_sym_8036.2.1
    have aux_sym_7858 := (h_step_48183 _ _ aux_sym_6544 ha₁).2.2.1
    have aux_sym_1186 := mul_ne_zero aux_sym_6544 ha₁
    have aux_sym_755 := (h_step_48183 _ _ aux_sym_1186 hM₁).2.2.1
    have aux_sym_9071 := mul_ne_zero aux_sym_1186 hM₁
    have aux_sym_6595 := (h_step_48183 _ _ aux_sym_9071 hβ).2.2.1
    have aux_sym_8407 := (h_step_47490 _ aux_sym_8036.2.2.1).trans H.small.2.2.1
    have aux_sym_6691 := H.small.2.2.2.2
    have aux_sym_9087 := (h_step_47490 _ hM₁).trans h_step_7969
    have aux_sym_7089 := (h_step_47490 _ hβ).trans h_step_26951
    rw [hMb, aux_sym_6595, aux_sym_755, aux_sym_7858, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [aux_sym_5952, h_step_4429]
    rw [this]
    have hsum : aux_sym_4393 H.M + aux_sym_4393 Θ + aux_sym_4393 H.U + aux_sym_4393 a₁ + aux_sym_4393 M₁ + aux_sym_4393 β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have h_step_51736 : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left h_step_51736 (by linarith)
  have h_step_31614 := h_step_9538 F (auxDef_3233 ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J h_step_32069 h_step_7409 (by omega)
    (by omega) h_step_29197
  obtain ⟨q, hq, h_step_43330, hq'⟩ := h_step_31614 pl aux_sym_5312 g τ γ aux_sym_8984 (by linarith) hτ h_step_25017 h_step_34085 h_step_51913
  obtain ⟨hlq, h_step_32239⟩ := AuxNs5151.log_le_lem_570 k (B (aux_sym_5667 k)) c.θ aux_sym_9068 h_step_31661 q hq.two_le h_step_43330
  have h_step_49658 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have h_step_528 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_step_54337.le h_step_49658.le)
    rw [← hi] at this
    exact (le_div_iff₀ h_step_49658).1 this
  have h_step_24244 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ h_step_49658).1 this.le)
  have aux_sym_8999 : 0 < i := Nat.floor_pos.2 ((one_le_div h_step_49658).2 hlq)
  obtain ⟨Y, e, h_step_55096, h_step_711, ⟨h_step_9368, h_step_29685⟩, h_step_16517, ⟨h_step_46113, h_step_15935⟩, ⟨h_step_54549, h_step_31669⟩, h_step_18630, h_step_43639, h_step_37043⟩ :=
    aux_sym_1515 q i hq.two_le h_step_528 h_step_24244 aux_sym_8999
  have aux_sym_2202 : ∀ l, auxDef_11231 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (aux_sym_2211 (Y l) - e l * Real.log q) ≤ J := by
    have h_step_1806 := AuxNs3911.aux_le_lem_2929 k (B k') c.θ (1 + Real.log (finrank ℚ F)) aux_sym_9068 aux_sym_1538 h_step_50015 q hq.two_le h_step_43330
    have h_step_43288 : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (h_step_43639 l).2.1
      have h_step_41920 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [aux_sym_5952, h_step_4429]; linarith
    have h_step_37774 : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_528 (by positivity)
    intro l
    obtain ⟨hf, h_step_16731, hlh⟩ := h_step_43639 l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact h_step_37774 (c.w l) _ (h_step_55096 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using h_step_37774 1 _ (by rw [h_step_29685, one_mul])
        · exact h_step_43288 _
      · exact h_step_43288 _
      · cases b
        · exact h_step_37774 _ _ (h_step_16517 f ψ)
        · exact h_step_43288 _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using h_step_37774 1 _ (by rw [h_step_15935, one_mul])
        · subst h3
          rw [h_step_31669]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact h_step_43288 _
      · exact h_step_37774 _ _ (h_step_18630 f).2
    · calc ((B k' : ℕ) : ℝ) * (aux_sym_2211 (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := h_step_1806
  have h_step_26619 : ∀ r, AuxNs296 k' (B k') J (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have h_step_43467 : ∀ i, AuxNs5151.AuxNs2886 (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have h_step_36391 : ∀ f, AuxNs5151.AuxNs2886 (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have h_step_5761 : ∀ f, ∀ ψ ∈ c.use f, AuxNs5151.AuxNs2886 (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(AuxNs3911.mvpoly_le_of_finset_lem_3 k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := AuxNs3911.card_of_mvpoly_finset_lem_2 k j _ _ _ _ x h_step_43467 h_step_36391 h_step_5761 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have aux_sym_2101 := AuxNs5151.log_le_lem_758 (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left aux_sym_2101 (Nat.cast_nonneg _)) ?_
    apply AuxNs3911.aux_le_lem_2232 k (B k') c.θ (1 + Real.log (finrank ℚ F)) aux_sym_9068 aux_sym_1538 h_step_50015
    have aux_sym_6653 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (AuxNs5151.log_le_lem_220 k aux_sym_9068)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast h_step_547
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have h_step_21241 : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h_step_21241
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have h_step_17229 := Real.log_nonneg aux_sym_6653
      push_cast at h_step_21241
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, h_step_32357, hkp, h_step_12634⟩ := hq' Y e (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j) aux_sym_2202
    (fun r => ⟨h_step_26619 r, h_step_37043 r⟩) (fun aux_sym_4775 h_step_34372 => by interval_cases aux_sym_4775 <;> simp [pl, aux_sym_5312, h_step_711, h_step_46113])
  obtain ⟨aux_sym_2212, h_step_42409⟩ : ∃ aux_sym_2212 : AuxNs265 p, (q : AuxNs265 p) * aux_sym_2212 = 1 := by
    have aux_sym_8036 : ((q : ℕ) : aux_sym_1256.aux_sym_7932 p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : AuxNs265 p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) q
      rw [show (q : AuxNs265 p).coeff 0 = WittVector.constantCoeff (q : AuxNs265 p) from rfl, this]
      exact aux_sym_8036)
    exact hu.exists_right_inv
  let z' : auxDef_3233 ι Φ Ψ → AuxNs265 p := fun l => aux_sym_2212 ^ e l * σ (Y l)
  have hz' : ∀ l, (q : AuxNs265 p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, h_step_42409, one_pow, one_mul]
  have hK := h_step_12634 z' hz'
  obtain ⟨h, δ, aux_sym_8602, hhom, hδ, hmem⟩ := aux_sym_4336 p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : aux_sym_5667 k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : aux_sym_5667 k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨h_step_12600, h_step_28429⟩ := h_step_41544 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' aux_sym_9449
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := h_step_4305 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) aux_sym_9449)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := h_step_4305 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) aux_sym_9449)
    hmem
  let aux_sym_3541 : Fin 6 → auxDef_3233 ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := h_step_1039 p n k (2 * k + 2) k' (60 * k ^ 4) j δ (auxDef_3233 ι Φ Ψ) _ aux_sym_3541 (.inr (.inl false)) (.inr (.inl true))
    (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn aux_sym_8602 hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : aux_sym_5667 k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, aux_sym_3541]) (by simp [g]) h_step_12600 (by
      apply le_of_eq
      simp [τ, γ, aux_sym_3541]
      ring) h_step_28429
  have h0 := hK _ h2
  rw [(h_step_41450 p n k' (auxDef_3233 ι Φ Ψ) _ (mvpolyFinsetDef_4 c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (aux_sym_3541 2) ^ k * X (aux_sym_3541 5) ^ (60 * k ^ 4 + k))) := by
    have h_step_24183 : IsUnit aux_sym_2212 := ⟨⟨aux_sym_2212, q, by rw [mul_comm]; exact h_step_42409, h_step_42409⟩, rfl⟩
    have h_step_56198 := h_step_32357
    simp only [hMb, map_mul] at h_step_56198
    have uβ := isUnit_of_mul_isUnit_right h_step_56198
    have r1 := isUnit_of_mul_isUnit_left h_step_56198
    have h_step_943 := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have aux_sym_692 := isUnit_of_mul_isUnit_right r2
    have aux_sym_1252 := isUnit_of_mul_isUnit_left r2
    have aux_sym_8663 := isUnit_of_mul_isUnit_left aux_sym_1252
    have aux_sym_3999 := isUnit_of_mul_isUnit_left aux_sym_8663
    have h_step_29444 := isUnit_of_mul_isUnit_right aux_sym_8663
    have h_step_12338 : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        aux_sym_2212 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (aux_sym_2212 ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (h_step_55096 l).1, (h_step_55096 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, AuxNs3911.aeval_eq_of_mvpoly_lem_13 σ (c.lead f).1.2.2.1]
      simp only [z', (h_step_18630 f).1, (h_step_18630 f).2, map_mul]
      have h_step_42583 := h_step_4305 f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul aux_sym_2212 i]
      ring
    have h_step_54887 : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (aux_sym_2212 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, h_step_12338]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, h_step_54887]
    refine ((IsUnit.mul ?_ (h_step_24183.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (h_step_24183.pow _).mul (by rw [h_step_9368]; exact aux_sym_3999)
    · rw [map_mul]; exact uβ.mul h_step_29444
    · exact ((h_step_24183.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [h_step_46113]; exact aux_sym_692)).pow _
    · exact ((h_step_24183.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [h_step_54549]; exact h_step_943)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p))).ne_zero
  exact pow_ne_zero _ hc h0

end aux_sym_5167.Flat
