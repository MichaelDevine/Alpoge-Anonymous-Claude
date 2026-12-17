module

public import Proofs.Norm.NormFinsetCard2
import Proofs.Finset.FinsetCardSum12
import Proofs.Finset.FinsetCardOption7

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2204
variable {H D : Type} [Fintype H] [Fintype D]

lemma card_le_lem_419 (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | auxDef_290 port p b = u} ≤ card H := by
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [auxDef_290] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [auxDef_290] at hp hq; grind)) h

lemma card_sum_le_lem_44 {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma aux_le_lem_10313 (cF aux_sym_9789 m K : ℕ) : cF * ((aux_sym_9789 + 11) * (m * (K + 1)) + 1) + (aux_sym_9789 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((aux_sym_9789 + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma aux_le_lem_1951 (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end AuxNs2204
open AuxNs2204

theorem aux_decl_866 {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : aux_sym_995 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : AuxNs6218) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.AuxNs149 → 𝒜.k < 𝒜.km → aux_sym_7051 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → aux_sym_7322 𝒜 c nR N (aux_sym_9551 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.aux_decl_53 c' ≤ 𝒜.nb →
    ∃ (pm : aux_sym_6662 G₁ G → H → Equiv.Perm X') (h_step_12400 : aux_sym_6662 G₁ G → Equiv.Perm H) (h_step_17131 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      aux_sym_7322 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (aux_sym_9551 fun k => aux_sym_3752 ε (pm k) (h_step_12400 k)) (c' * (K + 1)) h_step_17131 ∧
      card G₁ * card G * h_step_17131 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := aux_sym_8509 hR (card_le_lem_419 port)
  choose aux_sym_8801 be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨aux_sym_9789, h_step_34580, hep⟩ := aux_sym_2768 fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) aux_sym_9789
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨aux_sym_10039, h_step_29166⟩ : ∃ aux_sym_10039, aux_sym_10039 = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + aux_sym_9789 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * aux_sym_9789 * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((aux_sym_9789 + 11) * m + 1) + aux_sym_10039 + aux_sym_9789 + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * aux_sym_9789) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, aux_sym_5829, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have aux_sym_799 : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((aux_sym_9789 + 11) * K₁ + 1) + (aux_sym_9789 * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ aux_le_lem_10313 ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((aux_sym_9789 + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, aux_sym_8606 𝒜.σ₁ aux_sym_5829 ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => aux_decl_269 (h5 ω hω) hB
  have aux_sym_8407 : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (auxDef_412 π' ε v o p) ω
  have aux_sym_6691 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (aux_sym_3233 (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have aux_sym_5404 : ∀ ω, aux_sym_8606 𝒜.σ₁ aux_sym_5829 ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, sum_eq_lem_855 π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have aux_sym_9003 : ∀ k o, aux_sym_3631 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ aux_sym_3631.aux_decl_151 fun f => h3 k _
  have aux_sym_6212 : ∀ o, aux_sym_3631 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ aux_sym_3631.aux_decl_151 fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := card_sum_lt_lem_4 port hL aux_sym_9003 (fun k o ω => by have := aux_sym_8407 k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, aux_sym_4323, aux_sym_1945, s2⟩ := card_exists_of_sum_lem hP ε aux_sym_6212 (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ aux_sym_799)).trans hz.le))
    (fun o ω => by have := aux_sym_6691 o ω; omega) aux_sym_5404 s1
  obtain ⟨R', h_step_51148, _, _, aux_sym_10838, V', ι, μ₃, M, cm, hR', hV', hG, h_step_32750, hM, hM2, aux_sym_7098⟩ :=
    hep 𝒜 X X' R Λ₂ ε aux_sym_5829 V _ (fun o ω => aux_sym_8801 (al o ω)) aux_sym_1945 _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((aux_sym_6212 o).map aux_sym_8801).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (aux_sym_6691 o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ aux_sym_799)) (aux_le_lem_9505 (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (aux_sym_5404 ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨h_step_27002, hbe⟩ : ∃ h_step_27002 : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    h_step_27002 = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have aux_sym_9087 : ∀ o ω p, h_step_27002 o ω p ≤ aux_sym_9789 * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' h_step_51148 π' ε aux_sym_10838 V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) h_step_27002
    (fun u s => s.1.2.elim (fun i => μ₃ (aux_sym_4323 u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((aux_sym_9789 + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * aux_sym_9789 * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (aux_sym_9789 * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((aux_sym_9003 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (aux_sym_7098.congr fun ω a => ?_)
    (fun k o ω => (aux_sym_8407 ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (aux_sym_9087 ..).trans (Nat.mul_le_mul (by omega) (aux_sym_6691 ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, h_step_12400, aux_sym_6094, key⟩ := key
    refine ⟨pm, h_step_12400, _, aux_sym_6094, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : aux_sym_10039 ≤ t) (Nat.le_add_right ..))) _
      exact h_step_29166 ▸ aux_le_lem_1951 ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have aux_sym_5336 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have aux_sym_5555 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * aux_sym_9789) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at aux_sym_5336 aux_sym_5555 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((aux_sym_6212 o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ h_step_32750 o
  · simp only [hbe, aux_sym_10366.AuxStruct114, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, auxDef_5585]
  · have aux_sym_5336 := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at aux_sym_5336
    have aux_sym_5555 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * aux_sym_9789) (aux_sym_5404 _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (aux_sym_5336.trans (Nat.le_add_right ..)) (le_trans ?_ aux_sym_5555)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => aux_sym_9087 o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have aux_sym_5270 : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have aux_sym_5336 : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have aux_sym_5555 := card_sum_le_lem_44 (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ sum_eq_lem_855 π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have aux_sym_3657 := (Nat.cast_le (α := ℝ)).2 (add_le_add aux_sym_5336 (aux_sym_5555.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine aux_sym_3657.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left aux_sym_5270 (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end aux_sym_4249.AuxNs385.AuxNs429
