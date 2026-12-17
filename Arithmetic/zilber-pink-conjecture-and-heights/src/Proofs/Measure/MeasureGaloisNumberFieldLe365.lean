module
public import Proofs.Measure.MeasureGaloisNumberField284
public import Proofs.Galois.GaloisNumberFieldAlgHomLe52
public import Proofs.Galois.GaloisNumberFieldAlgHomEq25
public import Proofs.Galois.GaloisNumberFieldAlgHom42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace AuxNs4346

namespace MeasureGaloisNs25

theorem aux_le_lem_7912 (hH : expNnrealDef_4 L) (hR : zmodDistExpDef L) :
    ∃ cF : ℕ, ∀ {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
      [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : AuxStruct286, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.aux_sym_5316.T → w.AuxNs3444 cF s D.g →
    ∀ (J : ∀ α, w.AuxNs3532 s (D.M α) (fun τ' => (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831)) (α : κ) (Y : aux_sym_1797 → aux_sym_8728 w.D (D.M α)), AuxNs2909 Y →
      aux_sym_6129 (w.aux_sym_8035 (J α) Y) (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) D.N₀ (w.algHomDef_175 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := aux_sym_9833.Field.AuxNs305.aux_sym_84 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ aux_sym_3147 _ aux_sym_9753 _ D hcF hk hc s hsn hsY h_step_53037 h_step_4520 J α Y h_step_21911
  have aux_sym_9572 : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.aux_sym_5686
  have h_step_16443 : s.T = D.sc.T ^ k := h_step_53037.trans D.fld_2165.2.2.2.2.1
  have h_step_24761 : D.sc.T ≤ s.T := by rw [h_step_16443]; exact le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_48542 : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, h_step_49283, _⟩, _⟩ := D.aux_sym_7415
  have h_step_10953 : 1 ≤ D.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_45884 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have aux_sym_1386 : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.fld_2973 α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_9572)
      (Real.one_le_rpow aux_sym_1386 (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨h_step_26368, aux_sym_6565, aux_sym_9582⟩ := D.tiles α
  obtain ⟨C, hC⟩ := aux_sym_1072 (D.aux_sym_8806 α) D.σ (n := s.n) D.aux_sym_8480 h_step_26368 aux_sym_6565 aux_sym_9582 (D.fld_478 α) (D.fld_1446 α)
    (by rw [hsn]; exact D.fld_350 α) s.aux_sym_1418
  have aux_sym_4395 : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.fld_739]
    refine D.exp_fld_15.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le aux_sym_4786 h_step_24761
    linarith
  have hst : ∀ τ', (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831 =
      (C.S ((D.aux_sym_8806 α).n + 1) τ').aux_sym_3831 := by
    intro τ'
    funext m μ
    unfold AuxNs38.aux_sym_3831
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.aux_sym_5963]
    rfl
  have : NeZero (D.N₀ * D.u α) := h_step_55024 D α
  let J' : w.AuxNs3532 s (D.N₀ * D.u α) (fun τ' => ((C.mono aux_sym_4395).S ((D.aux_sym_8806 α).n + 1) τ').aux_sym_3831) :=
    fun τ' => Classical.choose (aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w (J α τ') (hst τ'))
  have h_step_35993 : w.aux_sym_8035 J' Y = w.aux_sym_8035 (J α) Y := by
    unfold AuxNs1686.aux_sym_8035
    simp only [hJ']
  rw [← h_step_35993]
  refine hcf w s D.g h_step_4520 D.p₀ ?_ ?_ ((D.aux_sym_8806 α).n + 1) 1 D.σ ?_ (C.mono aux_sym_4395) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y h_step_21911
  · rw [D.fld_739]; exact D.fld_364
  · rw [D.fld_739]; exact D.fld_2985.trans h_step_24761
  · have := D.fld_350 α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.fld_739]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.fld_1685 Q hQ).2.1 (Subtype.ext h)
  · rw [D.fld_739]
    refine le_trans ?_ (D.fld_2973 α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [h_step_16443, ← pow_mul]
    exact pow_le_pow_right₀ aux_sym_9572 h_step_48542
  · rw [hsY, hsn, h_step_16443]
    have h0 := D.fld_2682
    have aux_sym_5024 : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.fld_2271.le (pow_nonneg aux_sym_4786.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (pow_nonneg aux_sym_4786.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ h_step_45884 (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h_step_48542)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.fld_2271.le (pow_nonneg aux_sym_4786.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left aux_sym_5024 hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (aux_lem_4120 D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (h_step_50170 D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (h_step_5153 D α).out
    have e : aux_sym_9753 = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.fld_713 α).trans (congrArg (· * D.v' α) (D.fld_1219 α))
    have hle : D.N₀ * D.u α ≤ aux_sym_9753 := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have aux_sym_5417 : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (aux_sym_9753 : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (aux_sym_9753 : ℝ) := mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)
      _ ≤ D.z := D.log_card_fld_2
      _ ≤ D.sc.T := D.aux_sym_7790
      _ ≤ s.T := h_step_24761


theorem aux_lem_24539 (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753)
    (hX : AuxNs2909 (fun o i => X i o)) (i : κ × Fin D.N) : AuxNs2909 (auxDef_14257 D X i) := by
  haveI := aux_lem_4120 D
  have hA : ∀ j : κ × Fin D.N, aux_sym_3147 j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.fld_1219 j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, aux_sym_9753 = aux_sym_3147 j.1 * D.v' j.1 := fun j => D.fld_713 j.1
  have ht := aux_sym_9833.Field.zmod_lem_162 (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (aux_sym_3147 := fun j : κ × Fin D.N => aux_sym_3147 j.1) hA hq hX
  have hi := (aux_iff_lem_1763.1 ht).1 i
  exact (aux_sym_3104 (E := auxDef_14257 D X i)
    (E' := fun o => auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end MeasureGaloisNs25

theorem aux_lem_18220 (hH : expNnrealDef_4 L) (hR : zmodDistExpDef L) :
    ∃ cF : ℕ, ∀ {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
      [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : AuxStruct286, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.aux_sym_5316.T → w.AuxNs3444 cF s D.g →
    ∀ (J : ∀ α, w.AuxNs3532 s (D.M α) (fun τ' => (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831)) (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753), AuxNs2909 (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      aux_sym_6129 (w.aux_sym_8035 (J i.1) (auxDef_14257 D X i)) (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) D.N₀ (w.algHomDef_175 1 (auxDef_14257 D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := MeasureGaloisNs25.aux_le_lem_7912 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ aux_sym_3147 _ aux_sym_9753 _ D hcF hk hc s hsn hsY h_step_53037 h_step_4520 J X hX i
  exact hcf D hcF hk hc s hsn hsY h_step_53037 h_step_4520 J i.1 (auxDef_14257 D X i) (MeasureGaloisNs25.aux_lem_24539 D X hX i)

end AuxNs4346
end aux_sym_9833.Field.AuxNs305
