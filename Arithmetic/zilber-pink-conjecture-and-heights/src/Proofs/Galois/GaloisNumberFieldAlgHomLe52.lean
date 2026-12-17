module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Galois.GaloisNumberFieldAlgHom34
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Measure.MeasureNumberFieldZmod4
public import Proofs.Galois.GaloisNumberFieldAlgHomLe57
public import Proofs.Galois.GaloisNumberFieldAlgHomLe55
public import Proofs.Galois.GaloisNumberFieldIdealLe8
public import Proofs.Galois.GaloisNumberFieldIdealLe9
public import Proofs.Galois.GaloisNumberFieldAlgHomLe62
public import Proofs.Galois.GaloisNumberFieldAlgHomLe61
public import Proofs.Galois.GaloisNumberFieldAlgHom33
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Measure.MeasurableMeasureExp18
public import Proofs.NumberField.NumberFieldZmodFinset

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_84 (hH : expNnrealDef_4 L) (hR : zmodDistExpDef L) : ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503),
    w.AuxNs3444 c sc g →
    ∀ (p₀ : aux_sym_360 L), ((p₀.1.P : ℕ) ∈ aux_sym_9833.primeDef_167 L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : AuxNs423 g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.AuxNs3532 sc (N₀ * u) fun τ' => (C.S R τ').aux_sym_3831) (X : aux_sym_1797 → aux_sym_8728 w.D (N₀ * u)),
      AuxNs2909 X →
      aux_sym_6129 (w.aux_sym_8035 J X) (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨aux_sym_10311, h_step_42221⟩ := aux_sym_9833.Field.AuxNs6046.log_le_lem_582 hR
  obtain ⟨cS, hS⟩ := aux_le_lem_4564 hH aux_sym_10311
  refine ⟨max cS 8, ?_⟩
  intro w sc g h_step_4520 p₀ hp₀ h_step_26731 R τ₀ τ₁ h_step_11261 C N₀ u hN₀ hcop hu hM aux_sym_5417 _ J X hX
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    h_step_4520.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have aux_sym_5406 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have h_step_47965 : (100 : ℝ) ≤ (u : ℝ) := by
    have h_step_21241 : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ aux_sym_9572 (by omega)
    nlinarith
  have h_step_49735 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have h_step_52394 : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have h_step_14570 : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_step_52394
  have h_step_45764 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.aux_decl_33 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [h_step_45764]
    exact le_trans (le_mul_of_one_le_right (by positivity) h_step_14570) aux_sym_5417
  have aux_sym_5944 : Loc fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => zmodDef_268 (w.aux_decl_33 1) N₀ (aux_sym_1850 (w.aux_decl_33 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have h_step_33088 : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) aux_sym_5417
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (aux_sym_8728 w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_step_33088
  rcases Nat.eq_zero_or_pos R with h_step_12408 | h_step_8789
  · subst h_step_12408
    have hz : ∀ τ', (C.S 0 τ').aux_sym_3831 = 0 := by
      intro τ'
      funext m μ
      simp [AuxNs38.aux_sym_3831, C.aux_sym_6420]
    exact GaloisNumberFieldNs129.le_of_alg_hom_log_lem_2 w J hz hX _ aux_sym_5944 hcard he hd
  · have h_step_25339 : w.AuxNs3444 cS sc g := AuxNs1686.AuxNs3444.mono w (le_max_left _ _) h_step_4520
    have h_step_35209 : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_9572 (le_max_left _ _)) (by positivity)) hu
    have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_4520.2.1.2.2.1
    have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
    have h_step_33655 : 0 ≤ sc.Y := by linarith [(aux_sym_9833.AuxStruct286.aux_le_lem_7825 sc).1]
    have aux_sym_3059 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_step_33655 _)) hM
    obtain ⟨sc', G, h_step_49339, G₀, e₀, ε₀, κ, aux_sym_6957, aux_sym_5531, h_step_17833, hq, aux_sym_7333, h_step_53173, hA, hT', hN1, hN2, hβ, aux_sym_7719, h_step_18868, hκ,
      h_step_27575, h_step_54516, hω, hn, hlo, hY, h_step_23329, hee, h_step_35702, h_step_35642, aux_sym_903, hnorm, h_step_29915, J', hJ'⟩ :=
      hS w sc g h_step_25339 p₀ hp₀ h_step_26731 R τ₀ τ₁ h_step_11261 h_step_8789 C N₀ u hN₀ hcop h_step_35209 aux_sym_3059 aux_sym_5417
    have aux_sym_4395 : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le aux_sym_4786 h_step_23329
      linarith
    let C' : AuxNs423 g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        aux_sym_5963 := C.aux_sym_5963
        aux_sym_1246 := by rw [hn]; exact C.aux_sym_1246
        aux_sym_6420 := C.aux_sym_6420
        aux_sym_6851 := by rw [h_step_49339]; exact fun r hr => (C.aux_sym_6851 r hr).trans aux_sym_4395
        aux_sym_2959 := by rw [h_step_49339]; exact C.aux_sym_2959
        fld_2627 := by rw [h_step_49339]; exact C.fld_2627 }
    have h_step_35309 : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have h_step_44784 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_52482 : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have h_step_2446 : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log h_step_44784 (by exact_mod_cast aux_sym_7333)) (by positivity)) aux_sym_5417
    have h_step_34892 := G.aux_eq_lem_1288 (Nat.zero_le G.n)
    have h_step_54353 : AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o) := G.aux_lem_26744 (Nat.zero_le G.n)
    have h_step_1054 : Loc fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o) := by
      obtain ⟨I, hI⟩ := h_step_54353.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (aux_sym_1850 (w.aux_decl_33 1)) (hI h)
      have hx := congrFun h_step_34892 x
      have hy := congrFun h_step_34892 y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 x) = zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 y)
      rw [e]
    have h_step_53590 : H (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o)) ≤ sc.T := (aux_sym_9833.log_card_le_lem_38 h_step_1054).trans hcard
    have h_step_47541 : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
          ((aux_sym_5531 (G.n - k) k τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M k) (G.aux_sym_7269 k o)) :=
      fun k _ hk τ' => h_step_29915 _ _ h_step_1054 h_step_53590 _ _ _ _ (G.aux_lem_26744 hk.le)
    have h_step_31185 := h_step_42221 w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ h_step_17833 hT' hN1 hN2 hβ aux_sym_7719 (h_step_49339 ▸ h_step_8789) h_step_2446 aux_sym_6957 aux_sym_5531 hnorm
      N₀ h_step_35309 h_step_33088 hA κ h_step_18868 hκ h_step_47541
    have h_step_42496 : 0 ≤ sc'.τ := sc'.aux_sym_3445.le
    have h_step_9610 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      aux_sym_903.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast aux_sym_7333) h_step_42496)
    choose J₁ hJ₁ using fun τ' => AuxNs1686.AuxNs3805.aux_decl_337 w (J τ') hω hn hlo hY h_step_23329 hee h_step_35702 h_step_35642 h_step_9610
    obtain ⟨X', hX', hpr⟩ := card_le_lem_47 (w.aux_decl_33 1) aux_sym_7333 X hX
    have hρ : aux_sym_297 (fun o => w.algHomDef_175 1 X o ≠ w.algHomDef_175 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ h_step_52482).2 h_step_53173)
    have hc : w.aux_sym_9065 ≤ sc'.T := by
      have h_step_42554 := h_step_4520.2.2.2
      rcases le_or_gt w.aux_sym_9065 1 with h | h
      · linarith
      · have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have aux_sym_6778 := card_le_of_alg_hom_log_lem w J₁ J' hc aux_sym_7333 hX hX' hρ le_rfl (fun t => zmodDef_268 (w.aux_decl_33 1) N₀ t)
      (hcard.trans h_step_23329)
    have aux_sym_4717 := GaloisNumberFieldNs34.eq_of_alg_hom_nnreal_lem_5 w J' hX' h_step_54353 (fun x => zmodDef_268 (w.aux_decl_33 1) N₀ (aux_sym_1850 (w.aux_decl_33 1) x))
    have hF0 : aux_sym_9505 w.W ((fun x => zmodDef_268 (w.aux_decl_33 1) N₀ (aux_sym_1850 (w.aux_decl_33 1) x)) ∘ fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) =
        aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o) := by
      congr 1
      funext o
      have hx := congrFun h_step_34892 o
      beta_reduce at hx
      show zmodDef_268 (w.aux_decl_33 1) N₀ (aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o))) = _
      rw [hx]
    have h_step_24254 : w.aux_sym_8035 J' (fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) =
        aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o) := by
      unfold AuxNs1686.aux_sym_8035
      simp only [hJ']
    have hm1 : w.aux_sym_8035 J₁ X = w.aux_sym_8035 J X := by
      unfold AuxNs1686.aux_sym_8035
      simp only [hJ₁]
    have h1 : aux_sym_6129 (w.aux_sym_8035 J' X') (aux_sym_9505 w.W ((fun t => zmodDef_268 (w.aux_decl_33 1) N₀ t) ∘ w.algHomDef_175 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : aux_sym_6129 (w.aux_sym_8035 J' X') (aux_sym_9505 w.W ((fun t => zmodDef_268 (w.aux_decl_33 1) N₀ t) ∘ w.algHomDef_175 1 X')) =
          aux_sym_6129 (w.aux_sym_8035 J' X') (aux_sym_9505 w.W ((fun x => zmodDef_268 (w.aux_decl_33 1) N₀ (aux_sym_1850 (w.aux_decl_33 1) x)) ∘ X')) := rfl
      rw [e1, aux_sym_4717, hF0, h_step_24254, aux_sym_876]
      exact h_step_31185
    have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← h_step_45764]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.aux_sym_1729.le (Real.sqrt_nonneg _)
      have h_step_31637 : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [aux_sym_1538]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right h_step_31637 hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := h_step_27575
    have h_step_14050 : 100 * sc.e * sc.T ≤ 1 := by
      have h_step_21241 : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := h_step_49552.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.aux_sym_1729.le aux_sym_4786.le)
      linarith only [h_step_21241, this]
    have h_step_20843 : 100 * sc'.e * sc'.T ≤ 1 := by
      have h_step_51409 : (100 : ℝ) ≤ sc'.T := sc'.aux_sym_5686
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right aux_sym_7719 (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left h_step_51409 (mul_nonneg sc'.aux_sym_1729.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := GaloisNumberFieldNs34.alg_hom_card_le_of_nnreal_lem w J hX
    have hn2 := GaloisNumberFieldNs34.alg_hom_card_le_of_nnreal_lem_2 w J J' hX hX' hn h_step_14050 h_step_20843
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [aux_sym_9572] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq aux_sym_4786.le)
    have h_step_18057 : aux_sym_2804 (w.aux_sym_8035 J₁ X) + aux_sym_2804 (w.aux_sym_8035 J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) aux_sym_4786.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) aux_sym_4786.le
      linarith only [hn1, hn2, a1, a2]
    have hf : aux_sym_9833.aux_sym_2300 (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact GaloisNumberFieldNs34.aux_le_lem_4853 h_step_49552 (by positivity) (by linarith)
    have h3 : 2 * aux_sym_9833.aux_sym_2300 (sc'.τ / 4) sc'.T * (aux_sym_2804 (w.aux_sym_8035 J₁ X) + aux_sym_2804 (w.aux_sym_8035 J' X')) ≤ 1 / (4 * sc.T) := by
      have aux_sym_706 : 0 ≤ aux_sym_9833.aux_sym_2300 (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ aux_sym_2804 (w.aux_sym_8035 J₁ X) + aux_sym_2804 (w.aux_sym_8035 J' X') := add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)
      have aux_sym_8407 : 2 * aux_sym_9833.aux_sym_2300 (sc'.τ / 4) sc'.T * (aux_sym_2804 (w.aux_sym_8035 J₁ X) + aux_sym_2804 (w.aux_sym_8035 J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) h_step_18057 hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ aux_sym_9572 (by norm_num : 7 ≠ 0)]
      have aux_sym_6691 : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos aux_sym_4786 3).le
        linarith only [this]
      exact aux_sym_8407.trans aux_sym_6691
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have h_step_2570 : aux_sym_6129 (w.aux_sym_8035 J₁ X) (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (w.algHomDef_175 1 X o)) ≤
        aux_sym_6129 (w.aux_sym_8035 J' X') (aux_sym_9505 w.W ((fun t => zmodDef_268 (w.aux_decl_33 1) N₀ t) ∘ w.algHomDef_175 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * aux_sym_9833.aux_sym_2300 (sc'.τ / 4) sc'.T * (aux_sym_2804 (w.aux_sym_8035 J₁ X) + aux_sym_2804 (w.aux_sym_8035 J' X')) := aux_sym_6778
    linarith

end aux_sym_9833.Field.AuxNs305
