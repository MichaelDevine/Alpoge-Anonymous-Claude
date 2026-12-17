module
public import Proofs.Computability.ComputableLe6
public import Proofs.NumberField.NumberFieldPlaceMvpolyLt
public import Proofs.Polynomial.PolyRingHomCardLe
public import Proofs.Polynomial.PolyTraceRingHomEq
public import Proofs.Polynomial.PolyTraceCardLe
public import Proofs.Polynomial.PolyTraceLe
public import Proofs.Polynomial.PolyTraceRingHom3
public import Proofs.Polynomial.PolyTraceRingHom2
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule10
public import Proofs.IntermediateField.IntermediateFieldPolyPrime

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.aux_sym_349 (aux_sym_7133)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : AuxNs1294} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem AuxNs1784.lt_of_place_finrank_lem (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (aux_sym_5952 : 1 ≤ J)
    (hs : s.AuxNs5898 b) (hφ : Nat.card φ ≤ b) {c : AuxNs6733 s φ} (hc : c.AuxNs5898 b) {t : AuxNs1784 s φ F}
    (ht : t.AuxNs5487 c) (aux_sym_8921 : t.AuxNs5898 (auxDef_12916 F) b)
    (h_step_32090 : ∀ f, ∀ z ∈ t.aux_sym_69 c f, (auxDef_6454 F J).size z ≤ b) (h_step_5457 : ∀ f, (auxDef_6454 F J).size (t.aux_sym_199 c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : aux_sym_7133 F ≤ J / aux_sym_1727^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.aux_sym_69 c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.aux_sym_69 c (u v), v z ≤ Real.exp (J / aux_sym_1727^[3] Γ b)) :
    numberFieldPlaceLogDef_2 (t.aux_sym_199 c) u w < J / b := by
  have hG : aux_sym_8606 Γ := hΓ.1
  have h_step_40805 : (aux_sym_1727 Γ b : ℝ) ≤ (aux_sym_1727^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.aux_le_lem_8421 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < aux_sym_1727 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.aux_sym_1727.aux_sym_117 b))
  have h_step_29992 : J / (aux_sym_1727^[3] Γ b : ℕ) ≤ J / aux_sym_1727 Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_step_40805
  obtain ⟨W, hW, hreach⟩ := aux_sym_8921.aux_lem_4385 hG (i := 0) hs hφ
  refine lt_of_place_finrank_lem_2 hΓ (i := 100) hb (hG.aux_sym_224 100 hd) aux_sym_5952 (hG.aux_sym_224 100 hφ)
    (hW.trans (by exact_mod_cast hG.aux_sym_3857 (by norm_num) le_rfl))
    (fun f => (aux_sym_8921.aux_le_lem_8657 hG (i := 0) hs c f).trans (by exact_mod_cast hG.aux_sym_3857 (by norm_num) le_rfl))
    (fun f z hz => hG.aux_sym_224 100 (h_step_32090 f z hz)) (fun f => hG.aux_sym_224 100 (h_step_5457 f))
    (fun f => (ht.aux_lem_31943 f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_step_29992) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_step_29992)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have h_step_43402 : t₀.AuxNs5898 ν (Γ^[5] b) := ht₀.mono (hG.aux_sym_3857 (by omega) le_rfl)
  have h_step_5245 : s.AuxNs5898 (Γ^[5] b) := hs.mono (hG.aux_sym_224 5 le_rfl)
  have h_step_26086 : c.AuxNs5898 (Γ^[5] b) := hc.mono (hG.aux_sym_224 5 le_rfl)
  refine ⟨t₀.aux_sym_69 c, t₀.aux_sym_199 c, fun f => by rw [← heq, AuxNs1784.eq_of_ring_hom_lem_28],
    fun f => by rw [← heq, AuxNs1784.eq_of_ring_hom_lem_431], fun f z hz => hG.up (h_step_43402.aux_le_lem_4417 hG c f z hz) (by omega),
    fun f => hG.up (h_step_43402.aux_le_lem_9002 hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_step_35614 : (t₀.ringHomDef_94 π).AuxNs5487 c :=
    AuxNs3129.aux_lem_20283 hG (i := 5) (hK.aux_decl_44 hG (by omega)) h_step_5245 h_step_26086 h_step_43402 (heq ▸ ht)
  have h_step_39156 := (h_step_35614.aux_lem_27962 hG (i := 5) h_step_5245 h_step_26086 (h_step_43402.of_ring_hom_lem_30 π)).mono
    (hG.aux_sym_3857 (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.ringHomDef_94 π).aux_sym_69 c = fun f => π '' t₀.aux_sym_69 c f := funext fun f => by rw [AuxNs1784.eq_of_ring_hom_lem_28]
  have e₂ : (t₀.ringHomDef_94 π).aux_sym_199 c = fun f => π (t₀.aux_sym_199 c f) := funext fun f => by rw [AuxNs1784.eq_of_ring_hom_lem_431]
  rwa [e₁, e₂] at h_step_39156

theorem AuxNs4206.lt_of_place_finrank_lem (hΓ : numberFieldPlaceMvpolyDef_21 Γ) (hT : AuxStruct81) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (aux_sym_5952 : 1 ≤ J) (hs : s.AuxNs5898 b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : AuxNs4972 s ψ φ} (hc : c.AuxNs5898 b)
    {t : AuxNs4206 s ψ φ F} (ht : t.AuxNs5487 c) (aux_sym_8921 : t.AuxNs5898 (auxDef_12916 F) b)
    (h_step_32090 : ∀ f, ∀ z ∈ t.aux_sym_69 c f, (auxDef_6454 F J).size z ≤ b) (h_step_5457 : ∀ f, (auxDef_6454 F J).size (t.aux_sym_199 c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : aux_sym_7133 F ≤ J / aux_sym_1727^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.aux_sym_69 c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.aux_sym_69 c (u v), v z ≤ Real.exp (J / aux_sym_1727^[3] Γ b)) :
    numberFieldPlaceLogDef_2 (t.aux_sym_199 c) u w < J / b := by
  have hG : aux_sym_8606 Γ := hΓ.1
  have h_step_40805 : (aux_sym_1727 Γ b : ℝ) ≤ (aux_sym_1727^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.aux_le_lem_8421 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < aux_sym_1727 Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.aux_sym_1727.aux_sym_117 b))
  have h_step_29992 : J / (aux_sym_1727^[3] Γ b : ℕ) ≤ J / aux_sym_1727 Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_step_40805
  obtain ⟨W, hW, hreach⟩ := aux_sym_8921.aux_lem_4385 hG (i := 0) hs hψ hφ
  refine lt_of_place_finrank_lem_2 hΓ (i := 100) hb (hG.aux_sym_224 100 hd) aux_sym_5952 (hG.up (hG.card_le_lem_150 (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.aux_sym_3857 (by norm_num) le_rfl))
    (fun f => (aux_sym_8921.aux_le_lem_8657 hG (i := 0) hs hc f).trans (by exact_mod_cast hG.aux_sym_3857 (by norm_num) le_rfl))
    (fun f z hz => hG.aux_sym_224 100 (h_step_32090 f z hz)) (fun f => hG.aux_sym_224 100 (h_step_5457 f))
    (fun f => (ht.aux_lem_31943 f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_step_29992) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_step_29992)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have h_step_43402 : t₀.AuxNs5898 ν (Γ^[5] b) := ht₀.mono (hG.aux_sym_3857 (by omega) le_rfl)
  have h_step_5245 : s.AuxNs5898 (Γ^[5] b) := hs.mono (hG.aux_sym_224 5 le_rfl)
  have h_step_26086 : c.AuxNs5898 (Γ^[5] b) := hc.mono (hG.aux_sym_224 5 le_rfl)
  refine ⟨t₀.aux_sym_69 c, t₀.aux_sym_199 c, fun f => by rw [← heq, AuxNs4206.eq_of_ring_hom_lem_28],
    fun f => by rw [← heq, AuxNs4206.eq_of_ring_hom_lem_431], fun f z hz => hG.up (h_step_43402.aux_le_lem_4417 hG h_step_5245 h_step_26086 f z hz) (by omega),
    fun f => hG.up (h_step_43402.aux_le_lem_9002 hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_step_35614 : (t₀.ringHomDef_94 π).AuxNs5487 c :=
    AuxNs3129.aux_lem_8014 hG (i := 5) (hK.aux_decl_44 hG (by omega)) h_step_5245 h_step_26086 h_step_43402 (heq ▸ ht)
  have h_step_39156 := (h_step_35614.aux_lem_27962 hG (i := 5) hT h_step_5245 h_step_26086 (h_step_43402.of_ring_hom_lem_30 π)).mono
    (hG.aux_sym_3857 (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.ringHomDef_94 π).aux_sym_69 c = fun f => π '' t₀.aux_sym_69 c f := funext fun f => by rw [AuxNs4206.eq_of_ring_hom_lem_28]
  have e₂ : (t₀.ringHomDef_94 π).aux_sym_199 c = fun f => π (t₀.aux_sym_199 c f) := funext fun f => by rw [AuxNs4206.eq_of_ring_hom_lem_431]
  rwa [e₁, e₂] at h_step_39156

end aux_sym_5167.aux_sym_3096
