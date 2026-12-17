module
public import Proofs.Measure.MeasureGaloisNumberField378
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldLe412
public import Proofs.Measure.MeasureGaloisNumberFieldExists25
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero50
public import Proofs.Measure.MeasureGaloisNumberFieldLe318
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero51
public import Proofs.Measure.MeasureGaloisNumberFieldLe326
public import Proofs.Measure.MeasureGaloisNumberField275
public import Proofs.Measure.MeasureGaloisNumberFieldEq129

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4456

variable {w : AuxNs1686 L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev aux_sym_244 (N : κ → ℕ) (aux_sym_6166 : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => aux_sym_6166

instance h_step_28670 (N : κ → ℕ) [∀ α, NeZero (N α)] (aux_sym_6166 : ℕ) [NeZero aux_sym_6166] : ∀ γ, NeZero (aux_sym_244 N aux_sym_6166 γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero aux_sym_6166)

def aux_decl_459 {N : κ → ℕ} {aux_sym_6166 : ℕ} (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (Z : aux_sym_1797 → aux_sym_8728 w.D aux_sym_6166) :
    ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_244 N aux_sym_6166 γ)
  | .inl α => aux_sym_899 α
  | .inr _ => Z

def auxDef_6840 (N : κ → ℕ) (aux_sym_6166 : ℕ) : ((∀ α, aux_sym_8728 w.D (N α)) × aux_sym_8728 w.D aux_sym_6166) ≃ ∀ γ, aux_sym_8728 w.D (aux_sym_244 N aux_sym_6166 γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem aux_lem_24402 {N : κ → ℕ} [∀ α, NeZero (N α)] {aux_sym_6166 : ℕ} [NeZero aux_sym_6166] {aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)}
    {Z : aux_sym_1797 → aux_sym_8728 w.D aux_sym_6166} (h : AuxNs2909 fun o => ((fun α => aux_sym_899 α o), Z o)) : AuxNs2909 fun o γ => aux_decl_459 aux_sym_899 Z γ o := by
  have h' := aux_sym_1069.aux_lem_17925 h (auxDef_6840 (w := w) N aux_sym_6166)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end AuxNs4456

theorem number_field_alg_hom_eq_zero_lem_2 (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.aux_sym_7570 N)
      (hN' : K.U.aux_sym_7570 N'), (∀ α, K.logCardDef_6 (N α)) → (∀ α, K.logCardDef_6 (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (h_step_23394 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (h_step_23394 α) (aux_sym_899 α)) →
    ∀ (aux_sym_6166 : ℕ) [NeZero aux_sym_6166] (Z : aux_sym_1797 → aux_sym_8728 w.D aux_sym_6166), K.logCardDef_6 aux_sym_6166 → aux_sym_6166 * K.Γ ≤ 2 * N α₀ →
      AuxNs2909 (fun o => ((fun α => aux_sym_899 α o), Z o)) → AuxNs2909 (fun o α => h_step_23394 α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      aux_sym_297 (fun o => w.algHomDef_175 1 (h_step_23394 α₀) o ≠ w.algHomDef_175 1 (aux_sym_899 α₀) o + m * w.algHomDef_175 1 Z o) ≤ sc.τ / 4 →
      dist (w.auxDef_6224 p (K.U.aux_sym_10815 N' hN' h_step_23394)) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := number_field_ring_hom_eq_zero_lem_7 hH
  refine ⟨c₂, fun c hc cF w sc g aux_sym_5427 σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' aux_sym_899 h_step_23394 h_step_3799 aux_sym_6166 _ Z h_step_40194 h_step_55697 hU hU'
    m hm h_step_20972 hpr => ?_⟩
  let aux_sym_4014 : κ ⊕ Unit → ℕ := AuxNs4456.aux_sym_244 N aux_sym_6166
  let h_step_41724 : κ ⊕ Unit → ℕ := AuxNs4456.aux_sym_244 N' aux_sym_6166
  let X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ) := AuxNs4456.aux_decl_459 aux_sym_899 Z
  let X' : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (h_step_41724 γ) := AuxNs4456.aux_decl_459 h_step_23394 Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : AuxNs2909 fun o γ => X γ o := AuxNs4456.aux_lem_24402 hU
  have h_step_8996 : AuxNs2909 fun o α => aux_sym_899 α o := aux_sym_1069.aux_sym_9113 (E := fun o α => aux_sym_899 α o) (E' := Z) hU
  have h_step_45997 : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 hX).1
  have h_step_13705 : ∀ γ, AuxNs2909 (X' γ) := by
    rintro (α | _)
    · exact (aux_iff_lem_1763.1 hU').1 α
    · exact aux_sym_1069.aux_sym_10511 (E := fun o α => aux_sym_899 α o) (E' := Z) hU
  have h_step_7433 : (100 : ℝ) ≤ aux_sym_5427 := K.fld_1559
  have aux_sym_9572 : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have h_step_13241 : sc.T ^ c ≤ g.β := K.aux_sym_7415.1.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_13241
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.fld_2271).le K.aux_sym_7415.1.1.2
    positivity
  have hQ : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 x := by
    show (aux_sym_6166 : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ aux_sym_5427 ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_7433 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ h_step_10953
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * aux_sym_5427 ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * aux_sym_5427) ^ 3 = g.β * (g.β ^ 2 * aux_sym_5427 ^ 3) := by ring
      have := K.fld_2857
      rw [e] at this
      nlinarith [g.fld_2271]
    have h := (Nat.cast_le (α := ℝ)).2 h_step_55697
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) aux_sym_6166, pow_nonneg (le_trans zero_le_one aux_sym_9572) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ aux_sym_5427 ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : aux_sym_5427 ≤ aux_sym_5427 ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.algHomNnrealDef_10 aux_sym_4014 _ := MeasureGaloisNs199.aux_lem_17933 K aux_sym_4014 (by rintro (α | _); exacts [hS α, h_step_40194])
  have hK' : K.algHomNnrealDef_10 h_step_41724 _ := MeasureGaloisNs199.aux_lem_17933 K h_step_41724 (by rintro (α | _); exacts [hS' α, h_step_40194])
  obtain ⟨lo, hi, hlo, h_step_26770, hhi, aux_sym_8683, h_step_11224⟩ := MeasureGaloisNs40.aux_lem_6461 K α₀
  obtain ⟨aux_sym_7877, h_step_49945⟩ := AuxNs2624.exists_of_alg_hom_nnreal_lem K K.fld_1131 (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.fld_2271.le (one_le_pow₀ aux_sym_9572)) (AuxNs2624.aux_le_lem_308 h_step_11224)
    (AuxNs2624.aux_ne_zero_lem_215 h_step_11224 aux_sym_9572 hlo le_rfl (Or.inr rfl)) (AuxNs2624.aux_ne_lem_172 h_step_11224)
  have h_step_3053 := AuxNs2624.aux_lem_14274 h_step_49945 h_step_11224
  obtain ⟨C, hCf, h_step_41877, c₀, ul, aux_sym_4223, hcard, -, h_step_20556, hinj, hneg, h_step_6378⟩ := MeasureGaloisNs198.number_field_card_eq_zero_lem K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.aux_sym_7415 _ _ _ _ _ aux_sym_7877 {σ • m} (by simp) p lo hi hlo h_step_26770 hhi h_step_3053 C
    (by rw [← hcard]; exact aux_sym_8683) c₀ ul aux_sym_4223 hcard h_step_20556 (by rw [h_step_49945.1]; exact hinj)
    (by rw [h_step_49945.1]; exact hneg) h_step_6378
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) aux_sym_4014 Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', h_step_46660, -⟩ := K.good (κ ⊕ Unit) h_step_41724 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.aux_sym_283 X = K.U.aux_sym_10815 N hN aux_sym_899 := hΛ X h_step_8996
  have e₁ : Λ'.aux_sym_283 X' = K.U.aux_sym_10815 N' hN' h_step_23394 := h_step_46660 X' hU'
  have hx := AuxNs2624.aux_lem_17494 K hK hX h_step_49945 Λ (X x) (h_step_45997 x)
  rw [Function.update_eq_self] at hx
  have hx' := MeasureGaloisNs30.of_alg_hom_nnreal_lem_3 K hK hX h_step_49945 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' h_step_13705
    (by rintro (α | _) h; exacts [h_step_3799 α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.aux_sym_7877.V none o = w.algHomDef_175 1 (aux_sym_899 α₀) o := fun o => by
    show w.algHomDef_175 1 D.aux_sym_7877.X o = _
    rw [h_step_49945.2.2.1]
    rfl
  have h_step_26124 : ∀ o, D.aux_sym_7877.V (some (.inr ())) o = w.algHomDef_175 1 Z o := fun o => by
    show w.algHomDef_175 1 (D.aux_sym_7877.U (.inr ())) o = _
    rw [h_step_49945.2.2.2.2.2.1]
    rfl
  have key := MeasureGaloisNs4.dist_le_lem_156 D m (by rw [h_step_49945.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [h_step_49945.1]; exact hm) h_step_20972 (w.algHomDef_175 1 (X x)) (w.algHomDef_175 1 (X' x)) (by exact (h_step_45997 x).1.comp fun q => aux_sym_1850 (w.aux_decl_33 1) q)
    (by exact (h_step_13705 x).1.comp fun q => aux_sym_1850 (w.aux_decl_33 1) q)
    (by
      have hA : ∀ o, ¬ (w.algHomDef_175 1 (X x) o ≠ D.aux_sym_7877.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : aux_sym_297 (fun o => w.algHomDef_175 1 (X x) o ≠ D.aux_sym_7877.V none o) = 0 := aux_sym_1069.aux_eq_zero_lem_86 hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, h_step_26124]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end aux_sym_9833.Field.AuxNs305.AuxNs6869
