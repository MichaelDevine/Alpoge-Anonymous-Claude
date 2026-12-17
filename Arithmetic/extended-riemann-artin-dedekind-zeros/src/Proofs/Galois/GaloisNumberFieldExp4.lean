module

public import Proofs.General.ExpLog6
public import Proofs.Scheme.MeasureSchemeGaloisEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def expNnrealCardDef (h : AuxStruct6 L) (aux_sym_9065 c : ℝ) (cp : FinsetStruct h.toExt) : Prop :=
  ∀ (p : aux_sym_360 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, aux_sym_2804 (aux_sym_10645 (ℓ i).1) ≤ o ∧ aux_sym_2804 (aux_sym_10645 (ℓ i).2) ≤ o) →
    (∀ i, aux_sym_2804 (ℓ i).1 ≤ ρ / 2 ∧ aux_sym_2804 (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → aux_sym_9065 ≤ Real.exp E →
    ∃ S : AuxNs2966 h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (aux_decl_482 h.toExt ℓ o) A ρ (c * aux_sym_9065 * ρ ^ 2 * o)

theorem aux_le_lem_4629 (hR : galoisNumberFieldExpDef L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ),
    AuxNs263 h aux_sym_9065 m0 → ∃ cp : FinsetStruct h.toExt, expNnrealCardDef h aux_sym_9065 c cp := hR

theorem of_nnreal_lem_467 {h : AuxStruct6 L} {cp : FinsetStruct h.toExt} {p : aux_sym_360 L} {S : AuxNs2966 h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have h_step_36980 : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.aux_sym_8686 y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz aux_sym_6589 hap
    exact (hI.aux_sym_4038 y u (hsub hy) z v hz aux_sym_6589 hap).trans h_step_36980
  · intro y u hy z v hz aux_sym_6589 hap
    exact (hI.drop y u (hsub hy) z v hz aux_sym_6589 hap).trans h_step_36980
  · intro y u hy z v hz aux_sym_6589 hap
    linarith [hI.sub y u (hsub hy) z v hz aux_sym_6589 hap]
  · intro y u hy z v hz aux_sym_6589 hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz aux_sym_6589 hap o ho hr]

theorem aux_lem_7885 {h : AuxStruct6 L} {aux_sym_9065 c : ℝ} {cp : FinsetStruct h.toExt} (hs : expNnrealCardDef h aux_sym_9065 c cp) (p : aux_sym_360 L) :
    Nonempty (AuxNs2966 h cp p) := by
  have aux_sym_2947 : (2 : ℝ) ≤ max 2 aux_sym_9065 + 2 := by have := le_max_left (2 : ℝ) aux_sym_9065; linarith
  have h_step_4308 : (0 : ℝ) ≤ max 2 aux_sym_9065 + 2 := by linarith
  have aux_sym_4200 : max 2 aux_sym_9065 + 2 + 1 ≤ Real.exp (max 2 aux_sym_9065 + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 aux_sym_9065 + 2) := Real.one_le_exp h_step_4308
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 aux_sym_9065 + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) aux_sym_2947
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) aux_sym_9065])
  exact ⟨S⟩

theorem exp_le_lem_290 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {aux_sym_2847 : ℕ} {B' : ℝ} (ℛ : AuxNs205 w sc aux_sym_2847 B') {c : ℝ}
    (hc : 1 ≤ c) {cp : FinsetStruct w.toExt} (hs : expNnrealCardDef w.toAuxStruct6 w.aux_sym_9065 c cp) (p : aux_sym_360 L) (g : aux_sym_6503) (Z : ℝ)
    (hcR : 4 ≤ aux_sym_2847) (h_step_50019 : (aux_sym_2847 : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ aux_sym_2847)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.AuxNs3444 aux_sym_2847 sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (h_step_6701 : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (aux_sym_10160 : w.aux_sym_9065 ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : AuxNs2966 w.toAuxStruct6 cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (auxDef_2511 ℛ g) (g.β * Z).toNNReal sc.T (c * max w.aux_sym_9065 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    aux_sym_10207.AuxNs205.aux_lem_32519 ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_5230 : (0 : ℝ) < sc.T ^ aux_sym_2847 := by positivity
  have he1 : sc.e * sc.T ^ aux_sym_2847 = 1 := by rw [he]; exact inv_mul_cancel₀ h_step_5230.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ aux_sym_2847 := by
    have h_step_53731 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos aux_sym_4786 3).le
    nlinarith [pow_pos aux_sym_4786 3]
  have aux_sym_8951 : sc.T ≤ sc.T ^ 5 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_2473 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_55169 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_33218 : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have h_step_52891 : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ aux_sym_4786]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ aux_sym_2847 := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have h_step_12152 : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ aux_sym_2847 := by
      rw [inv_le_comm₀ ho h_step_5230, ← he]
      nlinarith [mul_le_mul_of_nonneg_left aux_sym_10464 he0.le]
    have h_step_48790 : sc.T ^ aux_sym_2847 ≤ Real.exp (sc.T ^ 5) := by
      have h_step_39840 : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ aux_sym_2847 ≤ Real.exp sc.T ^ aux_sym_2847 := pow_le_pow_left₀ aux_sym_4786.le h_step_39840 aux_sym_2847
        _ = Real.exp (aux_sym_2847 * sc.T) := (Real.exp_nat_mul sc.T aux_sym_2847).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right h_step_50019 aux_sym_4786.le
          nlinarith
    exact hinv.trans h_step_48790
  have h_step_17113 : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_step_17113]; exact hA) (by linarith) ho h_step_52891
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr h_step_2473)) hG hG (by rw [h_step_17113]; exact h_step_6701) (by linarith) h_step_12152 aux_sym_10160
  have hsub : auxDef_2511 ℛ g ⊆ aux_decl_482 w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.aux_sym_9065 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.aux_sym_9065 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, of_nnreal_lem_467 hI hsub hγ⟩

end aux_sym_10207.AuxNs6602
