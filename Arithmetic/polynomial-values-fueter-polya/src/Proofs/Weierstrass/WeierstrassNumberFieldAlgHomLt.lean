module
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomDefs
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField11
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq7
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe4

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma aux_lt_lem_1060 {y : L} (hy : aux_sym_7900 P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [aux_sym_7900, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold aux_sym_7900 at hy
    omega

open Classical in
private lemma aux_sym_4672 (hW : WeierstrassValuationStruct (P.valuation L) W) {S : W.toAffine.Point}
    (hS : AuxNs3232 (P.valuation L) S) (n : ℕ) :
    AuxNs3232 (P.valuation L) (n • S) := by
  have h0 : AuxNs3232 (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : AuxNs3232 (P.valuation L) (-S) := by
    simpa using AuxNs3232.aux_sym_60 hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using AuxNs3232.aux_sym_60 hW ih hneg

private lemma ne_zero_of_zmod_option_lem (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • zmodOptionDef_5 p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [zmodOptionDef_5] using congrFun h 1
  | some t => simpa [zmodOptionDef_5] using congrFun h 0

private lemma zmod_ne_zero_of_finset_lem {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem aux_le_lem_10093 (hD : WeierstrassNumberFieldAlgHomStruct p v P u W e ρ)
    (h : ∀ σ ∈ aux_sym_6768 F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * aux_sym_7900 v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := aux_sym_6768 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have h_step_41758 : 0 < Nat.card H := Nat.card_pos
  have h_step_14311 : 0 < Nat.card (aux_sym_6768 F P) := Nat.card_pos
  have h_step_48843 := hD.aux_sym_1394
  obtain ⟨c0, hc0⟩ : ∃ c, aux_sym_7900 v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.sum_fld] at hs
    omega
  have aux_sym_8976 : -12 * aux_sym_7900 v (p : F) ≤ aux_sym_7900 v (ρ c0) := by
    rw [← hD.sum_fld, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, aux_sym_7900 v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.aux_sym_10210 c
    omega
  set g := zmodOptionDef_5 p c0
  have h_step_28292 : aux_sym_7900 P (weierstrassFinsetProdDef W p (e g)) = Nat.card (aux_sym_6768 F P) * aux_sym_7900 v (ρ c0) := by
    rw [← hD.ratio, hD.aux_sym_1832]
  have h_step_41187 : aux_sym_7900 P (weierstrassFinsetProdDef W p (e g)) < 0 := by
    rw [h_step_28292]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast h_step_14311) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (le_of_finset_lem_107 hD.good hn).not_gt (aux_lt_lem_1060 h_step_41187)
  have aux_sym_6142 := zmod_ne_zero_of_finset_lem hk
  have aux_sym_3246 : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := zmod_ne_zero_of_finset_lem hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ aux_sym_6142]
    rcases aux_sym_4672 hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact ne_zero_of_zmod_option_lem c0 hm0)
    · rwa [hmul]
  have aux_sym_4200 : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ aux_sym_7900 P ((m • e g).xRep 0) := by
      refine card_of_alg_hom_subgroup_lem P H inf_le_left fun σ hσ => ?_
      have h_step_46868 : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 h_step_46868 _
    have hneg := aux_sym_3246 m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold aux_sym_7900 at hq
    have aux_sym_2439 : q < 0 := by nlinarith
    nlinarith
  have aux_sym_8200 := Finset.prod_le_prod fun m hm => pow_le_pow_left' (aux_sym_4200 m hm) 6
  rw [← finset_prod_eq_lem_9 hD.good aux_sym_3246, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at aux_sym_8200
  have aux_sym_5417 := WithZero.le_log_of_exp_le aux_sym_8200
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at aux_sym_5417
  push_cast at aux_sym_5417
  have h_step_26621 : aux_sym_7900 P (weierstrassFinsetProdDef W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold aux_sym_7900
    linarith
  rw [h_step_28292] at h_step_26621
  have hcard : (Nat.card (aux_sym_6768 F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (aux_sym_6768 F P) := by positivity
  have h_step_8519 : (0 : ℤ) < Nat.card H := by exact_mod_cast h_step_41758
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ aux_sym_7900 v (ρ c0) + 12 * aux_sym_7900 v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (aux_sym_6768 F P) by linarith) h_step_48843.le,
    mul_pos h_step_8519 (show (0 : ℤ) < p - 1 - 24 * aux_sym_7900 v (p : F) by linarith)]

end AuxNs3019
