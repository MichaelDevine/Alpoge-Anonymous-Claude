module

public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def AuxNs1802 (c : ℕ) (s : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  AuxNs1240 c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ AuxNs5949 m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.AuxNs4445 a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem AuxNs1802.mono {c c' : ℕ} (h : c' ≤ c) {s : AuxStruct286} {g : aux_sym_6503} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : AuxNs1802 c s g q₀ l L m a q) : AuxNs1802 c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, hq, aux_sym_5417⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.aux_sym_5686]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨AuxNs1240.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, le_trans ?_ hq, aux_sym_5417⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def auxDef_3140 (sc : AuxStruct286) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (by linarith [sc.aux_sym_5686])
  aux_sym_5686 := by linarith [sc.aux_sym_5686]
  aux_sym_10381 := le_max_left _ _
  aux_sym_1729 := by have := sc.aux_sym_5686; positivity
  aux_sym_2272 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.aux_sym_5686]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := by
    have hT : 0 < sc.T := by linarith [sc.aux_sym_5686]
    refine sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  fld_1990 := by
    have hT : 0 < sc.T := by linarith [sc.aux_sym_5686]
    have aux_sym_4939 : 1 ≤ sc.G := by linarith [sc.aux_sym_5686]
    have he0 := sc.aux_sym_1729
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_4939 (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.fld_1990
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem aux_le_lem_7578 {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem aux_eq_lem_9705 {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def auxDef_3437 (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : aux_sym_9833.AuxNs1686}

def aux_sym_5549 {s : AuxStruct286} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.AuxNs3805 s Q₀ a) (q : ℕ) [NeZero q] :
    AuxStruct302 w (ZMod Q₀ × ZMod q) :=
  AuxStruct302.auxDef_12680
    (AuxStruct302.aux_sym_254 J₀.toAuxStruct96.toAuxStruct302 (auxDef_3437 Q₀ q) fun Z aux_sym_5944 =>
      (show AuxNs2909 (aux_sym_352 (fun o => (Z o).1) fun o => (Z o).2) from aux_sym_5944).aux_lem_5600 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.aux_decl_90)
    (AuxStruct302.aux_sym_254 (AuxStruct302.aux_sym_8746 1) Prod.fst fun Z aux_sym_5944 =>
      (show AuxNs2909 (aux_sym_352 (fun o => (Z o).1) fun o => (Z o).2) from aux_sym_5944).aux_decl_90)

theorem eq_of_zmod_nnreal_lem_13 {s : AuxStruct286} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.AuxNs3805 s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : aux_sym_1797 → ZMod Q₀) (X : aux_sym_1797 → ZMod q) :
    (aux_sym_5549 J₀ q).Y (aux_sym_352 B₀ X) = J₀.Y (aux_sym_76 B₀ (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B₀ := by
  simp only [aux_sym_5549, AuxStruct302.auxDef_12680, AuxStruct302.aux_sym_254, AuxStruct302.aux_sym_8746, one_smul]
  rfl

end aux_sym_10207.AuxNs4430
