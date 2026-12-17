module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Finset.ExpLogNnrealLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3893
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_9833.AuxNs3631

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_alg_hom_log_lem (w : AuxNs1686 L) (sc : AuxStruct286) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.AuxStruct96 sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (aux_sym_7472 : w.AuxStruct101 sc.ω) (hs : AuxNs5949 sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (h_step_24901 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (aux_sym_5417 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.AuxNs3805 sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', aux_sym_7472, hs, hl, hsupp, h_step_24901, aux_sym_5417⟩, h⟩

theorem aux_le_lem_5142 {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def auxDef_13194 (sc : AuxStruct286) (g : aux_sym_6503) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (aux_le_lem_8446 sc.aux_sym_5686)
  aux_sym_5686 := (sc.aux_sym_5686).trans (aux_le_lem_8446 sc.aux_sym_5686)
  aux_sym_10381 := by
    have := (aux_le_lem_571 sc.aux_sym_5686 hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  aux_sym_1729 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _)
  aux_sym_2272 := aux_le_lem_3221 sc.aux_sym_5686 cS
  aux_sym_3445 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _)
  fld_2523 := aux_le_lem_5998 sc.aux_sym_5686 cS
  fld_1990 := hΛ

def auxDef_10954 (sc : AuxStruct286) (g : aux_sym_6503) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (by linarith [sc.aux_sym_5686])
  aux_sym_5686 := by linarith [sc.aux_sym_5686]
  aux_sym_10381 := by
    have := (aux_le_lem_571 sc.aux_sym_5686 hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  aux_sym_1729 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _)
  aux_sym_2272 := (aux_le_lem_8004 sc.aux_sym_5686 cS).1
  aux_sym_3445 := lt_min sc.aux_sym_3445 (inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) _))
  fld_2523 := (min_le_right _ _).trans (aux_le_lem_8004 sc.aux_sym_5686 cS).2
  fld_1990 := hΛ

end aux_sym_9833.Field.AuxNs305.AuxNs3893
