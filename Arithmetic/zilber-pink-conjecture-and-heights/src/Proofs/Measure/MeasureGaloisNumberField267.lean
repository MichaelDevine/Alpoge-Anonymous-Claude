module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberFieldExists25
public import Proofs.Measure.MeasureGaloisNumberFieldLe323
public import Proofs.Measure.MeasureGaloisNumberFieldNe10
public import Proofs.Measure.MeasureGaloisNumberFieldLe375
public import Proofs.Measure.MeasureGaloisNumberFieldEq149
public import Proofs.Measure.MeasureGaloisNumberField345
public import Proofs.General.AuxLemmas1446
public import Proofs.General.LogSqrtLe22
public import Proofs.Galois.GaloisNumberFieldDistEqZero5
public import Proofs.Galois.GaloisNumberFieldMatrixLe16
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Measure.MeasureSubmoduleLinIndepEq2
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFilterDistNe2
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs210

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

def mono (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (h : c' ≤ c) (h_step_45884 : 1 ≤ g.β * sc.T) :
    AuxNs4655 w sc g c' σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 :=
  { aux_sym_7877 with
    log_card_fld_3 := fun γ => ⟨by
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 h
        have h2 := (aux_sym_7877.log_card_fld_3 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (aux_sym_4014 γ), pow_nonneg (zero_le_one.trans h_step_45884) c'], (aux_sym_7877.log_card_fld_3 γ).2⟩
    log_card_fld_4 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.aux_sym_5686]) h)
        (Nat.cast_nonneg _)).trans aux_sym_7877.log_card_fld_4.1, aux_sym_7877.log_card_fld_4.2⟩ }

def finsetDef_404 (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (h : c' ≤ c) (h_step_45884 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (aux_sym_3096 : NumberFieldDistExpStruct (mono aux_sym_7877 h h_step_45884) F) : NumberFieldDistExpStruct aux_sym_7877 F :=
  { aux_sym_3096 with }

theorem aux_eq_lem_14871 (W : AuxStruct53 L) (g : auxDef_4947) (y : W.M.F) : aux_sym_2804 (g • y) = aux_sym_2804 y := by
  have h := AuxStruct53.aux_eq_lem_13580 (A := W) g y y
  rw [aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_2604, ← AuxStruct53.aux_eq_lem_22] at h
  exact (pow_left_inj₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 h

theorem of_alg_hom_nnreal_lem_6 {g : aux_sym_6503} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν} {τ : L ≃ₐ[ℚ] L}
    {lo hi hi' : ℝ} (h : auxDef_6478 (g := g) a x y τ lo hi) (hh : hi ≤ hi') : auxDef_6478 (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, hD⟩ := h
  exact ⟨A, B, h1, h2, h3, h4, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1, fun aux_sym_8036 =>
    ⟨((hD i).2.2.2 aux_sym_8036).1, ((hD i).2.2.2 aux_sym_8036).2.trans hh⟩⟩⟩

end MeasureGaloisNs210

set_option maxHeartbeats 800000 in
theorem aux_decl_44 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      K.algHomNnrealDef_10 aux_sym_4014 a → (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → aux_sym_5427 ^ 39 ≤ g.β → auxDef_6478 (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.AuxNs421 (aux_sym_4014 y) → (aux_sym_4014 y : ℝ) * K.Γ ≤ aux_sym_4014 x → (Fintype.card w.D : ℝ) * Real.log (aux_sym_4014 x) ≤ aux_sym_5427 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * aux_sym_5427) →
      (w.aux_sym_195 p).b (Λ.aux_sym_283 X) (nnrealDef_74 w p X pos s) ≤
        (w.aux_sym_195 p).b (Λ.aux_sym_283 X) (nnrealDef_74 w p X (Function.update pos α₀ y) s) +
          16 * Real.log (g.β * aux_sym_5427 ^ 61) * lam + g.β * aux_sym_5427 ^ (-50 : ℤ) := by

  obtain ⟨cs, hcs⟩ := finset_card_le_lem_23 hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ h_step_33009 hK hν X hX hΦ x y lo hi lam hxy hσ hβ h_step_11224
    hlo hhi aux_sym_6910 h_step_51285 hQ h_step_6634 pos hpos α₀ hα₀ hy s hs
  classical
  have h_step_29575 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_33281 : cs ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_7415 := K.aux_sym_7415
  have h_step_30095 := K.fld_1559
  have h_step_55822 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have h_step_23329 := K.T_eq
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_49283 : sc.T ^ c ≤ g.β := aux_sym_7415.1.2.2.2.1
  have h_step_34208 : g.β⁻¹ ≤ sc.τ := aux_sym_7415.1.1.2
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_45997 : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 hX).1
  have hXY : AuxNs2909 (aux_sym_352 (X x) (X y)) := AuxNs4729.aux_lem_5659 X hX hxy
  have aux_sym_1538 : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := (w.aux_decl_33 1).index_nonempty
    exact Fintype.card_pos
  have hP2 : 2 ≤ aux_sym_1974 p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ aux_sym_1974 p := by exact_mod_cast (by omega : 1 ≤ aux_sym_1974 p)
  have h_step_28935 : (aux_sym_1974 p : ℝ) ^ Fintype.card w.D ≤ aux_sym_5427 := K.aux_sym_6155
  have h_step_44540 : (aux_sym_1974 p : ℝ) ≤ aux_sym_5427 := (le_self_pow₀ hP1 (by omega)).trans h_step_28935
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ aux_sym_5427 := by
    have h1 : (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ Fintype.card w.D ≤ (aux_sym_1974 p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith
  have h_step_43397 : (g.β * aux_sym_5427) ^ 3 ≤ (K.Γ : ℝ) := K.fld_2857
  obtain ⟨h_step_48803, h_step_41350, -, h_step_44593⟩ := h_step_51285
  have h_step_40645 : (K.Γ : ℝ) ^ 2 ≤ aux_sym_4014 y := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_48803) h_step_41350
  have h_step_54334 : g.β ≤ K.Γ := by
    have h1 : g.β ≤ g.β * aux_sym_5427 := le_mul_of_one_le_right (by linarith) h_step_55822
    have h2 : g.β * aux_sym_5427 ≤ (g.β * aux_sym_5427) ^ 3 := le_self_pow₀ (by nlinarith) (by norm_num)
    linarith
  have h_step_1785 : (1 : ℝ) ≤ K.Γ := h_step_10953.trans h_step_54334
  have h_step_10220 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ h_step_1785 (by norm_num)
  have h_step_18580 : Real.log g.β ≤ sc.T := by
    have hy1 : (1 : ℝ) ≤ aux_sym_4014 y := by linarith
    have h1 : Real.log g.β ≤ Real.log (aux_sym_4014 y) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (aux_sym_4014 y) ≤ (Fintype.card w.D : ℝ) * Real.log (aux_sym_4014 y) :=
      le_mul_of_one_le_left (Real.log_nonneg hy1) (by exact_mod_cast aux_sym_1538)
    have h3 : aux_sym_5427 ≤ sc.T := by rw [h_step_23329]; exact le_self_pow₀ h_step_55822 (by norm_num)
    linarith
  have aux_sym_9943 : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 x := by
    have : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 y * K.Γ := mul_le_mul_of_nonneg_left (h_step_49283.trans h_step_54334) (Nat.cast_nonneg _)
    linarith
  have h_step_33559 : aux_sym_1974 p ∣ aux_sym_4014 y := by
    obtain ⟨k, hk⟩ := K.fld_1039
    have aux_sym_6142 : k ≠ 0 := by
      rintro rfl
      have h1 : (K.Γ : ℝ) = 1 := by rw [hk]; simp
      have h2 : (100 : ℝ) ≤ g.β * aux_sym_5427 := by nlinarith
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h3
      linarith
    exact ((dvd_pow_self _ aux_sym_6142).trans (hk ▸ dvd_pow_self _ two_ne_zero)).trans h_step_41350
  have h_step_32047 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ aux_sym_9572)
  obtain ⟨aux_sym_7877, h_step_49945⟩ := AuxNs2624.exists_of_alg_hom_nnreal_lem K hcF (by omega) hK (by linarith) hX hxy aux_sym_9943 σ le_rfl h_step_32047
    (AuxNs2624.aux_le_lem_308 h_step_11224) (AuxNs2624.aux_ne_zero_lem_215 h_step_11224 aux_sym_9572 hlo le_rfl (Or.inr rfl)) (AuxNs2624.aux_ne_lem_172 h_step_11224)
  have h_step_34043 := h_step_49945
  obtain ⟨h_step_46322, h_step_26340, h_step_38412, -, -, hSU, -, -⟩ := h_step_34043
  let aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 ∅ := MeasureGaloisNs210.finsetDef_404 aux_sym_7877 h_step_33281 h_step_17974
    (hcs w sc g (AuxNs1686.AuxNs3444.mono w h_step_33281 aux_sym_7415) _ Unit _ _ _ _ (MeasureGaloisNs210.mono aux_sym_7877 h_step_33281 h_step_17974) ∅ (by simp)).some
  choose G aux_sym_4939 aux_sym_7803 aux_sym_7114 using fun u : ℤ => MeasureGaloisNs194.aux_ne_lem_190 w X hX hxy u
  let sh : ℤ → aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 x) := fun u => w.auxDef_6287 1 (X x) (fun o => (u : 𝓞 L) * w.algHomDef_175 1 (X y) o)
  let h_step_13854 : ℤ → ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ) := fun u => Function.update X x (sh u)
  have hGX : ∀ u γ, aux_decl_574 (G u) (X γ) = h_step_13854 u γ := by
    intro u γ
    by_cases h : γ = x
    · cases h; simp [h_step_13854, sh, aux_sym_4939 u]
    · simp [h_step_13854, Function.update_of_ne h, (aux_sym_7114 u γ h).1]
  have hxs : ∀ u, G u • Λ.aux_sym_283 X = Λ.aux_sym_283 (h_step_13854 u) := fun u => MeasureGaloisNs194.aux_sym_9272 Λ X (h_step_13854 u) h_step_45997 (G u) (hGX u)
  let xs : ℕ → w.W.M.F := fun u => Λ.aux_sym_283 (h_step_13854 u)
  have h_step_50368 : aux_sym_2804 (Λ.aux_sym_283 X) ≤ aux_sym_5427 ^ 3 := by
    have aux_sym_10106 : aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ (aux_sym_5427 ^ 3) ^ 2 := by rw [← pow_mul]; exact hΦ
    exact (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 aux_sym_10106
  have hxn : ∀ u, aux_sym_2804 (xs u) ≤ aux_sym_5427 ^ 3 := fun u => by
    show aux_sym_2804 (Λ.aux_sym_283 (h_step_13854 u)) ≤ _
    rw [← hxs u, MeasureGaloisNs210.aux_eq_lem_14871]; exact h_step_50368
  have hunif : ∀ u, AuxNs2909 (sh u) := fun u => by show AuxNs2909 (w.auxDef_6287 1 (X x) _); rw [← aux_sym_4939 u]; exact (h_step_45997 x).aux_decl_574 _
  have h_step_11749 : ∀ u : ℕ, aux_sym_7877.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u =>
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) aux_sym_7877.τ) (u : ℤ)
  have h_step_23817 : ∀ u : ℕ, (u : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 →
      dist (((aux_sym_3096.k : ℝ≥0))⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((u : 𝓞 L) : L), 1)).aux_sym_2728) (aux_sym_7877.aux_sym_998.toNNReal • xs u) ≤
        g.β / sc.T ^ 9 := by
    intro u hu
    have hoff : ∀ v, aux_sym_7877.τ • ((u : ℤ) : 𝓞 L) ≠ ((aux_sym_3096.cN v : ℤ) : 𝓞 L) := by
      intro v; rw [h_step_11749]; intro h
      have h1 := (aux_sym_3096.fld_2414 v).2
      have h' : (u : ℤ) = aux_sym_3096.cN v := by exact_mod_cast h
      omega
    have hh : Real.log (1 + NumberField.house ((((u : ℤ) : 𝓞 L)) : L)) ≤ sc.T ^ 2 := by
      have e : ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) := by simp
      rw [e, NumberField.house_intCast]
      simpa using LogSqrtNs4.log_le_lem_782 h_step_30095 h_step_23329 h_step_10953 h_step_18580 hP1 h_step_44540 (Nat.cast_nonneg u) hu
    have hpr : aux_sym_297 (fun o => w.algHomDef_175 1 (sh u) o ≠ aux_sym_7877.V none o + ((u : ℤ) : 𝓞 L) * aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤
        sc.τ / 4 := by
      have e : (fun o => w.algHomDef_175 1 (sh u) o ≠ aux_sym_7877.V none o + ((u : ℤ) : 𝓞 L) * aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) =
          (fun o => w.algHomDef_175 1 (sh u) o ≠ w.algHomDef_175 1 (X x) o + ((u : ℤ) : 𝓞 L) * w.algHomDef_175 1 (X y) o) := by
        have h_step_31816 : aux_sym_7877.V none = w.algHomDef_175 1 (X x) := by rw [← h_step_38412]; rfl
        have h_step_18658 : aux_sym_7877.V (some (.inr aux_sym_7877.j)) = w.algHomDef_175 1 (X y) := by rw [← hSU]; rfl
        rw [h_step_31816, h_step_18658]
      rw [e]
      refine (MeasureGaloisNs194.card_le_lem_227 w hXY (u : ℤ)).trans ?_
      have := (LogSqrtNs4.aux_le_lem_5933 h_step_30095 h_step_23329 h_step_29575 h_step_49283 h_step_34208 (by positivity) h_step_53920 hP1 h_step_44540 (Nat.cast_nonneg u) hu h_step_43397
        (Nat.cast_nonneg _) hQ).1
      simpa using this
    have h := aux_sym_3096.number_field_log_fld ((u : ℤ) : 𝓞 L) hoff hh (w.algHomDef_175 1 (sh u)) ((hunif u).1.comp (aux_sym_1850 (w.aux_decl_33 1))) hpr (xs u)
      (AuxNs2624.aux_lem_17494 K hK hX h_step_49945 Λ (sh u) (hunif u))
    have e2 : (((aux_sym_7877.τ • ((u : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((u : 𝓞 L) : L) := by rw [h_step_11749]; simp
    rw [e2] at h
    exact h
  have hN1 : 1 ≤ aux_sym_1974 p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange : ∀ f : aux_sym_1797 → aux_sym_7243 p.1.P, (∀ o, f o ∈ Set.range p.1.ι) →
      (Set.range f).ncard ≤ aux_sym_1974 p ^ Fintype.card w.D := MeasureGaloisNs194.aux_le_lem_7473 w p
  have h_step_33088 : Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ aux_sym_5427 := by
    have h1 : Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ Real.log aux_sym_5427 :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < aux_sym_1974 p ^ Fintype.card w.D)) (by push_cast; exact h_step_28935)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < aux_sym_5427 by linarith)
    linarith
  set z := aux_sym_4646 w.W (fun α => auxDef_7175 p (X (pos α))) s with h_step_16160
  have h_step_7754 : AuxNs6591 w.toAuxStruct6 z := AuxNs5569.of_nnreal_lem_28 w p X hX pos hpos s
  have h_step_45960 : aux_sym_2804 z ≤ g.β * aux_sym_5427 ^ 3 := by
    have h := MeasureGaloisNs216.log_sqrt_le_of_nnreal_lem_2 (h := w.toAuxStruct6) (fun α => auxDef_7175 p (X (pos α)))
      (fun α => (h_step_45997 _).1.comp (fun v => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v))) hN1 (fun α => hrange _ fun o => ⟨_, rfl⟩) s
    have hsq : Real.sqrt (Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ aux_sym_5427 := by
      have h1 : Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ) ≤ aux_sym_5427 ^ 2 := h_step_33088.trans (by nlinarith)
      calc Real.sqrt _ ≤ Real.sqrt (aux_sym_5427 ^ 2) := Real.sqrt_le_sqrt h1
        _ = aux_sym_5427 := Real.sqrt_sq (by linarith)
    have hsum : ∑ α, (s α : ℝ) * Real.sqrt (Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ)) ≤
        ∑ _α : κ, g.β * aux_sym_5427 * aux_sym_5427 :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) hsq (Real.sqrt_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ aux_sym_5427 := K.card
    calc aux_sym_2804 z ≤ _ := h
      _ ≤ _ := hsum
      _ ≤ aux_sym_5427 * (g.β * aux_sym_5427 * aux_sym_5427) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = g.β * aux_sym_5427 ^ 3 := by ring
  obtain ⟨u₀, u₁, h_step_27943, h_step_2039, h_step_22970, hu₁, h_step_35699⟩ :=
    MeasureGaloisNs44.log_eq_zero_of_dist_nnreal_lem aux_sym_7877 aux_sym_3096 aux_sym_7415 h_step_29575 aux_sym_5427 h_step_23329 h_step_30095 hβ h_step_18580 p h_step_44540 h_step_26340 z h_step_7754 h_step_45960 xs h_step_23817 hxn
  have h_step_12395 : ∀ (γ : auxDef_4947) (u t : w.W.M.F),
      (w.aux_sym_195 p).b (γ • u) ((w.aux_sym_195 p).aux_sym_344 (γ • t)) = (w.aux_sym_195 p).b u ((w.aux_sym_195 p).aux_sym_344 t) := fun γ u t => by
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, w.toAuxStruct6.aux_sym_3378 p γ t, w.toAuxStruct6.aux_sym_1591 p γ u]
  have hvol : ∀ t : w.W.M.F, (w.aux_sym_195 p).aux_sym_10069 ((w.aux_sym_195 p).aux_sym_344 t) = 0 := fun t => GaloisNumberFieldNs74.aux_eq_zero_lem_582 _ t
  have h_step_38501 : ∀ (u t t' : w.W.M.F), aux_sym_2804 u ≤ aux_sym_5427 ^ 3 →
      (w.aux_sym_195 p).b u ((w.aux_sym_195 p).aux_sym_344 t) ≤ (w.aux_sym_195 p).b u ((w.aux_sym_195 p).aux_sym_344 t') + 2 * aux_sym_5427 ^ 3 * dist t t' := by
    intro u t t' hu
    have h1 := (w.aux_sym_195 p).dist_le_lem_147 u (hvol t) (hvol t')
    have h2 := GaloisNumberFieldNs74.dist_le_lem_381 (w.aux_sym_195 p) t t'
    have h3 : 0 ≤ dist ((w.aux_sym_195 p).aux_sym_344 t) ((w.aux_sym_195 p).aux_sym_344 t') := dist_nonneg
    have h5 : aux_sym_2804 u * dist ((w.aux_sym_195 p).aux_sym_344 t) ((w.aux_sym_195 p).aux_sym_344 t') ≤ aux_sym_5427 ^ 3 * dist t t' :=
      mul_le_mul hu h2 h3 (by positivity)
    have aux_sym_10106 := (abs_le.1 h1).2
    linarith
  let z₀ := aux_sym_4646 w.W (fun α => auxDef_7175 p (aux_decl_574 (G u₀) (X (pos α)))) s
  let z₁ := aux_sym_4646 w.W (fun α => auxDef_7175 p (aux_decl_574 (G u₁)⁻¹ (X (pos α)))) s
  let z₂ := aux_sym_4646 w.W (Function.update (fun α => auxDef_7175 p (X (pos α))) α₀
    (fun o => auxDef_7175 p (X x) o - auxDef_7175 p (X y) o)) s
  have hz₀ : G u₀ • z = z₀ := MeasureGaloisNs194.eq_of_nnreal_lem_334 w p (fun α => X (pos α)) (fun α => h_step_45997 _) s (G u₀)
  have hz₁ : G u₁ • z₁ = z := by
    rw [MeasureGaloisNs194.eq_of_nnreal_lem_334 w p _ (fun α => (h_step_45997 _).aux_decl_574 _) s (G u₁)]
    simp only [aux_sym_1069.aux_eq_lem_2021, z]
  set τ' : ℝ := (aux_sym_5427 ^ 1000)⁻¹ with hτ'
  set aux_sym_9407 : ℝ := ∑ α, (s α : ℝ) * (2 * aux_sym_406 τ' (Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ))) with h_step_37669
  have h_step_42496 : 0 ≤ τ' := by positivity
  have h_step_15990 : τ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_step_55822)
  have h_step_3873 : ∀ u : ℤ, (u.natAbs : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 →
      aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 (X x) (fun o => (u : 𝓞 L) * w.algHomDef_175 1 (X y) o)) o ≠
        w.algHomDef_175 1 (X x) o + (u : 𝓞 L) * w.algHomDef_175 1 (X y) o) ≤ τ' := fun u hu =>
    (MeasureGaloisNs194.card_le_lem_227 w hXY u).trans (LogSqrtNs4.aux_le_lem_5933 h_step_30095 h_step_23329 h_step_29575 h_step_49283 h_step_34208 (by positivity) h_step_53920 hP1 h_step_44540
      (Nat.cast_nonneg _) hu h_step_43397 (Nat.cast_nonneg _) hQ).2
  have aux_sym_8036 : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have h_step_25462 : ((u₀ : ℤ) : aux_sym_7243 p.1.P) = 0 := by
    rw [Int.cast_natCast]; exact (CharP.cast_eq_zero_iff (aux_sym_7243 p.1.P) (aux_sym_1974 p) u₀).2 (Nat.dvd_of_mod_eq_zero h_step_27943)
  have h_step_20482 : ((u₁ : ℤ) : aux_sym_7243 p.1.P) = 1 := by
    rw [Int.cast_natCast, CharP.cast_eq_mod (aux_sym_7243 p.1.P) (aux_sym_1974 p) u₁, h_step_2039, Nat.cast_one]
  have hd₀ : dist z₀ z ≤ aux_sym_9407 := by
    refine MeasureGaloisNs216.dist_le_of_nnreal_lem_32 (h := w.toAuxStruct6) _ _ (fun α => ((h_step_45997 _).aux_decl_574 _).1.comp (fun v => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v)))
      (fun α => (h_step_45997 _).1.comp (fun v => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v))) (fun α => hrange _ fun o => ⟨_, rfl⟩)
      (fun α => hrange _ fun o => ⟨_, rfl⟩) h_step_42496 h_step_15990 (fun α => ?_) s
    by_cases hα : α = α₀
    · subst hα
      rw [hα₀, aux_sym_4939]
      refine (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o ho heq => ho ?_).trans (h_step_3873 u₀ (by simpa using h_step_22970))
      show p.1.ι (w.algHomDef_175 1 _ o) = p.1.ι (w.algHomDef_175 1 (X x) o)
      rw [heq, map_add, map_mul, map_intCast, h_step_25462, zero_mul, add_zero]
    · rw [(aux_sym_7114 _ _ (aux_sym_8036 α hα)).1, aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_zero_lem_490 (fun o h => h rfl)]; exact h_step_42496
  have h_step_25132 : Loc (fun o => auxDef_7175 p (X x) o - auxDef_7175 p (X y) o) :=
    hXY.1.comp (fun v => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v.1) - p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v.2))
  have h_step_30612 : ∀ o, auxDef_7175 p (X x) o - auxDef_7175 p (X y) o ∈ Set.range p.1.ι := fun o => ⟨_, map_sub p.1.ι _ _⟩
  have hZ' : ∀ α, Function.update (fun α => auxDef_7175 p (X (pos α))) α₀ (fun o => auxDef_7175 p (X x) o - auxDef_7175 p (X y) o) α =
      if α = α₀ then (fun o => auxDef_7175 p (X x) o - auxDef_7175 p (X y) o) else auxDef_7175 p (X (pos α)) := fun α => by
    by_cases h : α = α₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  have hd₁ : dist z₁ z₂ ≤ aux_sym_9407 := by
    refine MeasureGaloisNs216.dist_le_of_nnreal_lem_32 (h := w.toAuxStruct6) _ _ (fun α => ((h_step_45997 _).aux_decl_574 _).1.comp (fun v => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v)))
      (fun α => ?_) (fun α => hrange _ fun o => ⟨_, rfl⟩) (fun α => hrange _ fun o => ?_) h_step_42496 h_step_15990 (fun α => ?_) s
    · rw [hZ']; split_ifs
      · exact h_step_25132
      · exact (h_step_45997 _).1.comp (fun v => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) v))
    · rw [hZ']; split_ifs
      · exact h_step_30612 o
      · exact ⟨_, rfl⟩
    · by_cases hα : α = α₀
      · subst hα
        rw [hZ', if_pos rfl, hα₀, aux_sym_7803, ← Int.cast_neg]
        have hw := h_step_3873 (-(u₁ : ℤ)) (by simpa using hu₁)
        refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 ?_) hw
        intro o ho heq
        apply ho
        show p.1.ι (w.algHomDef_175 1 _ o) = p.1.ι (w.algHomDef_175 1 (X x) o) - p.1.ι (w.algHomDef_175 1 (X y) o)
        rw [heq, map_add, map_mul, map_intCast, Int.cast_neg, h_step_20482]
        ring
      · rw [hZ', if_neg hα, (aux_sym_7114 _ _ (aux_sym_8036 α hα)).2, aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_zero_lem_490 (fun o h => h rfl)]; exact h_step_42496
  have aux_sym_9899 : (w.aux_sym_195 p).b (Λ.aux_sym_283 X) ((w.aux_sym_195 p).aux_sym_344 z₂) ≤
      (w.aux_sym_195 p).b (Λ.aux_sym_283 X) (nnrealDef_74 w p X (Function.update pos α₀ y) s) :=
    MeasureGaloisNs117.le_of_alg_hom_nnreal_lem_3 w p Λ X hX hxy h_step_33559 pos hpos α₀ hα₀ hy s
  have aux_sym_10407 : (w.aux_sym_195 p).b (Λ.aux_sym_283 X) (nnrealDef_74 w p X pos s) ≤
      (w.aux_sym_195 p).b (xs u₀) ((w.aux_sym_195 p).aux_sym_344 z) + 2 * aux_sym_5427 ^ 3 * dist z₀ z := by
    have e : (w.aux_sym_195 p).b (Λ.aux_sym_283 X) (nnrealDef_74 w p X pos s) = (w.aux_sym_195 p).b (xs u₀) ((w.aux_sym_195 p).aux_sym_344 z₀) := by
      rw [← hz₀, show xs u₀ = G u₀ • Λ.aux_sym_283 X from (hxs u₀).symm, h_step_12395]; rfl
    rw [e]; exact h_step_38501 _ _ _ (hxn _)
  have aux_sym_6716 : (w.aux_sym_195 p).b (xs u₁) ((w.aux_sym_195 p).aux_sym_344 z) ≤
      (w.aux_sym_195 p).b (Λ.aux_sym_283 X) ((w.aux_sym_195 p).aux_sym_344 z₂) + 2 * aux_sym_5427 ^ 3 * dist z₁ z₂ := by
    have e : (w.aux_sym_195 p).b (xs u₁) ((w.aux_sym_195 p).aux_sym_344 z) = (w.aux_sym_195 p).b (Λ.aux_sym_283 X) ((w.aux_sym_195 p).aux_sym_344 z₁) := by
      rw [← hz₁, show xs u₁ = G u₁ • Λ.aux_sym_283 X from (hxs u₁).symm, h_step_12395]
    rw [e]; exact h_step_38501 _ _ _ h_step_50368
  have h_step_45916 : 0 ≤ g.β := by linarith
  have aux_sym_4786 : 0 < aux_sym_5427 := by linarith
  have h_step_41229 : max aux_sym_7877.D₁ 0 / g.β ≤ lam := by
    have h_step_55113 := MeasureGaloisNs210.of_alg_hom_nnreal_lem_6 h_step_11224 (le_max_left hi 0)
    have h := AuxNs2624.aux_sym_7876 h_step_49945 h_step_55113 ⟨by linarith, le_max_right _ _⟩
    rw [h_step_26340] at h
    have hm : max aux_sym_7877.D₁ 0 ≤ g.β * max hi 0 := max_le h (mul_nonneg h_step_45916 (le_max_right _ _))
    have hmax : max hi 0 ≤ lam := max_le hhi aux_sym_6910
    rw [div_le_iff₀ (by linarith)]
    calc max aux_sym_7877.D₁ 0 ≤ g.β * max hi 0 := hm
      _ ≤ g.β * lam := mul_le_mul_of_nonneg_left hmax h_step_45916
      _ = lam * g.β := mul_comm _ _
  have h_step_50345 : 0 ≤ aux_sym_406 τ' (Real.log ((aux_sym_1974 p ^ Fintype.card w.D : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hk := LogSqrtNs4.aux_le_lem_2080 h_step_30095 (Real.log_nonneg (by exact_mod_cast hN1)) h_step_33088 h_step_42496 le_rfl
  have h_step_7437 : 4 * aux_sym_5427 ^ 3 * aux_sym_9407 ≤ g.β * aux_sym_5427 ^ (-50 : ℤ) / 2 := by
    have h_step_16801 : 0 ≤ g.β * aux_sym_5427 := mul_nonneg h_step_45916 aux_sym_4786.le
    have hsum : aux_sym_9407 ≤ ∑ _α : κ, g.β * aux_sym_5427 * (2 * (2 * (aux_sym_5427 ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ => mul_le_mul (hs α) (by linarith) (by linarith) h_step_16801
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hκ : (Fintype.card κ : ℝ) ≤ aux_sym_5427 := K.card
    have hpos : 0 ≤ g.β * aux_sym_5427 * (2 * (2 * (aux_sym_5427 ^ 375)⁻¹)) := mul_nonneg h_step_16801 (by positivity)
    have h1 : aux_sym_9407 ≤ aux_sym_5427 * (g.β * aux_sym_5427 * (2 * (2 * (aux_sym_5427 ^ 375)⁻¹))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hκ hpos)
    have key : 32 * aux_sym_5427 ^ 55 ≤ aux_sym_5427 ^ 375 := by
      have h32 : (32 : ℝ) ≤ aux_sym_5427 ^ 320 := le_trans (by norm_num : (32 : ℝ) ≤ 100)
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : 320 ≠ 0)).trans (pow_le_pow_left₀ (by norm_num) h_step_30095 320))
      calc 32 * aux_sym_5427 ^ 55 ≤ aux_sym_5427 ^ 320 * aux_sym_5427 ^ 55 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = aux_sym_5427 ^ 375 := by ring
    have e1 : 4 * aux_sym_5427 ^ 3 * (aux_sym_5427 * (g.β * aux_sym_5427 * (2 * (2 * (aux_sym_5427 ^ 375)⁻¹)))) =
        16 * g.β * aux_sym_5427 ^ 5 / aux_sym_5427 ^ 375 := by field_simp; ring
    have e2 : g.β * aux_sym_5427 ^ (-50 : ℤ) / 2 = g.β / (2 * aux_sym_5427 ^ 50) := by
      rw [zpow_neg]; norm_cast; field_simp
    have h2 : 16 * g.β * aux_sym_5427 ^ 5 / aux_sym_5427 ^ 375 ≤ g.β / (2 * aux_sym_5427 ^ 50) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left key h_step_45916
      calc 16 * g.β * aux_sym_5427 ^ 5 * (2 * aux_sym_5427 ^ 50) = g.β * (32 * aux_sym_5427 ^ 55) := by ring
        _ ≤ g.β * aux_sym_5427 ^ 375 := this
    calc 4 * aux_sym_5427 ^ 3 * aux_sym_9407 ≤ 4 * aux_sym_5427 ^ 3 * (aux_sym_5427 * (g.β * aux_sym_5427 * (2 * (2 * (aux_sym_5427 ^ 375)⁻¹)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := e1
      _ ≤ _ := h2
      _ = _ := e2.symm
  have hL := LogSqrtNs4.log_le_lem_857 h_step_30095 h_step_23329 h_step_10953
  have hfin : 6 * Real.log (8 * g.β * sc.T ^ 2) * max aux_sym_7877.D₁ 0 / g.β ≤ 16 * Real.log (g.β * aux_sym_5427 ^ 61) * lam := by
    rw [mul_div_assoc]
    calc 6 * Real.log (8 * g.β * sc.T ^ 2) * (max aux_sym_7877.D₁ 0 / g.β) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * lam :=
          mul_le_mul_of_nonneg_left h_step_41229 (mul_nonneg (by norm_num) hL.1)
      _ ≤ 16 * Real.log (g.β * aux_sym_5427 ^ 61) * lam := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL.2 hL.1 (by norm_num)) aux_sym_6910
  have h_step_54915 : 2 * aux_sym_5427 ^ 3 * dist z₀ z ≤ 2 * aux_sym_5427 ^ 3 * aux_sym_9407 := mul_le_mul_of_nonneg_left hd₀ (by positivity)
  have h_step_5003 : 2 * aux_sym_5427 ^ 3 * dist z₁ z₂ ≤ 2 * aux_sym_5427 ^ 3 * aux_sym_9407 := mul_le_mul_of_nonneg_left hd₁ (by positivity)
  linarith only [aux_sym_10407, h_step_35699, aux_sym_6716, aux_sym_9899, hfin, h_step_7437, h_step_54915, h_step_5003]

end aux_sym_9833.Field.AuxNs305.AuxNs6869
