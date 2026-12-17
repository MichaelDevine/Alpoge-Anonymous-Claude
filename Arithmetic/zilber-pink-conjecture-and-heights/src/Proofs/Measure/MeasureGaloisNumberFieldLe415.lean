module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.ZMod.RingHomZmodPrimeExists2
public import Proofs.Galois.GaloisNumberFieldMatrixEq26
public import Proofs.Measure.MeasureTendstoNhdsEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_log_lem_3 {d : ℕ} {P n c cF : ℕ} {Y β T τ aux_sym_5427 Q : ℝ} (hP2 : 2 ≤ P) (h_step_43370 : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (h_step_30095 : 100 ≤ aux_sym_5427) (hT : T = aux_sym_5427 ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (aux_sym_5417 : (d : ℝ) * Real.log Q ≤ aux_sym_5427) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have h_step_49552 : 100 * aux_sym_5427 ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
    have : aux_sym_5427 ^ 2 ≤ aux_sym_5427 ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by nlinarith
  have h_step_49283 : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    simpa using this.trans hβ
  have h_step_45916 : 0 < β := by linarith
  have h_step_45884 : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le h_step_45884 (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h_step_10981 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have h_step_29079 : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 h_step_43370 n
  have h_step_8187 : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul h_step_29079 hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have h_step_49029 : β * T ≤ Q := by nlinarith
  have h_step_18664 : 0 < Q := by linarith
  have h_step_6634 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le h_step_18664]
    have := Real.exp_one_lt_d9
    nlinarith
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ aux_sym_5427 := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ h_step_18664]
  have h_step_34208 : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ h_step_45916.le
    rwa [inv_mul_cancel₀ h_step_45916.ne'] at this
  have h_step_31128 : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_step_51406 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ aux_sym_5427 * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd h_step_51406
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) h_step_51406
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) h_step_51406) h_step_34208
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left h_step_8187 (by linarith)

theorem alg_hom_zmod_le_lem_3 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.aux_sym_5458 := K.aux_sym_7415.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨h_step_33655, aux_sym_1930, h_step_5948, h_step_29166, -⟩ := K.fld_2865
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / aux_sym_4014 γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ aux_sym_4014 γ := by
    intro γ
    obtain ⟨-, hS, aux_sym_5417⟩ := hG.fld_97.2 γ
    rw [aux_sym_1930, h_step_5948, h_step_29166] at hS
    have h_step_4520 := le_of_log_lem_3 (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (aux_sym_5427 := aux_sym_5427) (Q := (aux_sym_4014 γ : ℝ)) P.prop.two_le
      (sc.aux_sym_7862 P hP).2 hc (hc.trans hcF) K.fld_1559 K.T_eq K.aux_sym_7415.1.2.2.2.1 K.aux_sym_7415.1.1.2 hS aux_sym_5417
    refine ⟨by push_cast; exact h_step_4520.1, ?_⟩
    exact_mod_cast h_step_4520.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have h_step_16836 : Indep (fun o γ => X γ o) (fun o α => W α o) := AuxNs1266.aux_lem_29603 hG.fld_1969
  have h_step_44610 : Loc (fun o α => W α o) := hG.fld_1969.1.comp Prod.snd
  obtain ⟨F, aux_sym_4709, h_step_7463, h_step_23585, hpr⟩ := card_sum_le_lem_56 (σ := ν) (m := m) (fun _ => w.aux_decl_33 1)
    (q := aux_sym_4014) (X := X) hG.aux_sym_3607 h_step_44610 h_step_16836 (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → aux_sym_8728 w.D m × (w.D → Fin (aux_sym_4014 γ / m))) ≃
      (ν → aux_sym_8728 w.D m) × ((γ : ν) → (w.D → Fin (aux_sym_4014 γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have aux_sym_4641 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_7463 e2
  have hF : AuxNs2909 fun o (u : ν) => F u o :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E' := fun o (u : ν) => aux_sym_4709 u o) aux_sym_4641
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hSp sc.n
  refine ⟨fun i o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hbij hF
  · have hrd : ∀ a, w.aux_sym_3555 P sc.n a = w.ring_hom_zmod_fld P hSp sc.n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.aux_sym_3555 P sc.n (τ' • a) = aux_sym_6104 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, aux_sym_1850 (w.aux_decl_33 1) (X α o) =
        aux_sym_1850 (w.aux_decl_33 1) (F α o) + (m : ℤ) • ∑ j, ((aux_sym_4709 α o j : ℕ) : ℤ) • w.aux_decl_33 1 j →
        sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F α o) τ' = w.aux_sym_3555 P sc.n (τ' • w.algHomDef_175 1 (X α) o) := by
      intro o ho
      rw [hg, AuxNs1686.algHomDef_175, ho, map_add, map_zsmul, zmod_sum_eq_of_ring_hom_lem]
      simp only [sumDef_37, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F α o) τ' ≠ w.aux_sym_3555 P sc.n (τ' • w.algHomDef_175 1 (X α) o))
        ≤ aux_sym_297 (fun o => aux_sym_1850 (w.aux_decl_33 1) (X α o) ≠
            aux_sym_1850 (w.aux_decl_33 1) (F α o) + (m : ℤ) • ∑ j, ((aux_sym_4709 α o j : ℕ) : ℤ) • w.aux_decl_33 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / aux_sym_4014 α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono h_step_23585 (fun o o' h => ?_) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
