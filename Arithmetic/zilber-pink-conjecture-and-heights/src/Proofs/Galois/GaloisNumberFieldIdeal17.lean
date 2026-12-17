module
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Galois.GaloisNumberFieldIdeal13
public import Proofs.Galois.GaloisNumberFieldAlgHomLe54
public import Proofs.Galois.GaloisNumberFieldRingHom5
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Galois.GaloisNumberFieldDist29
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Galois.GaloisNumberFieldNnrealEq8
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Galois.GaloisNumberFieldDistEq16
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

namespace GaloisNumberFieldNs50

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_2438 (h : AuxStruct6 L) : AuxNs5943 {x : h.W.M.F | AuxNs3846 x} where
  zero := by
    have h0 : AuxNs3846 (aux_sym_9505 h.W (fun _ : aux_sym_1797 => ())) := aux_lem_13361 ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.aux_lem_1820).2.2 0 _ h0
    rwa [aux_sym_10020.nnreal_eq_zero_lem_2] at this
  smul c x hx := (h.toExt.aux_lem_1820).2.2 c x hx
  box x hx y hy := (h.toExt.aux_lem_1820).2.1 x y hx hy

def auxDef_10805 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {h_step_2921 : σ → Type}
  [∀ α, Fintype (h_step_2921 α)]

def aux_sym_2394 (w : AuxNs1686 L) (aux_sym_5829 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × h_step_2921 α :=
  (Ideal.Quotient.mk 𝔫 (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (p.1 α)), auxDef_12181 (Ω α) (p.1 α), p.2 α)

theorem aux_lem_16777 (w : AuxNs1686 L) (aux_sym_5829 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : aux_sym_1797 → (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α)} (hE : AuxNs2909 E) :
    AuxNs2970 fun α ω => aux_sym_2394 w aux_sym_5829 𝔫 Ω α (E ω) := by
  have h1 : AuxNs2909 fun ω α => ((E ω).1 α, (E ω).2 α) := aux_sym_1069.aux_lem_17925 hE (auxDef_10805 _ _)
  have h2 : AuxNs2970 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((aux_iff_lem_1763 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact aux_lem_30452 h2 fun α (p : aux_sym_8728 w.D (q α) × h_step_2921 α) =>
    (Ideal.Quotient.mk 𝔫 (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) p.1), auxDef_12181 (Ω α) p.1, p.2)

theorem of_nnreal_lem_82 (w : AuxNs1686 L) (aux_sym_5829 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    AuxStruct273 (fun E : aux_sym_1797 → (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α) =>
      aux_sym_4646 w.W (fun α ω => aux_sym_2394 w aux_sym_5829 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => aux_sym_2394 w aux_sym_5829 𝔫 Ω α (E ω) := fun α => hE.1.comp (aux_sym_2394 w aux_sym_5829 𝔫 Ω α)
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (hL α)]
    rfl
  · exact (aux_lem_2438 w.toAuxStruct6).aux_sym_4518 fun α _ =>
      (aux_lem_2438 w.toAuxStruct6).smul _ _ (aux_lem_13361 (hE.1.comp (aux_sym_2394 w aux_sym_5829 𝔫 Ω α)))

theorem of_nnreal_lem_318 (w : AuxNs1686 L) (aux_sym_5829 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : aux_sym_1797 → (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α)} (hE : AuxNs2909 E) :
    AuxNs6591 w.toAuxStruct6 (aux_sym_4646 w.W (fun α ω => aux_sym_2394 w aux_sym_5829 𝔫 Ω α (E ω)) s) :=
  of_nnreal_lem_165 _ (aux_lem_16777 w aux_sym_5829 𝔫 Ω hE) s

theorem finset_lem_19 (w : AuxNs1686 L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, AuxNs3846 (u k) ∧ aux_sym_34 (Z k) (u k)) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.aux_lem_6289
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 (x := u) hu
  exact finset_eq_lem_45 hK u hmem

theorem aux_le_lem_4271 {N k A β T aux_sym_9065 ε aux_sym_3442 z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((aux_sym_9065 + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((aux_sym_9065 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * aux_sym_9065 * ε * aux_sym_3442 * √z)) :
    N * (A - k * (β / T) - k * (400 * aux_sym_9065 * ε * aux_sym_3442 * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((aux_sym_9065 + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((aux_sym_9065 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end GaloisNumberFieldNs50

theorem aux_lem_21055 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : expNnrealDef_4 L) :
    distLogSqrtDef_2 L := by
  obtain ⟨c₀, h_step_5293⟩ := log_sqrt_lem L hH (aux_sym_4519 hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g h_step_4520 aux_sym_5829 σ _ _ h_step_52940 S h_step_24276 hi h_step_26655 q _ z hq hqz h_step_36618 J R D ε h_step_48060 hR1 h_step_50127 h_step_30293 hε0 aux_sym_3785 Ω h_step_12600
    h_step_27604 Ps h_step_54952 π 𝔫 hπ s aux_sym_3442 hs h_step_35520 h_step_35554 N h_step_38920 h_step_11470 h_step_2921 _ _ _ h_step_10300 X Rx hU ν hνs h_step_47822
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_step_19645 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 ≤ sc.T := by linarith
  have h_step_39800 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ aux_sym_9572
  have h_step_49283 : sc.T ^ max c₀ 12 ≤ g.β := h_step_4520.1.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans h_step_39800 h_step_49283
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_step_39800 h_step_38920
  have h_step_3412 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_20228 : w.AuxNs3444 c₀ sc g := AuxNs1686.AuxNs3444.mono w hc0 h_step_4520
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := le_trans (le_self_pow₀ h_step_18879 (by norm_num)) h_step_4520.2.2.2
  have h_step_3134 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ aux_sym_9572 hc0
  have h_step_36626 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_step_17974 hc0
  have aux_sym_2439 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_step_36626 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
  have h_step_54680 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_step_3134 (Nat.cast_nonneg _)) (h_step_27604 α)
  have h_step_16183 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 aux_sym_9572
  have h_step_26254 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_step_49552 sc.aux_sym_10381
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have aux_sym_9303 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_step_26254)]
    exact h_step_26254
  have h_step_18551 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le h_step_16183 aux_sym_9303
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := AuxNs5885.aux_sym_189 w h_step_48060
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (Ext.IsRat.aux_sym_256).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold AuxNs1686.nnrealFinsetDef
        rw [Finset.univ_eq_empty, finset_eq_zero_lem_4]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.aux_sym_9065 * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [aux_eq_zero_lem_1596 w.toAuxStruct6 ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have aux_sym_6640 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have h_step_18726 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have aux_sym_1386 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg aux_sym_1386)) (hqz α)
  have h_step_2909 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_38920
  set sM : aux_sym_360 L → ℝ := fun p => min (aux_sym_3442 p) (g.β * sc.T) with h_step_17561
  have h_step_44186 : ∀ p, 0 ≤ sM p := fun p => le_min (h_step_35554 p) (by linarith)
  have h_step_17475 : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have h_step_8774 : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (h_step_35520 α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let aux_sym_7616 : (aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) → w.W.M.F := fun E => w.nnrealFinsetDef J fun α ω => E ω α
  let tt : aux_sym_360 L → (aux_sym_1797 → (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α)) → w.W.M.F := fun p E =>
    aux_sym_4646 w.W (fun α ω => GaloisNumberFieldNs50.aux_sym_2394 w aux_sym_5829 (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : aux_sym_360 L → ℝ := fun p => ∑ α, ((S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : aux_sym_360 L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have h_step_2030 : ∀ p : aux_sym_360 L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (aux_sym_1797 → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, AuxNs2909 G → AuxNs3846 (r G)) ∧ (p ∈ Ps → ∀ (E : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α))
        (E' : aux_sym_1797 → ∀ α, h_step_2921 α) (G : aux_sym_1797 → Θ), AuxNs2909 (aux_sym_352 (aux_sym_352 E E') G) →
        γ p ≤ (w.aux_sym_195 p).b (aux_sym_7616 E) ((w.aux_sym_195 p).aux_sym_344 (tt p (aux_sym_352 E E') ⊞₂ r G)) ∧
        aux_sym_2804 (tt p (aux_sym_352 E E') ⊞₂ r G) ≤ ϱ p ∧ aux_sym_2804 (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, aux_sym_5293, h_step_23650, h_step_269, h_step_32601, h_step_42977, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have aux_sym_8036 : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_8036
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have h_step_28807 : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right h_step_3134 (by positivity)) (hnorm α)
      have h_step_48692 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg aux_sym_4786 _) hrp) (h_step_28807 α)
      obtain ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, hm⟩ := h_step_5293 w sc g h_step_20228 aux_sym_5829 σ h_step_52940 S h_step_24276 hi h_step_26655 q z aux_sym_2439 hqz h_step_36618 J Ω
        h_step_12600 h_step_48692 h_step_54680 p (h_step_54952 p hp) (π p) hι aux_sym_5293 h_step_23650 h_step_269 (𝔫 p) h_step_32601 h_step_42977 h_step_28807 (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => h_step_8774 α p) (h_step_44186 p) (h_step_17475 p) h_step_2921 h_step_10300
      exact ⟨Θ, aux_sym_7635, aux_sym_4725, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => aux_sym_9332 g',
        fun _ _ => (GaloisNumberFieldNs50.aux_lem_2438 w.toAuxStruct6).zero, fun h => absurd h hp⟩
  choose Θ h_step_43354 iN r hr hr0 hm using h_step_2030
  let _ : ∀ p, Fintype (Θ p) := h_step_43354
  have _ : ∀ p, Nonempty (Θ p) := iN
  let aux_sym_2741 : Fin N → aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α) := fun i ω α => X (α, i) ω
  let h_step_16142 : Fin N → aux_sym_1797 → ∀ α, h_step_2921 α := fun i ω α => Rx (α, i) ω
  let aux_sym_2971 : (∀ k : σ × Fin N, aux_sym_8728 w.D (q k.1) × h_step_2921 k.1) ≃
      (Fin N → (∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω) := aux_sym_1069.aux_lem_17925 hU aux_sym_2971
  have h_step_22528 := (aux_iff_lem_1763 (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := fun k => ((aux_sym_3104 (E := X k) (E' := Rx k)).1 (h_step_22528.1 k)).1
  have h_step_13830 : ∀ p ∈ Ps, ν.n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun i => tt p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) := by
    intro p hp
    rw [h_step_47822 p hp]
    congr 1
    refine GaloisNumberFieldNs50.finset_lem_19 w h_step_22528.2 _ fun k => ⟨?_, ?_⟩
    · exact (GaloisNumberFieldNs50.aux_lem_2438 w.toAuxStruct6).smul _ _ (aux_lem_13361 ((h_step_22528.1 k).1.comp
        fun pr : aux_sym_8728 w.D (q k.1) × h_step_2921 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) pr.1), auxDef_12181 (Ω k.1) pr.1, pr.2)))
    · refine (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 ((h_step_22528.1 k).1.comp
        fun pr : aux_sym_8728 w.D (q k.1) × h_step_2921 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) pr.1), auxDef_12181 (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_step_20499 : w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X = aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i) := by
    refine GaloisNumberFieldNs50.finset_lem_19 w h_step_22528.2 _ fun k => ⟨(J k.1).aux_sym_3123 (X k) (h_step_6856 k), ?_⟩
    exact ((J k.1).fix (X k) (h_step_6856 k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_step_51467 : Eqv aux_sym_7616 := by
    intro g' E hE
    show g' • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_step_34274 : ∀ E, AuxNs2909 E → AuxNs3846 (aux_sym_7616 E) := fun E hE =>
    (GaloisNumberFieldNs50.aux_lem_2438 w.toAuxStruct6).aux_sym_4518 fun α _ =>
      (J α).aux_sym_3123 _ ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ aux_sym_9572
    nlinarith
  have aux_sym_4691 : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, h_step_40754⟩ := aux_sym_182 w (aux_lem_15449 w.toAuxStruct6) Θ Ps aux_sym_7616 h_step_51467 h_step_34274 (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => h_step_48060 (fun α ω => E ω α) hE) (fun E hE => card_le_of_nnreal_lem_2 w sc aux_sym_5829 J (fun α ω => E ω α) hE) tt
    (fun p => GaloisNumberFieldNs50.of_nnreal_lem_82 w aux_sym_5829 (𝔫 p) Ω _) (fun p E hE => GaloisNumberFieldNs50.of_nnreal_lem_318 w aux_sym_5829 (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    h_step_3412 aux_sym_2741 h_step_16142 hUs ν hνs h_step_13830
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := log_le_of_exp_lem_6 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (aux_sym_9065 := w.aux_sym_9065) hN1 hR1 h_step_49552 h_step_18879 h_step_45000 h_step_26254 aux_sym_6640 hε0 rfl
  have h_step_10907 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_step_16183 h_step_19645
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_step_18551 h_step_19645
  have hper : ∀ p ∈ Ps, w.logCardDef_9 p * ((N : ℝ) * ∑ α, ((S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.aux_sym_9065 * ε * aux_sym_3442 p * Real.sqrt z)) ≤ w.logCardDef_9 p * (N * (γ p - ((w.aux_sym_9065 + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.aux_sym_9065 + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.logCardDef_9 p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := aux_le_lem_5640 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (aux_sym_3442 := aux_sym_3442 p) (δ := 1 / (N * sc.T ^ 5)) (aux_sym_9065 := w.aux_sym_9065) h_step_49552 h_step_18879 h_step_45000 aux_sym_6640 h_step_52940
      h_step_18726 h_step_36618 hε0 aux_sym_3785 h_step_2909 h_step_11470 aux_sym_4691 le_rfl (h_step_35554 p) rfl
    have e1 : ∑ α, ((S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.aux_sym_9065 * ε * aux_sym_3442 p * Real.sqrt z) =
        ∑ α, (S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.aux_sym_9065 * ε * aux_sym_3442 p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have aux_sym_7858 : ϱ p = 10 * min (aux_sym_3442 p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, aux_sym_7858]
    exact mul_le_mul_of_nonneg_left (GaloisNumberFieldNs50.aux_le_lem_4271 hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans h_step_10907) (by linarith), ?_, ?_⟩
  · rw [h_step_20499]
    exact hy2.trans aux_sym_3185
  · have h_step_33036 : (N : ℝ) * (D - ∑ p ∈ Ps, w.logCardDef_9 p * ∑ α, ((S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.aux_sym_9065 * ε * aux_sym_3442 p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.logCardDef_9 p *
          ((N : ℝ) * ∑ α, ((S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.aux_sym_9065 * ε * aux_sym_3442 p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h_step_33036]
    linarith

end aux_sym_9833.Field.AuxNs305
