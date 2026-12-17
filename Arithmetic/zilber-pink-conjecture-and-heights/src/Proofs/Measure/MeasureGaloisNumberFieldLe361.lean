module
public import Proofs.Measure.MeasureGaloisNumberField338
public import Proofs.Galois.GaloisNumberFieldDist22
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Galois.GaloisNumberFieldDist28

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs1686.dist_sqrt_le_lem_3 (sc sc₁ : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (aux_sym_8806 : κ → AuxStruct14 g Lp) (iA aux_sym_6470 : κ → ℕ) {m0 v₁ q : ℕ} {M v' aux_sym_3147 : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (aux_sym_3147 k)] [NeZero q]
    (hA : ∀ k, aux_sym_3147 k = m0 * M k * v₁) (hq : ∀ k, q = aux_sym_3147 k * v' k)
    (aux_sym_4873 : ∀ k, w.AuxNs3805 sc₁ 1 (aux_sym_3147 k) (g.nnrealFinsetIndicatorDef_9 (iA k) (aux_sym_6470 k))) (JB : ∀ k, w.AuxNs3805 sc σ q ((aux_sym_8806 k).nnrealFinsetIndicatorDef (iA k)))
    (J : ∀ k, w.AuxNs3532 sc (M k) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA k) (aux_sym_6470 k)) ((aux_sym_8806 k).auxDef_13255 (iA k)) τ').aux_sym_3831))
    {ρ : ℝ}
    (h_step_43767 : ∀ k (Y : aux_sym_1797 → aux_sym_8728 w.D q), AuxNs2909 Y →
      dist (((aux_sym_4873 k).Y (fun o => zmodDef_18 (aux_sym_3147 k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ aux_sym_9505 w.W (fun o => auxDef_9061 (aux_sym_3147 k) (v' k) (Y o)))) ⊞₂
          aux_sym_9505 w.W (fun o => zmodDef_25 m0 (M k) v₁ (aux_sym_3147 k) (Y o)))
        (w.aux_sym_8035 (J k) (fun o => zmodDef_208 m0 (M k) (Y o)) ⊞₂ aux_sym_9505 w.W (fun o => auxDef_7646 m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → aux_sym_1797 → aux_sym_8728 w.D q) (hX : AuxNs2909 fun o k => X k o) :
    dist ((w.nnrealFinsetDef aux_sym_4873 (fun k o => zmodDef_18 (aux_sym_3147 k) (X k o)) ⊞₂
          (w.nnrealFinsetDef JB X ⊞₂ aux_sym_9505 w.W (fun o k => auxDef_9061 (aux_sym_3147 k) (v' k) (X k o)))) ⊞₂
        aux_sym_9505 w.W (fun o k => zmodDef_25 m0 (M k) v₁ (aux_sym_3147 k) (X k o)))
      (w.algHomNnrealFinsetDef J (fun k o => zmodDef_208 m0 (M k) (X k o)) ⊞₂ aux_sym_9505 w.W (fun o k => auxDef_7646 m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨h_step_45997, h_step_33693⟩ := aux_iff_lem_1763.1 hX
  have hcone : ∀ k, AuxNs5943 (auxDef_11741 w.toAuxStruct6 (X k)) := fun k => aux_lem_16178 w.toAuxStruct6 (X k)
  have aux_sym_8976 : ∀ k, AuxNs2909 (fun o => zmodDef_18 (aux_sym_3147 k) (X k o)) := fun k =>
    aux_sym_1069.aux_sym_9113 (aux_lem_26697 (hA k) (hq k) (h_step_45997 k))
  have hmid : ∀ k, AuxNs2909 (fun o => zmodDef_208 m0 (M k) (X k o)) := fun k =>
    aux_sym_1069.aux_sym_9113 (aux_lem_32402 (hA k) (hq k) (h_step_45997 k))
  have aux_sym_8343 : ∀ k, (aux_sym_4873 k).Y (fun o => zmodDef_18 (aux_sym_3147 k) (X k o)) ∈ auxDef_11741 w.toAuxStruct6 (X k) := fun k =>
    ⟨((aux_sym_4873 k).fix _ (aux_sym_8976 k)).mono (fun o o' h => congrArg (zmodDef_18 (aux_sym_3147 k)) h), (aux_sym_4873 k).aux_sym_3123 _ (aux_sym_8976 k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ auxDef_11741 w.toAuxStruct6 (X k) := fun k =>
    ⟨(JB k).fix _ (h_step_45997 k), (JB k).aux_sym_3123 _ (h_step_45997 k)⟩
  have h_step_39879 : ∀ k {Δ : Type} (f : aux_sym_8728 w.D q → Δ), aux_sym_9505 w.W (fun o => f (X k o)) ∈ auxDef_11741 w.toAuxStruct6 (X k) :=
    fun k Δ f => ⟨(aux_sym_9660 (W := w.W) ((h_step_33693.1 k).comp f)).mono (fun o o' h => congrArg f h),
      aux_lem_13361 (W := w.W) ((h_step_33693.1 k).comp f)⟩
  have hfm : ∀ k, w.aux_sym_8035 (J k) (fun o => zmodDef_208 m0 (M k) (X k o)) ∈ auxDef_11741 w.toAuxStruct6 (X k) := fun k =>
    (hcone k).aux_sym_4518 (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => zmodDef_208 m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (zmodDef_208 m0 (M k)) h), (J k τ').aux_sym_3123 _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, aux_sym_8728 w.D q → Δ k), AuxNs2970 (fun k o => f k (X k o)) := fun f =>
    _root_.aux_sym_9833.AuxNs2970.aux_lem_11121 h_step_33693 (fun k o o' h => congrArg (f k) h)
  have aux_sym_903 : ∀ {Δ : κ → Type} (f : ∀ k, aux_sym_8728 w.D q → Δ k),
      aux_sym_9505 w.W (fun o k => f k (X k o)) = aux_sym_4518 Finset.univ (fun k => aux_sym_9505 w.W (fun o => f k (X k o))) := fun f =>
    (finset_eq_lem_162 w.toAuxStruct6 (V := fun k o => f k (X k o)) (hind f) (fun k => (h_step_33693.1 k).comp (f k))).symm
  rw [aux_sym_903 (fun k x => auxDef_9061 (aux_sym_3147 k) (v' k) x), aux_sym_903 (fun k x => zmodDef_25 m0 (M k) v₁ (aux_sym_3147 k) x),
    aux_sym_903 (fun k x => auxDef_7646 m0 (M k) (v₁ * v' k) x)]
  unfold AuxNs1686.nnrealFinsetDef AuxNs1686.algHomNnrealFinsetDef
  have hT := fun k => h_step_39879 k (auxDef_9061 (aux_sym_3147 k) (v' k))
  have hC := fun k => h_step_39879 k (zmodDef_25 m0 (M k) v₁ (aux_sym_3147 k))
  have hR := fun k => h_step_39879 k (auxDef_7646 m0 (M k) (v₁ * v' k))
  have h_step_34827 := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have h_step_770 := fun k => (hcone k).box _ (aux_sym_8343 k) _ (h_step_34827 k)
  rw [finset_eq_lem_91 w.toAuxStruct6 h_step_33693 _ _ hfb hT, finset_eq_lem_91 w.toAuxStruct6 h_step_33693 _ _ aux_sym_8343 h_step_34827,
    finset_eq_lem_91 w.toAuxStruct6 h_step_33693 _ _ h_step_770 hC, finset_eq_lem_91 w.toAuxStruct6 h_step_33693 _ _ hfm hR]
  have hsq := dist_finset_eq_lem_8 w.toAuxStruct6 h_step_33693 _ _ (fun k => (hcone k).box _ (h_step_770 k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => h_step_43767 k (X k) (h_step_45997 k)
  rcases isEmpty_or_nonempty κ with he | aux_sym_8036
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := aux_sym_8036
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end aux_sym_9833.Field.AuxNs305
