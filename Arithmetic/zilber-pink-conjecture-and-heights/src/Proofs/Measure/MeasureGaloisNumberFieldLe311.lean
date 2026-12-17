module

public import Proofs.Measure.MeasureGaloisNumberFieldLe392
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero51
public import Proofs.Measure.MeasureDistLogLe22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_le_lem_190 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_sum_le_of_finset_lem_10 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_le_lem_190 _ _ _

private theorem card_le_of_alg_hom_lem_2 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : aux_sym_360 L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := MeasureGaloisNs198.number_field_card_eq_zero_lem K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem dist_sum_le_of_alg_hom_lem_2 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (auxDef_5517 w X pos W (pos α))) t)
      (aux_sym_4646 (w.A.res p.1.P) (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * aux_sym_2300 (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, h_step_55692⟩ := card_le_of_alg_hom_lem_2 K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have aux_sym_5417 : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans h_step_55692
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_14050 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one aux_sym_4786]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith [sc.aux_sym_5686]
    linarith [sc.aux_sym_2272, sc.aux_sym_5686]
  have hτ1 : sc.τ ≤ 1 := sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) h_step_14050)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.fld_1969.1
  have h_step_55675 : ∀ {Δ : Type} (Z : aux_sym_1797 → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z aux_sym_5944 => hV.aux_decl_1006 fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact aux_sym_5944 o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold aux_sym_4646
  refine (dist_sum_le_of_finset_lem_10 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : aux_sym_1797 → p.1.ι.range := fun o => ⟨auxDef_7175 p (auxDef_5517 w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : aux_sym_1797 → p.1.ι.range := fun o => ⟨auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o,
    ⟨w.algHomDef_175 1 (X (pos α)) o + w.algHomDef_175 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (auxDef_5517 w X pos W (pos α))) = aux_sym_9505 (w.A.res p.1.P) Z₁ :=
    aux_eq_lem_12077 (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : aux_sym_9505 (w.A.res p.1.P) (fun o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) = aux_sym_9505 (w.A.res p.1.P) Z₂ :=
    aux_eq_lem_12077 (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : aux_sym_297 (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => auxDef_7175 p (auxDef_5517 w X pos W (pos α)) o ≠ auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact le_of_alg_hom_nnreal_lem_2 hG α
  refine dist_le_of_log_card_lem_3 _ (h_step_55675 Z₁ fun o o' hX hW => ?_) (h_step_55675 Z₂ fun o o' hX hW => ?_) hpr hτ2 aux_sym_5417
  · have hs : auxDef_5517 w X pos W (pos α) o = auxDef_5517 w X pos W (pos α) o' := by
      unfold auxDef_5517
      split
      · simp only [AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, auxDef_7175, AuxNs1686.algHomDef_175, hs]
  · apply Subtype.ext
    simp only [Z₂, auxDef_7175, AuxNs1686.algHomDef_175, hX, hW]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
