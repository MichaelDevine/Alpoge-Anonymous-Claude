module
public import Proofs.Measure.MeasureGaloisNumberField322
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberFieldLe376
public import Proofs.Measure.MeasureGaloisNumberField276
public import Proofs.Measure.MeasureGaloisNumberFieldLe365
public import Proofs.Measure.MeasureGaloisNumberFieldBijective3
public import Proofs.Measure.MeasureGaloisNumberFieldLe420
public import Proofs.Measure.MeasureGaloisNumberFieldLe361
public import Proofs.Measure.MeasureGaloisNumberField352
public import Proofs.Galois.GaloisNumberFieldAlgHom42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace aux_sym_7425

def auxDef_3640 (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) : w.W.M.F :=
  (w.nnrealFinsetDef (fun i : κ × Fin D.N => D.aux_sym_4873 i.1) (fun i o => zmodDef_18 (aux_sym_3147 i.1) (X i o)) ⊞₂
      (w.nnrealFinsetDef (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ aux_sym_9505 w.W (fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)))) ⊞₂
    aux_sym_9505 w.W (fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o))

end aux_sym_7425

open Classical in
theorem aux_sym_7425.dist_exp_eq_zero_lem (hH : expNnrealDef_4 L) (hR : zmodDistExpDef L) (h_step_17198 : galoisNumberFieldAlgHomDef_7 L) :
    ∃ cG : ℕ, ∀ {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_3147 : κ → ℕ}
      [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753, AuxNs2909 (fun o i => X i o) →
    ∃ (ŷ aux_sym_4990 : w.W.M.F) (aux_sym_2771 : Type) (_ : Fintype aux_sym_2771) (Z : aux_sym_1797 → aux_sym_2771),
      AuxNs2909 (fun o => ((fun i => X i o), Z o)) ∧
      AuxNs3846 ŷ ∧ ŷ.aux_sym_181 = 0 ∧ aux_sym_34 (fun o i => X i o) ŷ ∧
      dist (D.auxDef_3640 X) ŷ ≤ (D.aux_sym_5316.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      AuxNs3846 aux_sym_4990 ∧ aux_sym_4990.aux_sym_181 = 0 ∧ aux_sym_34 Z aux_sym_4990 ∧
      w.aux_sym_49 aux_sym_4990 (D.aux_sym_5316.T ^ cG) (D.g.β * D.aux_sym_5316.T ^ cG) (D.aux_sym_5316.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.aux_sym_195 p).b (ŷ ⊞₂ aux_sym_4990) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.aux_sym_1782 i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.aux_sym_5316.T) ∧
      aux_sym_6129 (ŷ ⊞₂ aux_sym_4990) (D.aux_sym_3981 X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.aux_sym_1782 i.1)) +
        Fintype.card κ * D.N / D.aux_sym_5316.T ∧
      aux_sym_2804 (ŷ ⊞₂ aux_sym_4990) ^ 2 ≤ D.aux_sym_5316.T ^ 9 := by
  obtain ⟨aux_sym_6769, hC⟩ := AuxNs4346.log_lem_11 h_step_17198
  obtain ⟨cF, hF⟩ := AuxNs4346.aux_lem_18220 hH hR
  obtain ⟨aux_sym_2291, aux_sym_5952⟩ := AuxNs4346.aux_lem_5180 hH (max (max aux_sym_6769 cF) 20)
  refine ⟨max (max aux_sym_2291 (4 * max (max aux_sym_6769 cF) 20 + 4)) (max aux_sym_6769 cF), ?_⟩
  intro w c c₁ k κ _ _ aux_sym_3147 _ aux_sym_9753 _ D aux_sym_4071 hk hc X hX
  set a := max (max aux_sym_6769 cF) 20 with h_step_6211
  have h_step_15598 : aux_sym_2291 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) aux_sym_4071
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) aux_sym_4071
  have h_step_43568 : aux_sym_6769 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) aux_sym_4071
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) aux_sym_4071
  have h_step_36177 : 20 ≤ a := le_max_right _ _
  have aux_sym_10452 : aux_sym_6769 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := AuxNs4346.aux_lem_4120 D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := AuxNs4346.aux_exists_lem_481 D a h_step_36177 ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, h_step_53037, -, -, aux_sym_7598, h_step_2664⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.fld_2165.2.1
  have h_step_20937 : s.Y = D.sc.Y := hsY.trans D.fld_2165.2.2.2.1
  have h_step_27866 : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨aux_sym_4873, JB, h_step_9553, J, h_step_46070, hJB⟩ := aux_sym_5952 D h_step_15598 hk hc s s₁ hs h₁
  have h_step_43767 := AuxNs4346.dist_le_lem_384 D h_step_36177 hs h₁ hU aux_sym_4873 JB h_step_9553 J
  have h_step_20499 := AuxNs1686.dist_sqrt_le_lem_3 (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.aux_sym_8806 i.1)
    (fun i => D.iA i.1) (fun i => D.aux_sym_6470 i.1) (m0 := w.m0) (v₁ := D.v₁) (q := aux_sym_9753) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (aux_sym_3147 := fun i => aux_sym_3147 i.1)
    (fun i => by rw [D.fld_1219 i.1]; simp only [aux_sym_7425.M, aux_sym_7425.N₀]; ring) (fun i => D.fld_713 i.1)
    (fun i => aux_sym_4873 i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => h_step_43767 i.1 Y hY) X hX
  obtain ⟨aux_sym_2771, h_step_42604, Z, aux_sym_4990, hXZ, h_step_7053, h_step_23585, h_step_34918, h_step_50624, h_step_2522, hSn, hSA, h_step_43592⟩ :=
    hC D h_step_43568 hk hc s hsn' h_step_20937 h_step_53037 (AuxNs1686.AuxNs3444.mono w aux_sym_10452 h_step_2664) J X hX
  have h_step_36154 := hF D hcF hk hc s hsn' h_step_20937 h_step_53037 (AuxNs1686.AuxNs3444.mono w haF h_step_2664) J X hX
  obtain ⟨h_step_18367, h_step_50446, aux_sym_8175, h_step_16070⟩ := AuxNs4346.aux_eq_zero_lem_342 D (by omega) hk h_step_53037 J X hX
  have hswap := AuxNs1686.aux_eq_lem_313 w (fun i : κ × Fin D.N => J i.1) (AuxNs4346.auxDef_14257 D X)
    (fun i o => D.auxDef_2719 X i o) Z aux_sym_4990 h_step_7053 h_step_23585 ⟨h_step_34918, h_step_2522⟩
  have h_step_49552 : (100 : ℝ) ≤ D.aux_sym_5316.T := D.aux_sym_5316.aux_sym_5686
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.aux_sym_5316.T ^ 5)⁻¹ := by
    rw [h_step_27866, aux_sym_7598, h_step_53037]
    have h_step_31216 : 0 < D.aux_sym_5316.T ^ a := by positivity
    have aux_sym_5406 : D.aux_sym_5316.T ^ 8 ≤ D.aux_sym_5316.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.aux_sym_5316.T ^ 2) * D.aux_sym_5316.T ^ 5 ≤ D.aux_sym_5316.T ^ 8 := by
      have : 50 + 50 * D.aux_sym_5316.T ^ 2 ≤ D.aux_sym_5316.T ^ 3 := by nlinarith
      calc (50 + 50 * D.aux_sym_5316.T ^ 2) * D.aux_sym_5316.T ^ 5 ≤ D.aux_sym_5316.T ^ 3 * D.aux_sym_5316.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.aux_sym_5316.T ^ 8 := by ring
    rw [show 50 * (D.aux_sym_5316.T ^ a)⁻¹ + 50 * (D.aux_sym_5316.T ^ 2 * (D.aux_sym_5316.T ^ a)⁻¹) =
        (50 + 50 * D.aux_sym_5316.T ^ 2) / D.aux_sym_5316.T ^ a by ring, div_le_iff₀ h_step_31216, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (AuxNs4346.auxDef_14257 D X) ⊞₂
      aux_sym_9505 w.W (fun o i => D.auxDef_2719 X i o), aux_sym_4990, aux_sym_2771, h_step_42604, Z, hXZ, h_step_18367, h_step_50446, aux_sym_8175, ?_, h_step_34918, h_step_50624, h_step_2522,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.auxDef_3640 X = (w.nnrealFinsetDef (fun i : κ × Fin D.N => aux_sym_4873 i.1) (fun i o => zmodDef_18 (aux_sym_3147 i.1) (X i o)) ⊞₂
          (w.nnrealFinsetDef (fun i : κ × Fin D.N => JB i.1) X ⊞₂ aux_sym_9505 w.W (fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)))) ⊞₂
        aux_sym_9505 w.W (fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)) := by
      simp only [aux_sym_7425.auxDef_3640, AuxNs1686.nnrealFinsetDef, h_step_46070, hJB]
    rw [e1]
    refine h_step_20499.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact h_step_43592 p hp
  · rw [hswap]
    have h := AuxNs1686.log_card_le_lem_105 w (fun i : κ × Fin D.N => J i.1) (AuxNs4346.auxDef_14257 D X)
      (fun i o => D.auxDef_2719 X i o) Z aux_sym_4990 h_step_7053 h_step_23585 ⟨h_step_34918, h_step_2522⟩ D.N₀ (θ := 1 / s.T) h_step_36154
    clear hC hF aux_sym_5952 h_step_43767 h_step_20499
    rw [h_step_53037] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, AuxNs1686.aux_lem_13924 w (fun i : κ × Fin D.N => J i.1) (AuxNs4346.auxDef_14257 D X)
      (fun i o => D.auxDef_2719 X i o) Z aux_sym_4990 h_step_7053 h_step_23585 ⟨h_step_34918, h_step_2522⟩]
    have h0 := aux_sym_6881 aux_sym_4990
    have h_step_21241 : aux_sym_2804 aux_sym_4990 ^ 2 ≤ D.aux_sym_5316.T ^ 8 := by
      calc aux_sym_2804 aux_sym_4990 ^ 2 ≤ (D.aux_sym_5316.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.aux_sym_5316.T ^ 8 := by ring
    linarith

end aux_sym_9833.Field.AuxNs305
