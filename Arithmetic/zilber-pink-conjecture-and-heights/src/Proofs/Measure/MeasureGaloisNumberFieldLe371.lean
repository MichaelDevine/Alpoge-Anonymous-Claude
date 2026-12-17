module
public import Proofs.Measure.MeasureContinuousExpLe2
public import Proofs.General.LogNnrealLe15
public import Proofs.Measure.MeasurableMeasureExp16
public import Proofs.Measure.MeasurableMeasureIntegrableLe86
public import Proofs.Measure.MeasurableContinuousLogLt2
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasureGaloisNumberFieldNe13
public import Proofs.Measure.MeasureGaloisNumberField262
public import Proofs.Measure.MeasureGaloisNumberFieldNe11
public import Proofs.Measure.MeasureGaloisNumberFieldLe353
public import Proofs.Measure.MeasureGaloisNumberFieldLe362
public import Proofs.Measure.MeasurableMeasureGalois16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs4016
open aux_sym_9833.AuxNs38

section complexDistDef_7
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA aux_sym_6470 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem aux_le_lem_1716 (h_step_51115 : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  aux_sym_9833.AuxNs4016.aux_le_lem_1716 h_step_51115.1

theorem aux_le_lem_10128 (h_step_51115 : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  aux_sym_9833.AuxNs4016.aux_le_lem_10128 h_step_51115.1

theorem of_nnreal_card_lem_7 (h_step_51115 : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, AuxNs5949 (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    AuxNs2219 ω S (2 * m) a :=
  aux_sym_9833.AuxNs4016.of_nnreal_card_lem_7 h_step_51115.1 hc hst hle

theorem aux_lem_2409 (h_step_51115 : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd)
    (hT : ExpStruct4 g Lp m (2 ^ h) k wd r iA aux_sym_6470) (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (aux_decl_55 (2 ^ h) (h_step_5853 x).2 (logFinsetSumDef_17 m k wd (r (h_step_5853 x).1) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_step_40688, h_step_109⟩ := aux_le_lem_1716 h_step_51115
  have h_step_45511 : 0 ≤ wd := le_trans (by positivity) h_step_40688
  have h_step_6812 : 0 ≤ 200 * ℓ := by linarith [h_step_51115.1.fld_1188]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_42719 := aux_le_lem_10128 h_step_51115
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_step_42719
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_step_37358 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_13102 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_step_37358]; refine le_trans (le_of_eq ?_) h_step_42719; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_step_38439 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m)) ≤ 1 := by
      unfold aux_decl_55; exact min_le_left _ _
    simpa using this
  have h_step_43678 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact h_step_109
  have aux_sym_8200 := AuxNs1686.AuxNs346.aux_decl_100 (w := w) h_step_51115.aux_sym_2732 (n := 2 * m) (A := 2 ^ h) h_step_43678 (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd (r α) μ i / logDef_8 (aux_sym_6783 m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => aux_sym_9833.AuxNs4016.aux_lem_18960 hT α a) h_step_38439
    (h_step_51115.aux_le_lem_10203 hq h_step_51115.aux_le_lem_85 _).1 H
  have hst : AuxNs2219 ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (aux_decl_55 (2 ^ h) x.1 (logFinsetSumDef_17 m k wd (r x.2) μ i / logDef_8 (aux_sym_6783 m))).toNNReal) := by
    refine of_nnreal_card_lem_7 h_step_51115 ?_ (fun _ _ x => aux_sym_9833.AuxNs4016.aux_lem_18960 hT x.2 x.1)
      (fun P x => h_step_38439 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have aux_sym_8919 := AuxNs2014.of_nnreal_lem_448 (w := w) ((Equiv.prodComm _ _).trans h_step_5853.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (aux_decl_55 (2 ^ h) (h_step_5853 x).2 (logFinsetSumDef_17 m k wd (r (h_step_5853 x).1) μ i / logDef_8 (aux_sym_6783 m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) aux_sym_8200
  refine AuxNs2014.of_nnreal_lem_234 aux_sym_8919 ?_ ?_
  · rw [h_step_37358]
  · rw [h_step_13102]

theorem card_lem_137 (h_step_51115 : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd)
    (hT : ExpStruct4 g Lp m (2 ^ h) k wd r iA aux_sym_6470) (h_step_5853 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_step_40688, h_step_109⟩ := aux_le_lem_1716 h_step_51115
  have h_step_45511 : 0 ≤ wd := le_trans (by positivity) h_step_40688
  have h_step_47870 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [h_step_51115.1.fld_1188])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_step_42719 := aux_le_lem_10128 h_step_51115
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_step_5853, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_13102 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_step_42719
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ h_step_109
  have hsg := AuxNs1686.AuxNs346.sum_of_nnreal_card_lem (w := w) h_step_51115.aux_sym_2732 (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (auxDef_5223 hT (h_step_5853 x).1 (h_step_5853 x).2 (h_step_5853 x).1.isLt).nnrealFinsetIndicatorDef Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => aux_sym_9833.AuxNs4016.aux_lem_17506 hT (h_step_5853 x).1 (h_step_5853 x).2)
    (fun x _ d μ => by exact_mod_cast aux_sym_9833.AuxNs4016.aux_le_lem_8718 _ Lp d μ)
    (h_step_51115.aux_le_lem_10203 hq h_step_51115.aux_le_lem_85 σ).1 H
  refine AuxNs2014.of_nnreal_lem_234 hsg ?_ ?_
  · rw [hsum]
  · rw [h_step_13102]

end complexDistDef_7

end AuxNs4016

end aux_sym_9833.Field.AuxNs305
