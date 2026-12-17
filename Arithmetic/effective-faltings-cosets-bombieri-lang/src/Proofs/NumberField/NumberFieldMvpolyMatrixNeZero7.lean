module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Proofs.General.AuxLemmas951
public import Proofs.NumberField.NumberFieldMvpolyMatrix86
public import Proofs.NumberField.NumberFieldMvpolyMatrix87
public import Proofs.Derivation.DerivationMvpolyLocalizationEq4
public import Proofs.General.AuxLeLemmas57
public import Proofs.NumberField.NumberFieldDerivationMvpoly40
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section


noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem ne_zero_of_number_field_mvpoly_lem {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {h_step_17734 : Type} [Fintype h_step_17734] {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ)
    (hD : AuxNs4373 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (m : ℕ)
    (hm : ∀ i ∉ T, aux_sym_5167.V.aux_sym_7037.aux_sym_388 m (aux_sym_6104 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (h_step_15263 : x h_step_10021 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021))
    (hnew : ∀ h : MvPolynomial ι ℤ, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (aux_sym_7037.auxDef_9762 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : matrixDetDef_3 ω o w aux_sym_10735 ν I ≠ 0) :
    MvPowerSeries.constantCoeff (matrixDetDef_3 ω o w aux_sym_10735 ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, aux_sym_5952, hA, hJx, h_step_46070⟩ :=
    AuxNs5524.mvpoly_aeval_ne_zero_of_alg_hom_lem_3 T aux_sym_6104 x hx m hm hcard w h_step_41654 hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.aux_le_lem_9187; omega
  have hs := AuxNs5173.of_mvpoly_alg_hom_lem_22 (aux_sym_6867 := A) hD hgm o aux_sym_10735 h_step_10021 h_step_15263 h_step_9057 hA h_step_46070 ν I
  exact hs.ne_zero_of_mvpoly_localization_lem hw0 hJx hI fun P hP =>
    hnew P (hP.mono (AuxNs5173.aux_le_lem_7141 hm1 hn))

theorem mvpoly_matrix_ne_zero_of_number_field_lem {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {h_step_17734 : Type} [Fintype h_step_17734]
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (hD : AuxNs4373 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (m : ℕ) (hm : ∀ i ∉ T, aux_sym_5167.V.aux_sym_7037.aux_sym_388 m (aux_sym_6104 i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι)
    (h_step_15263 : x h_step_10021 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021))
    (hnew : ∀ h : MvPolynomial ι ℤ, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (aux_sym_7037.auxDef_9762 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_3 ω o w aux_sym_10735 ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (auxDef_1660 ω o w aux_sym_10735 ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (auxDef_1660 ω o w aux_sym_10735 ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, aux_sym_5952, hA, hJx, h_step_46070⟩ :=
    AuxNs5524.mvpoly_aeval_ne_zero_of_alg_hom_lem_3 T aux_sym_6104 x hx m hm hcard w h_step_41654 hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.aux_le_lem_9187; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra aux_sym_8036
    exact hR (Matrix.det_zero_of_column_eq aux_sym_8036 fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := matrixDetDef_3 ω o w aux_sym_10735 ν
  have hs := fun I => AuxNs5173.of_mvpoly_alg_hom_lem_22 (aux_sym_6867 := A) hD hgm o aux_sym_10735 h_step_10021 h_step_15263 h_step_9057 hA h_step_46070 ν I
  have aux_sym_6395 := AuxNs5173.AuxNs302.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).aux_decl_121 hcard aux_sym_5952 hA h_step_46070 (C j))).aux_sym_60
      ((hs (R i)).mul ((hs I₀).aux_decl_121 hcard aux_sym_5952 hA h_step_46070 (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (auxDef_1660 ω o w aux_sym_10735 ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, auxDef_1660]
    rw [AuxNs5173.mvpoly_lem_136 h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at aux_sym_6395
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := aux_sym_6395.ne_zero_of_mvpoly_localization_lem hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (AuxNs5173.aux_le_lem_471 hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end AuxNs3019.AuxNs4389
