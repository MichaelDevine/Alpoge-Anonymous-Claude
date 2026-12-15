module
public import Proofs.LinearRecurrence.LinearRecurrenceLagrangeLagrangeCoeffNatDeg
public import Proofs.CombinatoricsGraph.LocCoreArithmeticNs3732
public import Proofs.ArtinGalois.LocMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc.LinearRecurrencePointNs
open Polynomial
open LinearRecurrenceLagrangeNs (coeff_sum_lt_of_nat_deg_lem linear_recurrence_eq_of_coeff_lem_2 coeff_eq_of_nat_deg_lem_60 deriv_prod_mem_lem_2
  prod_ne_zero_of_inj_lem_2 coeff_ne_zero_of_prod_lem card_nat_deg_prod_mem_lem_2)

section h_step_hyp_31918
variable {B : Type} [CommRing B]

open Classical in
def linearRecurrenceDef_44 (m a : B[X]) : B := if hm : m.Monic then (mvpolyPolyMatrixDef_140 hm a).trace else 0

open Classical in
def injSumProdDef (m a : B[X]) : B[X] := if hm : m.Monic then (mvpolyPolyMatrixDef_140 hm a).charpoly else 0

theorem sum_prod_eq_of_inj_lem_4 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (linearRecurrenceDef_44 m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (injSumProdDef m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [linearRecurrenceDef_44, injSumProdDef, dif_pos hm, dif_pos hm]
  exact sum_prod_eq_of_inj_lem_8 hm a χ ρ hρ hm'

theorem coprime_prop_of_coeff_lem {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((injSumProdDef m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [injSumProdDef, dif_pos hm] at h
  exact coprime_prop_of_coeff_lem_2 a (matrix_eq_zero_lem_142 hm a) χ h

theorem linear_recurrence_prop_lem_174 (Φ : CoreArithmeticNs3732 B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.witt_subspace_eq_of_mvpoly_poly_lem.F b m) (h₂ : Φ.witt_subspace_eq_of_mvpoly_poly_lem.F b a) :
    Φ.F (CoreArithmeticNs3732.combinatoricsGraphDef_536 b) (linearRecurrenceDef_44 m a) ∧ Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (CoreArithmeticNs3732.combinatoricsGraphDef_536 b) (injSumProdDef m a) := by
  rw [linearRecurrenceDef_44, injSumProdDef, dif_pos hm, dif_pos hm]
  exact ⟨Φ.sum_prop_of_witt_card_lem hm h₁ h₂, Φ.combinatorics_graph_prop_lem_320 hm h₁ h₂⟩

end h_step_hyp_31918

section ArtinGaloisNs2698
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : ArtinGaloisNs950 B η ζ)

def linearRecurrenceDef_104 (i : ζ) : B[X] := injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.θ i)

def derivDef_28 (i : ζ) : B[X] := (derivative (linearRecurrenceDef_104 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def derivCoeffProdDef_2 : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (injSumProdDef 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (derivative (𝒞.witt_subspace_eq_lem_2366 i))).coeff 0) *
    (∏ i, (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 𝒞 i)).coeff 0) *
    (∏ i, (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).coeff 0) * linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂)

theorem deriv_coeff_dvd_lem :
    𝒞.D ∣ derivCoeffProdDef_2 𝒞 k₂ ∧ 𝒞.vp ∣ derivCoeffProdDef_2 𝒞 k₂ ∧ 𝒞.β ∣ derivCoeffProdDef_2 𝒞 k₂ ∧
      (injSumProdDef 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ derivCoeffProdDef_2 𝒞 k₂ ∧
      (∀ i, (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (derivative (𝒞.witt_subspace_eq_lem_2366 i))).coeff 0 ∣ derivCoeffProdDef_2 𝒞 k₂) ∧
      (∀ i, (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 𝒞 i)).coeff 0 ∣ derivCoeffProdDef_2 𝒞 k₂) ∧
      (∀ i, (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).coeff 0 ∣ derivCoeffProdDef_2 𝒞 k₂) ∧
      linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂) ∣ derivCoeffProdDef_2 𝒞 k₂ := by
  unfold derivCoeffProdDef_2
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem separable_prop_lem_28 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (derivCoeffProdDef_2 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.witt_subspace_eq_lem_2366 i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := deriv_coeff_dvd_lem 𝒞 k₂
  have hd : ∀ x, x ∣ derivCoeffProdDef_2 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_prop_of_coeff_lem hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_prop_of_coeff_lem (h_norm_le_hyp_160 i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem linear_recurrence_ne_zero_lem_26 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.ConvexMeasureNs1308 χ A E) (hg : S.GeneralPosition k₂) : χ (derivCoeffProdDef_2 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨coreArithmeticDef_2922, matrixLinearDef_1624, prop_fld_1720, convexMeasureDef_216, ge, h_step_hyp_49386⟩ := hg
  have h4 : χ ((injSumProdDef 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 hW _ χ S.inj.1 S.prod_mem_of_submodule_lem_12.1).2 fun a => by
      rw [deriv_prod_mem_lem_2 χ S.prod_mem_of_submodule_lem_12.1 a]
      exact prod_ne_zero_of_inj_lem_2 S.inj.1 a
  have h5 : ∀ i, χ ((injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (derivative (𝒞.witt_subspace_eq_lem_2366 i))).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) _ χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 fun σ => by
      rw [deriv_prod_mem_lem_2 χ (S.prod_mem_of_submodule_lem_12.2 i) σ]
      exact prod_ne_zero_of_inj_lem_2 (S.inj.2 i) σ
  have core_arithmetic_eq_lem_23628 : ∀ i, χ ((injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) _ χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 fun σ => by
      have hd := deriv_prod_mem_lem_2 χ (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 σ
      rw [derivDef_28, eval₂_comp]
      exact hd ▸ prod_ne_zero_of_inj_lem_2 (convexMeasureDef_216 i) σ
  have h7 : ∀ i, χ ((injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) _ χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 (ge i)
  have h_dvd_hyp_98 : χ (linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(sum_prod_eq_of_inj_lem_4 hW _ χ S.inj.1 S.prod_mem_of_submodule_lem_12.1).1]
    simpa only [eval₂_pow] using h_step_hyp_49386
  simp only [derivCoeffProdDef_2, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero coreArithmeticDef_2922 matrixLinearDef_1624) prop_fld_1720) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => core_arithmetic_eq_lem_23628 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h_dvd_hyp_98

abbrev LinearRecurrenceStruct26 : Type := Localization.Away (derivCoeffProdDef_2 𝒞 k₂)

def linearRecurrenceDef_218 (x : B) : LinearRecurrenceStruct26 𝒞 k₂ := Ring.inverse (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) x)

def coeffDef_50 (m a : B[X]) : (LinearRecurrenceStruct26 𝒞 k₂)[X] :=
  C (-linearRecurrenceDef_218 𝒞 k₂ ((injSumProdDef m a).coeff 0)) *
    (divX ((injSumProdDef m a).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)))).comp (a.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)))

variable (k₁ : ℕ)

def linearRecurrenceDef_100 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (LinearRecurrenceStruct26 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) 𝒞.vp),
        C (linearRecurrenceDef_218 𝒞 k₂ 𝒞.β * linearRecurrenceDef_218 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))]
      (Sum.elim (fun l => C (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.mvpolyPolyDef_720 v.2)).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)),
          C (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) 𝒞.vp) *
            (coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 v.2) (derivDef_28 𝒞 v.2)).comp
              ((𝒞.mvpolyPolyDef_720 v.2).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))),
          C (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) 𝒞.vp) *
            ((coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 v.2) (𝒞.e' v.2)).comp ((𝒞.mvpolyPolyDef_720 v.2).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) *
              (coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 v.2) (derivDef_28 𝒞 v.2)).comp
                ((𝒞.mvpolyPolyDef_720 v.2).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))))] v.1)

def linearRecurrenceDef_236 {R : Type} [CommRing R] {χ : B →+* R} (φ : LinearRecurrenceStruct26 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) : AbelianHeightsNs136 R η ζ A E where
  s := S.s
  mvpolyPolyDef_720 i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * (𝒞.submoduleDef_176 i).eval₂ χ (S.ρ i σ)
  tensor_liouville_eq_lem a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  artin_galois_le_lem_2710 a := φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.β * linearRecurrenceDef_218 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  matrixDef_726 := χ 𝒞.vp * φ (linearRecurrenceDef_218 𝒞 k₂ (linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂)))

abbrev LinearRecurrenceStruct18 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def IsCoeffNatDegSumLtPred (i : ζ) (u : LinearRecurrenceStruct26 𝒞 k₂) (a : B[X]) (k : ℕ) : LinearRecurrenceStruct26 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((linearRecurrenceDef_104 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) ((linearRecurrenceDef_104 𝒞 i).coeff j) *
      (u * algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) (linearRecurrenceDef_44 (𝒞.witt_subspace_eq_lem_2366 i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def IsCoeffNatDegAbsLtPred : LinearRecurrenceStruct18 η ζ (∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree) 𝒞.W.natDegree → LinearRecurrenceStruct26 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) 𝒞.vp * linearRecurrenceDef_218 𝒞 k₂ (linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) ((linearRecurrenceDef_104 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => IsCoeffNatDegSumLtPred 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => IsCoeffNatDegSumLtPred 𝒞 k₂ x.1 (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.submoduleDef_176 x.1) x.2) <|
  Sum.elim (fun x => (injSumProdDef (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) (linearRecurrenceDef_100 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => linearRecurrenceDef_44 (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) (∏ j, linearRecurrenceDef_100 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : LinearRecurrenceStruct26 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)) = χ)
include hφ

theorem linear_recurrence_dvd_lem_12 (x : B) : φ (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem linear_recurrence_eq_lem_570 {x : B} (hx : x ∣ derivCoeffProdDef_2 𝒞 k₂) : φ (linearRecurrenceDef_218 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← linear_recurrence_dvd_lem_12 hφ, ← map_mul, linearRecurrenceDef_218, Ring.inverse_mul_cancel _ hu, map_one]

theorem linear_recurrence_eq_of_inj_coeff_lem {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (injSumProdDef m a).coeff 0 ∣ derivCoeffProdDef_2 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (coeffDef_50 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) ((injSumProdDef m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (injSumProdDef m a) = 0 := by
    rw [← eval_map, (sum_prod_eq_of_inj_lem_4 hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := linear_recurrence_eq_of_coeff_lem_2 φ ((injSumProdDef m a).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)))
    (a.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) (u := linearRecurrenceDef_218 𝒞 k₂ ((injSumProdDef m a).coeff 0))
    (by rw [coeff_map, linearRecurrenceDef_218, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem linear_recurrence_prop_lem_108 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) :
    S.MatrixLinearNs364 (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S) := by
  have hD := linear_recurrence_eq_lem_570 hφ (deriv_coeff_dvd_lem 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [linearRecurrenceDef_236] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem linear_recurrence_eq_lem_806 (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (i : ζ) (σ : E i) :
    (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).g' i σ = (derivDef_28 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := deriv_prod_mem_lem_2 χ (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 σ
  rw [derivDef_28, eval₂_comp]
  exact hd.symm

theorem linear_recurrence_prop_lem_90 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) : (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).ConvexMeasureSitesNs2 k₁ k₂ := by
  obtain ⟨hD, core_arithmetic_eq_lem_15176, hβ, -, -, hθ, he, matrix_linear_mem_lem_1702⟩ := deriv_coeff_dvd_lem 𝒞 k₂
  have hD' := linear_recurrence_eq_lem_570 hφ hD
  have hv' := linear_recurrence_eq_lem_570 hφ core_arithmetic_eq_lem_15176
  have hβ' := linear_recurrence_eq_lem_570 hφ hβ
  have h_step_hyp_2966 := linear_recurrence_eq_lem_570 hφ matrix_linear_mem_lem_1702
  have h_step_hyp_11634 : (φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have linear_recurrence_eq_lem_486 : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have linear_recurrence_eq_lem_500 : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [linear_recurrence_eq_lem_806 k₁ hφ h_norm_le_hyp_160]
    exact linear_recurrence_eq_lem_486 (linear_recurrence_eq_of_inj_coeff_lem hφ (h_norm_le_hyp_160 i) _ (hθ i) (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i) (S.s i a))
  · rw [linear_recurrence_eq_lem_806 k₁ hφ h_norm_le_hyp_160]
    exact linear_recurrence_eq_lem_500 (linear_recurrence_eq_of_inj_coeff_lem hφ (h_norm_le_hyp_160 i) _ (he i) (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i) (S.s i a))
      (linear_recurrence_eq_of_inj_coeff_lem hφ (h_norm_le_hyp_160 i) _ (hθ i) (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i) (S.s i a))
  · simp only [linearRecurrenceDef_236, map_mul, map_pow]
    linear_combination (φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_step_hyp_11634
  · have hs : ∑ a, (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).tensor_liouville_eq_lem a ^ k₂ = χ (linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(sum_prod_eq_of_inj_lem_4 hW _ χ S.inj.1 S.prod_mem_of_submodule_lem_12.1).1]
      simp only [linearRecurrenceDef_236, eval₂_pow]
    rw [hs]
    exact linear_recurrence_eq_lem_486 h_step_hyp_2966

theorem linear_recurrence_eq_lem_54 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).polynomialRingsDef_766 j a = (linearRecurrenceDef_100 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := linear_recurrence_dvd_lem_12 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [AbelianHeightsNs136.polynomialRingsDef_766, linearRecurrenceDef_100, linearRecurrenceDef_236, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [AbelianHeightsNs136.polynomialRingsDef_766, linearRecurrenceDef_100, linearRecurrenceDef_236, eval₂_map, hφ, h']
  · fin_cases f <;> simp [AbelianHeightsNs136.polynomialRingsDef_766, linearRecurrenceDef_100, linearRecurrenceDef_236, eval₂_map, eval₂_comp, hφ, h', S.mvpolyPolyDef_720]

theorem coeff_prod_eq_lem_14 (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) ((linearRecurrenceDef_104 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).mvpolyPolyDef_720 i σ))).coeff k := by
  rw [linear_recurrence_dvd_lem_12 hφ, ← coeff_map]
  exact congrArg (coeff · k) (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2

theorem coeff_eq_lem_378 (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (i : ζ) (u : LinearRecurrenceStruct26 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (IsCoeffNatDegSumLtPred 𝒞 k₂ i u a k) = ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).norm_le_lem_1096 i b).coeff k := by
  have h' := linear_recurrence_dvd_lem_12 hφ
  have hG : (linearRecurrenceDef_104 𝒞 i).map χ = ∏ τ, (X - C ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).mvpolyPolyDef_720 i τ)) :=
    (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2
  have hn : (∏ τ, (X - C ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).mvpolyPolyDef_720 i τ))).natDegree <
      (linearRecurrenceDef_104 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [AbelianHeightsNs136.norm_le_lem_1096, coeff_sum_lt_of_nat_deg_lem _ _ hn, IsCoeffNatDegSumLtPred, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (sum_prod_eq_of_inj_lem_4 (h_norm_le_hyp_160 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [linearRecurrenceDef_236, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem prod_eq_lem_334 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) :
    (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.prod_mem_of_submodule_lem_12.1]

theorem coeff_prod_eq_lem_22 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.ConvexMeasureNs1308 χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((injSumProdDef (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) (linearRecurrenceDef_100 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).polynomialRingsDef_766 j a))).coeff k := by
  rw [← coeff_map, (sum_prod_eq_of_inj_lem_4 (hW.map _) (linearRecurrenceDef_100 𝒞 k₂ k₁ j) φ S.inj.1 (prod_eq_lem_334 hφ S)).2]
  simp only [linear_recurrence_eq_lem_54 k₁ hφ S]

theorem sum_prod_eq_lem_188 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.ConvexMeasureNs1308 χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (linearRecurrenceDef_44 (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) (∏ j, linearRecurrenceDef_100 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).polynomialRingsDef_766 j a ^ μ j := by
  rw [(sum_prod_eq_of_inj_lem_4 (hW.map _) _ φ S.inj.1 (prod_eq_lem_334 hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, linear_recurrence_eq_lem_54 k₁ hφ S]

theorem linear_recurrence_eq_lem_232 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) :
    Set.range (fun x => φ (IsCoeffNatDegAbsLtPred 𝒞 k₂ k₁ x)) = (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).forms := by
  have coreArithmeticDef_2748 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.prod_mem_of_submodule_lem_12.1, card_nat_deg_prod_mem_lem_2, Finset.card_univ]
  have IsSumEqPred54 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.witt_subspace_eq_lem_2366 i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_norm_le_hyp_160 i).natDegree_map χ, S.prod_mem_of_submodule_lem_12.2 i, card_nat_deg_prod_mem_lem_2, Finset.card_univ]
  have matrixLinearDef_724 : ∀ i b, ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).norm_le_lem_1096 i b).natDegree ≤ ∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((card_nat_deg_prod_mem_lem_2 _ _).trans_le ((Finset.card_le_univ _).trans (IsSumEqPred54 i)))
  have h0 : φ (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂) 𝒞.vp * linearRecurrenceDef_218 𝒞 k₂ (linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂))) =
      (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).matrixDef_726 := by
    rw [map_mul, linear_recurrence_dvd_lem_12 hφ]
    rfl
  have h1 := coeff_prod_eq_lem_14 k₁ hφ h_norm_le_hyp_160 S
  have h2 := fun i => coeff_eq_lem_378 k₁ hφ h_norm_le_hyp_160 S i 1 (𝒞.e' i) ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => coeff_eq_lem_378 k₁ hφ h_norm_le_hyp_160 S i (linearRecurrenceDef_218 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.submoduleDef_176 i)
    ((linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).ep' i * (linearRecurrenceDef_236 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := coeff_prod_eq_lem_22 k₁ hφ hW S
  have h5 := sum_prod_eq_lem_188 k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq coreArithmeticDef_2748.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (coeff_eq_of_nat_deg_lem_60 ((card_nat_deg_prod_mem_lem_2 _ _).trans_le (IsSumEqPred54 i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (coeff_eq_of_nat_deg_lem_60 (matrixLinearDef_724 i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (coeff_eq_of_nat_deg_lem_60 (matrixLinearDef_724 i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (coeff_eq_of_nat_deg_lem_60 ((card_nat_deg_prod_mem_lem_2 _ _).trans_le coreArithmeticDef_2748.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq coreArithmeticDef_2748⟩)))), h5 μ⟩

end Point

def derivCoeffProdDef : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (injSumProdDef 𝒞.W (derivative 𝒞.W)).coeff 0, linearRecurrenceDef_44 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (injSumProdDef (𝒞.witt_subspace_eq_lem_2366 v.2) (![derivative (𝒞.witt_subspace_eq_lem_2366 v.2), derivDef_28 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem matrix_prod_eq_lem_14 : derivCoeffProdDef_2 𝒞 k₂ = ∏ i, derivCoeffProdDef 𝒞 k₂ i := by
  simp only [derivCoeffProdDef_2, derivCoeffProdDef, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end ArtinGaloisNs2698

open CoreArithmeticNs3732

def linearRecurrenceDef_242 (G : ℕ) : ℕ :=
  combinatoricsGraphDef_536 G + 1 + (combinatoricsGraphDef_536 G + 1) * G + (combinatoricsGraphDef_536 G + 1) + (G + G + combinatoricsGraphDef_536 G * G) + G * G + G + 1
def linearRecurrenceDef_240 (G : ℕ) : ℕ := combinatoricsGraphDef_536 (linearRecurrenceDef_242 G) * combinatoricsGraphDef_536 (linearRecurrenceDef_242 G) + combinatoricsGraphDef_536 (linearRecurrenceDef_242 G) + G
def linearRecurrenceDef_202 (G : ℕ) : ℕ := (5 + 3 * G) * linearRecurrenceDef_240 G
def linearRecurrenceDef_80 (G : ℕ) : ℕ := 1 + (combinatoricsGraphDef_536 (linearRecurrenceDef_242 G) + combinatoricsGraphDef_536 (linearRecurrenceDef_242 G) * linearRecurrenceDef_242 G + combinatoricsGraphDef_536 (linearRecurrenceDef_242 G))
def linearRecurrenceDef_90 (G : ℕ) : ℕ := G + (2 * (linearRecurrenceDef_80 G + linearRecurrenceDef_80 G * G + linearRecurrenceDef_80 G) + G * G + 2 * G + 3)
def linearRecurrenceDef_192 (G : ℕ) : ℕ := (3 + 4 * G) * (G * linearRecurrenceDef_90 G) + linearRecurrenceDef_90 G + G
def linearRecurrenceDef_150 (G : ℕ) : ℕ :=
  combinatoricsGraphDef_536 (linearRecurrenceDef_192 G) * combinatoricsGraphDef_536 (linearRecurrenceDef_192 G) + combinatoricsGraphDef_536 (linearRecurrenceDef_192 G) + (linearRecurrenceDef_240 G + (1 + linearRecurrenceDef_240 G) + combinatoricsGraphDef_536 G) + G + 1
def polynomialRingsDef_834 (G : ℕ) : ℕ :=
  linearRecurrenceDef_150 G * (linearRecurrenceDef_202 G + 1) + linearRecurrenceDef_202 G + linearRecurrenceDef_150 G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem linear_recurrence_prop_of_card_lem_2 {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : CoreArithmeticNs3732 B) (𝒞 : ArtinGaloisNs950 B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (h_step_hyp_36044 : Φ.F G 𝒞.D) (h_step_hyp_16310 : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (core_arithmetic_mem_lem_1062 : Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G 𝒞.W) (h_step_hyp_20484 : Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G 𝒞.be)
    (polynomial_rings_eq_lem_2330 : Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G 𝒞.e) (IsMatrixSumEqPred2 : ∀ j, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G (𝒞.y j)) (h_step_hyp_61782 : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G (𝒞.mvpolyPolyDef_720 i)) (h_step_hyp_61712 : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G (𝒞.witt_subspace_eq_lem_2366 i))
    (h_step_hyp_14994 : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G (𝒞.submoduleDef_176 i)) (h_step_hyp_5946 : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G (𝒞.θ i)) (h_step_hyp_27682 : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (linearRecurrenceDef_202 G) (derivCoeffProdDef_2 𝒞 k₂), ∀ x, (Φ.matrixLinearDef_4 hD).F (linearRecurrenceDef_150 G) (IsCoeffNatDegAbsLtPred 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F a q → a ≤ linearRecurrenceDef_242 G → Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_242 G) q := Φ.witt_subspace_eq_of_mvpoly_poly_lem.mono
  have MatrixLinearNs806 : G + 1 ≤ linearRecurrenceDef_242 G := by unfold linearRecurrenceDef_242; omega
  have sym : ∀ {m a}, m.Monic → Φ.witt_subspace_eq_of_mvpoly_poly_lem.F G m → Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_242 G) a → Φ.F (linearRecurrenceDef_240 G) (linearRecurrenceDef_44 m a) ∧
      Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (combinatoricsGraphDef_536 (linearRecurrenceDef_242 G)) (injSumProdDef m a) ∧ ∀ k, Φ.F (linearRecurrenceDef_240 G) ((injSumProdDef m a).coeff k) := fun hm h₁ h₂ =>
    have := linear_recurrence_prop_lem_174 Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold linearRecurrenceDef_240; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold linearRecurrenceDef_240; omega)⟩
  have cp : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (combinatoricsGraphDef_536 G) (linearRecurrenceDef_104 𝒞 i) := fun i => (linear_recurrence_prop_lem_174 Φ (h_norm_le_hyp_160 i) (h_step_hyp_61712 i) (h_step_hyp_5946 i)).2
  have h_step_hyp_26930 : ∀ i k, Φ.F (linearRecurrenceDef_240 G) ((linearRecurrenceDef_104 𝒞 i).coeff k) := fun i =>
    (sym (h_norm_le_hyp_160 i) (h_step_hyp_61712 i) (up (h_step_hyp_5946 i) (by omega))).2.2
  have mvpolyPolyIdealDef_142 : ∀ i, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_242 G) (derivDef_28 𝒞 i) := fun i =>
    up (Φ.deriv_eq_lem_662 (Φ.deriv_nat_deg_eq_lem_6 (cp i)) (h_step_hyp_5946 i)) (by unfold linearRecurrenceDef_242; omega)
  have ArtinGaloisNs928 : G ≤ linearRecurrenceDef_240 G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (linearRecurrenceDef_240 G) (derivCoeffProdDef 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono h_step_hyp_36044 ArtinGaloisNs928, Φ.mono h_step_hyp_16310 ArtinGaloisNs928, Φ.mono sβ ArtinGaloisNs928, (sym hW core_arithmetic_mem_lem_1062 (up (Φ.deriv_nat_deg_eq_lem_6 core_arithmetic_mem_lem_1062) MatrixLinearNs806)).2.2 0,
        (sym hW core_arithmetic_mem_lem_1062 (up (Φ.witt_subspace_eq_of_mvpoly_poly_lem.pow polynomial_rings_eq_lem_2330 (by omega : k₂ ≤ G)) (by unfold linearRecurrenceDef_242; omega))).1]
    · fin_cases j
      exacts [(sym (h_norm_le_hyp_160 i) (h_step_hyp_61712 i) (up (Φ.deriv_nat_deg_eq_lem_6 (h_step_hyp_61712 i)) MatrixLinearNs806)).2.2 0, (sym (h_norm_le_hyp_160 i) (h_step_hyp_61712 i) (mvpolyPolyIdealDef_142 i)).2.2 0,
        (sym (h_norm_le_hyp_160 i) (h_step_hyp_61712 i) (up (h_step_hyp_27682 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (linearRecurrenceDef_202 G) (derivCoeffProdDef_2 𝒞 k₂) := matrix_prod_eq_lem_14 𝒞 k₂ ▸ Φ.sum_prod_mem_of_mvpoly_poly_lem _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.matrixLinearDef_4 hD).F 1 (linearRecurrenceDef_218 𝒞 k₂ (derivCoeffProdDef 𝒞 k₂ i)) := fun i =>
    Φ.combinatorics_graph_prop_lem_574 hD ((matrix_prod_eq_lem_14 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.sum_prod_mem_of_mvpoly_poly_lem _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.coeff_nat_deg_eq_lem_22 (a := a) (q := q) hD
  have polynomial_rings_eq_of_matrix_lem_166 := fun {a x} => Φ.combinatorics_graph_eq_lem_5234 (a := a) (x := x) hD
  generalize Φ.matrixLinearDef_4 hD = Ψ at inv mp polynomial_rings_eq_of_matrix_lem_166 ⊢
  have sum_le_lem_556 : ∀ i {a}, Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_242 G) a → Ψ.F 1 (linearRecurrenceDef_218 𝒞 k₂ ((injSumProdDef (𝒞.witt_subspace_eq_lem_2366 i) a).coeff 0)) →
      Ψ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_80 G + linearRecurrenceDef_80 G * G + linearRecurrenceDef_80 G)
        ((coeffDef_50 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) a).comp ((𝒞.mvpolyPolyDef_720 i).map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.deriv_eq_lem_662 (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (Ψ.combinatorics_graph_eq_lem_4230 (Ψ.neg hi))
      (Ψ.deriv_eq_lem_662 (Ψ.coeff_nat_deg_eq_zero_lem (mp (sym (h_norm_le_hyp_160 i) (h_step_hyp_61712 i) ha).2.1)) (mp ha))) (mp (h_step_hyp_61782 i))
  have polynomialRingsDef_766 : ∀ j, Ψ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_90 G) (linearRecurrenceDef_100 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (mp polynomial_rings_eq_lem_2330) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.one' _
      · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (Ψ.combinatorics_graph_eq_lem_4230 (polynomial_rings_eq_of_matrix_lem_166 h_step_hyp_16310)) (by omega)
      · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (Ψ.combinatorics_graph_eq_lem_4230 (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp h_step_hyp_20484)) (by omega)
    · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (Ψ.combinatorics_graph_eq_lem_4230 (inv (.inl 0))) (mp (IsMatrixSumEqPred2 l))) (by omega)
    · fin_cases j
      · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (mp (Φ.deriv_eq_lem_662 (h_step_hyp_5946 i) (h_step_hyp_61782 i))) (by omega)
      · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (Ψ.combinatorics_graph_eq_lem_4230 (polynomial_rings_eq_of_matrix_lem_166 h_step_hyp_16310)) (sum_le_lem_556 i (mvpolyPolyIdealDef_142 i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (Ψ.combinatorics_graph_eq_lem_4230 (polynomial_rings_eq_of_matrix_lem_166 h_step_hyp_16310)) (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mul (sum_le_lem_556 i (up (h_step_hyp_27682 i) (by omega)) (inv (.inr (2, i))))
          (sum_le_lem_556 i (mvpolyPolyIdealDef_142 i) (inv (.inr (1, i)))))) (by omega)
  have norm_le_lem_1096 : ∀ i {u a} k, Ψ.F 1 u → Φ.witt_subspace_eq_of_mvpoly_poly_lem.F (G + G) a → Ψ.F (linearRecurrenceDef_150 G) (IsCoeffNatDegSumLtPred 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.log_card_sum_le_lem_2 (a := linearRecurrenceDef_240 G + (1 + linearRecurrenceDef_240 G)) (c := combinatoricsGraphDef_536 G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold linearRecurrenceDef_150; omega)
    have hj' : j - 1 - k ≤ combinatoricsGraphDef_536 G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (polynomial_rings_eq_of_matrix_lem_166 (h_step_hyp_26930 i j)) (Ψ.mul hu (polynomial_rings_eq_of_matrix_lem_166 (sym (h_norm_le_hyp_160 i) (h_step_hyp_61712 i)
        (up (Φ.witt_subspace_eq_of_mvpoly_poly_lem.mul ha (Φ.witt_subspace_eq_of_mvpoly_poly_lem.pow (h_step_hyp_5946 i) hj')) (by unfold linearRecurrenceDef_242; omega))).1))
    · exact Ψ.mvpoly_poly_eq_lem_20 _
  have coreArithmeticDef_1512 : Ψ.witt_subspace_eq_of_mvpoly_poly_lem.F (linearRecurrenceDef_192 G) (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 𝒞 k₂))) := Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (mp core_arithmetic_mem_lem_1062) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (polynomial_rings_eq_of_matrix_lem_166 h_step_hyp_16310) (inv (.inl 4))) (by unfold linearRecurrenceDef_150; omega)
  · exact Ψ.mono (polynomial_rings_eq_of_matrix_lem_166 (h_step_hyp_26930 i k)) (by unfold linearRecurrenceDef_150; omega)
  · exact norm_le_lem_1096 i k (Ψ.one' 1) (Φ.witt_subspace_eq_of_mvpoly_poly_lem.mono (h_step_hyp_27682 i) (Nat.le_add_left _ _))
  · exact norm_le_lem_1096 i k (inv (.inl 0)) (Φ.witt_subspace_eq_of_mvpoly_poly_lem.mul (h_step_hyp_27682 i) (h_step_hyp_14994 i))
  · exact Ψ.mono ((linear_recurrence_prop_lem_174 Ψ (hW.map _) coreArithmeticDef_1512 (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (polynomialRingsDef_766 j) (by unfold linearRecurrenceDef_192; omega))).2.2 k) (by unfold linearRecurrenceDef_150; omega)
  · refine Ψ.mono (linear_recurrence_prop_lem_174 Ψ (hW.map _) coreArithmeticDef_1512 (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.mono (Ψ.witt_subspace_eq_of_mvpoly_poly_lem.sum_prod_mem_of_mvpoly_poly_lem (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.witt_subspace_eq_of_mvpoly_poly_lem.pow (polynomialRingsDef_766 j) ((μ j).2.le.trans core_arithmetic_mem_lem_1062.1)) (by unfold linearRecurrenceDef_192; omega))).1 (by unfold linearRecurrenceDef_150; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem core_arithmetic_prop_lem_2890 : IsMvpolyPolyCardExistsPred34 polynomialRingsDef_834 := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW h_norm_le_hyp_160 hG ⟨⟨s1, s2, witt_subspace_eq_lem_2272⟩, ⟨witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩, val_mem_lem_44, h_eq_hyp_2210⟩
  obtain ⟨hD, hb⟩ := linear_recurrence_prop_of_card_lem_2 (mvpolyPolyDef_126 ι) 𝒞 hW h_norm_le_hyp_160 hG s1 s2 witt_subspace_eq_lem_2272 (combinatorics_graph_eq_of_mvpoly_poly_lem_12 witt_subspace_eq_lem_3180) (combinatorics_graph_eq_of_mvpoly_poly_lem_12 witt_subspace_le_lem_560) (combinatorics_graph_eq_of_mvpoly_poly_lem_12 core_arithmetic_eq_lem_5898)
    (fun j => combinatorics_graph_eq_of_mvpoly_poly_lem_12 (val_mem_lem_44 j)) (fun i => combinatorics_graph_eq_of_mvpoly_poly_lem_12 (h_eq_hyp_2210 i).1) (fun i => combinatorics_graph_eq_of_mvpoly_poly_lem_12 (h_eq_hyp_2210 i).2.1)
    (fun i => combinatorics_graph_eq_of_mvpoly_poly_lem_12 (h_eq_hyp_2210 i).2.2.1) (fun i => combinatorics_graph_eq_of_mvpoly_poly_lem_12 (h_eq_hyp_2210 i).2.2.2.1) fun i => combinatorics_graph_eq_of_mvpoly_poly_lem_12 (h_eq_hyp_2210 i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (LinearRecurrenceStruct18 η ζ (∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨derivCoeffProdDef_2 𝒞 k₂, _, linearRecurrenceDef_150 G, b ∘ ε, fun R _ _ χ => ⟨separable_prop_lem_28 hW h_norm_le_hyp_160 χ, fun A E _ _ _ S =>
    ⟨linear_recurrence_ne_zero_lem_26 hW h_norm_le_hyp_160 S, fun hu => ?_⟩⟩, ?_, by unfold polynomialRingsDef_834; omega,
    (mvpolyPolyDef_126 ι).mono hD (by unfold polynomialRingsDef_834; omega), fun a => (mvpolyPolyDef_126 ι).mono (hs _) (by unfold polynomialRingsDef_834; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := LinearRecurrenceStruct26 𝒞 k₂) (derivCoeffProdDef_2 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (derivCoeffProdDef_2 𝒞 k₂) hu (IsCoeffNatDegAbsLtPred 𝒞 k₂ k₁ x)) ∘ ε, linear_recurrence_prop_lem_108 k₁ hφ S,
      linear_recurrence_prop_lem_90 k₁ hφ hW h_norm_le_hyp_160 S, fun a => ?_, (ε.surjective.range_comp _).trans (linear_recurrence_eq_lem_232 k₁ hφ hW h_norm_le_hyp_160 S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← linear_recurrence_dvd_lem_12 hφ (b (ε a)), ← hb, map_mul,
      linear_recurrence_dvd_lem_12 hφ, map_pow]
  · have d1 : ∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (h_eq_hyp_2210 i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right witt_subspace_eq_lem_3180.1 2)
    have h3 := (Nat.pow_le_pow_left (witt_subspace_eq_lem_3180.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, polynomialRingsDef_834]
    rw [Nat.succ_eq_add_one] at h3
    omega

end Arithmetic2.WittSubspaceWeightNs10.Loc.LinearRecurrencePointNs
