module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc.LinearRecurrenceLagrangeNs
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def IsCoeffNatDegSumLtPred2 (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem linear_recurrence_eq_of_nat_deg_lem_2 {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * IsCoeffNatDegSumLtPred2 n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold IsCoeffNatDegSumLtPred2
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem coeff_sum_lt_lem_4 (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (IsCoeffNatDegSumLtPred2 n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold IsCoeffNatDegSumLtPred2
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem prod_mem_of_nat_deg_lem [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = IsCoeffNatDegSumLtPred2 n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), linear_recurrence_eq_of_nat_deg_lem_2 hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem coeff_sum_lt_of_nat_deg_lem [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = IsCoeffNatDegSumLtPred2 n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => prod_mem_of_nat_deg_lem c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, coeff_sum_lt_lem_4, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem deriv_prod_mem_lem_8 {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem linear_recurrence_eq_of_coeff_lem_2 {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem coeff_eq_of_nat_deg_lem_60 {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem deriv_prod_mem_lem_2 {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, deriv_prod_mem_lem_8]

theorem prod_ne_zero_of_inj_lem_2 {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem coeff_ne_zero_of_prod_lem {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section h_step_hyp_31918
variable (hS : CoprimeInjCoeffStruct) {B : Type} [CommRing B]

open Classical in
def linearRecurrenceDef_44 (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def injSumProdDef (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem sum_prod_eq_of_inj_lem_4 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (linearRecurrenceDef_44 hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (injSumProdDef hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold linearRecurrenceDef_44 injSumProdDef
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem coprime_prop_of_coeff_lem {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((injSumProdDef hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold injSumProdDef at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end h_step_hyp_31918

section ArtinGaloisNs2698
variable (hS : CoprimeInjCoeffStruct) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : ArtinGaloisNs950 B η ζ)

def linearRecurrenceDef_104 (i : ζ) : B[X] := injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.θ i)

def derivDef_28 (i : ζ) : B[X] := (derivative (linearRecurrenceDef_104 hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def derivCoeffProdDef_2 : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (injSumProdDef hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (derivative (𝒞.witt_subspace_eq_lem_2366 i))).coeff 0) *
    (∏ i, (injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 hS 𝒞 i)).coeff 0) *
    (∏ i, (injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).coeff 0) * linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂)

theorem deriv_coeff_dvd_lem :
    𝒞.D ∣ derivCoeffProdDef_2 hS 𝒞 k₂ ∧ 𝒞.vp ∣ derivCoeffProdDef_2 hS 𝒞 k₂ ∧ 𝒞.β ∣ derivCoeffProdDef_2 hS 𝒞 k₂ ∧
      (injSumProdDef hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ derivCoeffProdDef_2 hS 𝒞 k₂ ∧
      (∀ i, (injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (derivative (𝒞.witt_subspace_eq_lem_2366 i))).coeff 0 ∣ derivCoeffProdDef_2 hS 𝒞 k₂) ∧
      (∀ i, (injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 hS 𝒞 i)).coeff 0 ∣ derivCoeffProdDef_2 hS 𝒞 k₂) ∧
      (∀ i, (injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).coeff 0 ∣ derivCoeffProdDef_2 hS 𝒞 k₂) ∧
      linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂) ∣ derivCoeffProdDef_2 hS 𝒞 k₂ := by
  unfold derivCoeffProdDef_2
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem separable_prop_lem_28 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (derivCoeffProdDef_2 hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.witt_subspace_eq_lem_2366 i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := deriv_coeff_dvd_lem hS 𝒞 k₂
  have hd : ∀ x, x ∣ derivCoeffProdDef_2 hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_prop_of_coeff_lem hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_prop_of_coeff_lem hS (h_norm_le_hyp_160 i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem linear_recurrence_ne_zero_lem_26 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.ConvexMeasureNs1308 χ A E) (hg : S.GeneralPosition k₂) : χ (derivCoeffProdDef_2 hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨coreArithmeticDef_2922, matrixLinearDef_1624, prop_fld_1720, convexMeasureDef_216, ge, h_step_hyp_49386⟩ := hg
  have h4 : χ ((injSumProdDef hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 hS hW _ χ S.inj.1 S.prod_mem_of_submodule_lem_12.1).2 fun a => by
      rw [deriv_prod_mem_lem_2 χ S.prod_mem_of_submodule_lem_12.1 a]
      exact prod_ne_zero_of_inj_lem_2 S.inj.1 a
  have h5 : ∀ i, χ ((injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (derivative (𝒞.witt_subspace_eq_lem_2366 i))).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) _ χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 fun σ => by
      rw [deriv_prod_mem_lem_2 χ (S.prod_mem_of_submodule_lem_12.2 i) σ]
      exact prod_ne_zero_of_inj_lem_2 (S.inj.2 i) σ
  have core_arithmetic_eq_lem_23628 : ∀ i, χ ((injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) _ χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 fun σ => by
      have hd := deriv_prod_mem_lem_2 χ (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 σ
      rw [derivDef_28, eval₂_comp]
      exact hd ▸ prod_ne_zero_of_inj_lem_2 (convexMeasureDef_216 i) σ
  have h7 : ∀ i, χ ((injSumProdDef hS (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_prod_lem χ (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) _ χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 (ge i)
  have h_dvd_hyp_98 : χ (linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(sum_prod_eq_of_inj_lem_4 hS hW _ χ S.inj.1 S.prod_mem_of_submodule_lem_12.1).1]
    simpa only [eval₂_pow] using h_step_hyp_49386
  simp only [derivCoeffProdDef_2, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero coreArithmeticDef_2922 matrixLinearDef_1624) prop_fld_1720) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => core_arithmetic_eq_lem_23628 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h_dvd_hyp_98

abbrev LinearRecurrenceStruct26 : Type := Localization.Away (derivCoeffProdDef_2 hS 𝒞 k₂)

def linearRecurrenceDef_218 (x : B) : LinearRecurrenceStruct26 hS 𝒞 k₂ := Ring.inverse (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) x)

def coeffDef_50 (m a : B[X]) : (LinearRecurrenceStruct26 hS 𝒞 k₂)[X] :=
  C (-linearRecurrenceDef_218 hS 𝒞 k₂ ((injSumProdDef hS m a).coeff 0)) *
    (divX ((injSumProdDef hS m a).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂)))).comp (a.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂)))

variable (k₁ : ℕ)

def linearRecurrenceDef_100 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (LinearRecurrenceStruct26 hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) 𝒞.vp),
        C (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.β * linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))]
      (Sum.elim (fun l => C (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.mvpolyPolyDef_720 v.2)).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂)),
          C (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) 𝒞.vp) *
            (coeffDef_50 hS 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 v.2) (derivDef_28 hS 𝒞 v.2)).comp
              ((𝒞.mvpolyPolyDef_720 v.2).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))),
          C (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) 𝒞.vp) *
            ((coeffDef_50 hS 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 v.2) (𝒞.e' v.2)).comp ((𝒞.mvpolyPolyDef_720 v.2).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) *
              (coeffDef_50 hS 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 v.2) (derivDef_28 hS 𝒞 v.2)).comp
                ((𝒞.mvpolyPolyDef_720 v.2).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))))] v.1)

def linearRecurrenceDef_236 {R : Type} [CommRing R] {χ : B →+* R} (φ : LinearRecurrenceStruct26 hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) : AbelianHeightsNs136 R η ζ A E where
  s := S.s
  mvpolyPolyDef_720 i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * (𝒞.submoduleDef_176 i).eval₂ χ (S.ρ i σ)
  tensor_liouville_eq_lem a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  artin_galois_le_lem_2710 a := φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.β * linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (coeffDef_50 hS 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((coeffDef_50 hS 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (coeffDef_50 hS 𝒞 k₂ (𝒞.witt_subspace_eq_lem_2366 i) (derivDef_28 hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  matrixDef_726 := χ 𝒞.vp * φ (linearRecurrenceDef_218 hS 𝒞 k₂ (linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂)))

abbrev LinearRecurrenceStruct18 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def IsCoeffNatDegSumLtPred (i : ζ) (u : LinearRecurrenceStruct26 hS 𝒞 k₂) (a : B[X]) (k : ℕ) : LinearRecurrenceStruct26 hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((linearRecurrenceDef_104 hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) ((linearRecurrenceDef_104 hS 𝒞 i).coeff j) *
      (u * algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) (linearRecurrenceDef_44 hS (𝒞.witt_subspace_eq_lem_2366 i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def IsCoeffNatDegAbsLtPred : LinearRecurrenceStruct18 η ζ (∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree) 𝒞.W.natDegree → LinearRecurrenceStruct26 hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) 𝒞.vp * linearRecurrenceDef_218 hS 𝒞 k₂ (linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) ((linearRecurrenceDef_104 hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => IsCoeffNatDegSumLtPred hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => IsCoeffNatDegSumLtPred hS 𝒞 k₂ x.1 (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.submoduleDef_176 x.1) x.2) <|
  Sum.elim (fun x => (injSumProdDef hS (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) (linearRecurrenceDef_100 hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => linearRecurrenceDef_44 hS (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) (∏ j, linearRecurrenceDef_100 hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : LinearRecurrenceStruct26 hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂)) = χ)
include hφ

theorem linear_recurrence_dvd_lem_12 (x : B) : φ (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem linear_recurrence_eq_lem_570 {x : B} (hx : x ∣ derivCoeffProdDef_2 hS 𝒞 k₂) : φ (linearRecurrenceDef_218 hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← linear_recurrence_dvd_lem_12 hφ, ← map_mul, linearRecurrenceDef_218, Ring.inverse_mul_cancel _ hu, map_one]

theorem linear_recurrence_eq_of_inj_coeff_lem {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (injSumProdDef hS m a).coeff 0 ∣ derivCoeffProdDef_2 hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (coeffDef_50 hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) ((injSumProdDef hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (injSumProdDef hS m a) = 0 := by
    rw [← eval_map, (sum_prod_eq_of_inj_lem_4 hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := linear_recurrence_eq_of_coeff_lem_2 φ ((injSumProdDef hS m a).map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂)))
    (a.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) (u := linearRecurrenceDef_218 hS 𝒞 k₂ ((injSumProdDef hS m a).coeff 0))
    (by rw [coeff_map, linearRecurrenceDef_218, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem linear_recurrence_prop_lem_108 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) :
    S.MatrixLinearNs364 (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S) := by
  have hD := linear_recurrence_eq_lem_570 hφ (deriv_coeff_dvd_lem hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [linearRecurrenceDef_236] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem linear_recurrence_eq_lem_806 (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (i : ζ) (σ : E i) :
    (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).g' i σ = (derivDef_28 hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := deriv_prod_mem_lem_2 χ (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2 σ
  rw [derivDef_28, eval₂_comp]
  exact hd.symm

theorem linear_recurrence_prop_lem_90 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) : (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).ConvexMeasureSitesNs2 k₁ k₂ := by
  obtain ⟨hD, core_arithmetic_eq_lem_15176, hβ, -, -, hθ, he, matrix_linear_mem_lem_1702⟩ := deriv_coeff_dvd_lem hS 𝒞 k₂
  have hD' := linear_recurrence_eq_lem_570 hφ hD
  have hv' := linear_recurrence_eq_lem_570 hφ core_arithmetic_eq_lem_15176
  have hβ' := linear_recurrence_eq_lem_570 hφ hβ
  have h_step_hyp_2966 := linear_recurrence_eq_lem_570 hφ matrix_linear_mem_lem_1702
  have h_step_hyp_11634 : (φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_step_hyp_11634
  · have hs : ∑ a, (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).tensor_liouville_eq_lem a ^ k₂ = χ (linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(sum_prod_eq_of_inj_lem_4 hS hW _ χ S.inj.1 S.prod_mem_of_submodule_lem_12.1).1]
      simp only [linearRecurrenceDef_236, eval₂_pow]
    rw [hs]
    exact linear_recurrence_eq_lem_486 h_step_hyp_2966

theorem linear_recurrence_eq_lem_54 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).polynomialRingsDef_766 j a = (linearRecurrenceDef_100 hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := linear_recurrence_dvd_lem_12 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [AbelianHeightsNs136.polynomialRingsDef_766, linearRecurrenceDef_100, linearRecurrenceDef_236, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [AbelianHeightsNs136.polynomialRingsDef_766, linearRecurrenceDef_100, linearRecurrenceDef_236, eval₂_map, hφ, h']
  · fin_cases f <;> simp [AbelianHeightsNs136.polynomialRingsDef_766, linearRecurrenceDef_100, linearRecurrenceDef_236, eval₂_map, eval₂_comp, hφ, h', S.mvpolyPolyDef_720]

theorem coeff_prod_eq_lem_14 (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) ((linearRecurrenceDef_104 hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).mvpolyPolyDef_720 i σ))).coeff k := by
  rw [linear_recurrence_dvd_lem_12 hφ, ← coeff_map]
  exact congrArg (coeff · k) (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2

theorem coeff_eq_lem_378 (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) (i : ζ) (u : LinearRecurrenceStruct26 hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (IsCoeffNatDegSumLtPred hS 𝒞 k₂ i u a k) = ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).norm_le_lem_1096 i b).coeff k := by
  have h' := linear_recurrence_dvd_lem_12 hφ
  have hG : (linearRecurrenceDef_104 hS 𝒞 i).map χ = ∏ τ, (X - C ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).mvpolyPolyDef_720 i τ)) :=
    (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) (𝒞.θ i) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).2
  have hn : (∏ τ, (X - C ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).mvpolyPolyDef_720 i τ))).natDegree <
      (linearRecurrenceDef_104 hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [AbelianHeightsNs136.norm_le_lem_1096, coeff_sum_lt_of_nat_deg_lem _ _ hn, IsCoeffNatDegSumLtPred, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (sum_prod_eq_of_inj_lem_4 hS (h_norm_le_hyp_160 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.prod_mem_of_submodule_lem_12.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [linearRecurrenceDef_236, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem prod_eq_lem_334 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) :
    (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.prod_mem_of_submodule_lem_12.1]

theorem coeff_prod_eq_lem_22 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.ConvexMeasureNs1308 χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((injSumProdDef hS (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) (linearRecurrenceDef_100 hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).polynomialRingsDef_766 j a))).coeff k := by
  rw [← coeff_map, (sum_prod_eq_of_inj_lem_4 hS (hW.map _) (linearRecurrenceDef_100 hS 𝒞 k₂ k₁ j) φ S.inj.1 (prod_eq_lem_334 hφ S)).2]
  simp only [linear_recurrence_eq_lem_54 k₁ hφ S]

theorem sum_prod_eq_lem_188 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.ConvexMeasureNs1308 χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (linearRecurrenceDef_44 hS (𝒞.W.map (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂))) (∏ j, linearRecurrenceDef_100 hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).polynomialRingsDef_766 j a ^ μ j := by
  rw [(sum_prod_eq_of_inj_lem_4 hS (hW.map _) _ φ S.inj.1 (prod_eq_lem_334 hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, linear_recurrence_eq_lem_54 k₁ hφ S]

omit hφ in
theorem card_nat_deg_prod_mem_lem_2 {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem linear_recurrence_eq_lem_232 (hW : 𝒞.W.Monic) (h_norm_le_hyp_160 : ∀ i, (𝒞.witt_subspace_eq_lem_2366 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.ConvexMeasureNs1308 χ A E) :
    Set.range (fun x => φ (IsCoeffNatDegAbsLtPred hS 𝒞 k₂ k₁ x)) = (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).forms := by
  have coreArithmeticDef_2748 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.prod_mem_of_submodule_lem_12.1, card_nat_deg_prod_mem_lem_2, Finset.card_univ]
  have IsSumEqPred54 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.witt_subspace_eq_lem_2366 i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_norm_le_hyp_160 i).natDegree_map χ, S.prod_mem_of_submodule_lem_12.2 i, card_nat_deg_prod_mem_lem_2, Finset.card_univ]
  have matrixLinearDef_724 : ∀ i b, ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).norm_le_lem_1096 i b).natDegree ≤ ∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((card_nat_deg_prod_mem_lem_2 _ _).trans_le ((Finset.card_le_univ _).trans (IsSumEqPred54 i)))
  have h0 : φ (algebraMap B (LinearRecurrenceStruct26 hS 𝒞 k₂) 𝒞.vp * linearRecurrenceDef_218 hS 𝒞 k₂ (linearRecurrenceDef_44 hS 𝒞.W (𝒞.e ^ k₂))) =
      (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).matrixDef_726 := by
    rw [map_mul, linear_recurrence_dvd_lem_12 hφ]
    rfl
  have h1 := coeff_prod_eq_lem_14 k₁ hφ h_norm_le_hyp_160 S
  have h2 := fun i => coeff_eq_lem_378 k₁ hφ h_norm_le_hyp_160 S i 1 (𝒞.e' i) ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => coeff_eq_lem_378 k₁ hφ h_norm_le_hyp_160 S i (linearRecurrenceDef_218 hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.submoduleDef_176 i)
    ((linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).ep' i * (linearRecurrenceDef_236 hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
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
end ArtinGaloisNs2698
end Arithmetic2.WittSubspaceWeightNs10.Loc.LinearRecurrenceLagrangeNs

namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open LinearRecurrenceLagrangeNs

theorem linear_recurrence_eq_lem_576 : IsCoreArithmeticEqPred726 := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW h_norm_le_hyp_160
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (derivCoeffProdDef_2 hS 𝒞 k₂))
    (IsCoeffNatDegAbsLtPred hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (LinearRecurrenceStruct18 η ζ (∑ i, (𝒞.witt_subspace_eq_lem_2366 i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨derivCoeffProdDef_2 hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨separable_prop_lem_28 hW h_norm_le_hyp_160 χ, fun A E _ _ _ S =>
    ⟨linear_recurrence_ne_zero_lem_26 hW h_norm_le_hyp_160 S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := LinearRecurrenceStruct26 hS 𝒞 k₂) (derivCoeffProdDef_2 hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (derivCoeffProdDef_2 hS 𝒞 k₂) hu (IsCoeffNatDegAbsLtPred hS 𝒞 k₂ k₁ x)) ∘ ε, linear_recurrence_prop_lem_108 k₁ hφ S,
    linear_recurrence_prop_lem_90 k₁ hφ hW h_norm_le_hyp_160 S, fun a => ?_, (ε.surjective.range_comp _).trans (linear_recurrence_eq_lem_232 k₁ hφ hW h_norm_le_hyp_160 S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← linear_recurrence_dvd_lem_12 hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    linear_recurrence_dvd_lem_12 hφ, map_pow]

end Arithmetic2.WittSubspaceWeightNs10.Loc
