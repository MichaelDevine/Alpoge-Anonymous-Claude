module
public import Proofs.Polynomial.PolyLocalizationRingHom3
public import Proofs.MvPolynomial.MvpolyPolyMatrixDefs4
public import Proofs.Galois.GaloisNumberFieldMvpoly5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.PolyMatrixNs33
open Polynomial
open PolyLocalizationNs2 (finset_coeff_lt_of_poly_lem_2 eval_eq_of_poly_ring_hom_lem_5 coeff_eq_of_poly_lem_63 finset_eval_eq_of_poly_lem_3
  finset_prod_ne_zero_lem_3 coeff_ne_zero_of_poly_ring_hom_lem poly_card_eq_of_finset_lem_6)

section h_step_28144
variable {B : Type} [CommRing B]

open Classical in
def polyDef_47 (m a : B[X]) : B := if hm : m.Monic then (matrixDef_317 hm a).trace else 0

open Classical in
def polyDef_130 (m a : B[X]) : B[X] := if hm : m.Monic then (matrixDef_317 hm a).charpoly else 0

theorem eval_sum_eq_of_poly_lem {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (polyDef_47 m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (polyDef_130 m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [polyDef_47, polyDef_130, dif_pos hm, dif_pos hm]
  exact trace_eval_eq_of_poly_lem_3 hm a χ ρ hρ hm'

theorem of_poly_ring_hom_lem_13 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((polyDef_130 m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [polyDef_130, dif_pos hm] at h
  exact of_poly_ring_hom_lem_25 a (of_poly_lem_145 hm a) χ h

theorem of_poly_lem_275 (Φ : AuxNs6441 B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.aux_decl_80.F b m) (h₂ : Φ.aux_decl_80.F b a) :
    Φ.F (AuxNs6441.auxDef_10914 b) (polyDef_47 m a) ∧ Φ.aux_decl_80.F (AuxNs6441.auxDef_10914 b) (polyDef_130 m a) := by
  rw [polyDef_47, polyDef_130, dif_pos hm, dif_pos hm]
  exact ⟨Φ.aux_lem_22558 hm h₁ h₂, Φ.of_poly_lem_73 hm h₁ h₂⟩

end h_step_28144

section AuxNs5881
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : AuxNs2220 B η ζ)

def polyDef_94 (i : ζ) : B[X] := polyDef_130 (𝒞.aux_sym_7331 i) (𝒞.θ i)

def polyDef_21 (i : ζ) : B[X] := (derivative (polyDef_94 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def coeffProdDef : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (polyDef_130 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (polyDef_130 (𝒞.aux_sym_7331 i) (derivative (𝒞.aux_sym_7331 i))).coeff 0) *
    (∏ i, (polyDef_130 (𝒞.aux_sym_7331 i) (polyDef_21 𝒞 i)).coeff 0) *
    (∏ i, (polyDef_130 (𝒞.aux_sym_7331 i) (𝒞.e' i)).coeff 0) * polyDef_47 𝒞.W (𝒞.e ^ k₂)

theorem coeff_lem_28 :
    𝒞.D ∣ coeffProdDef 𝒞 k₂ ∧ 𝒞.vp ∣ coeffProdDef 𝒞 k₂ ∧ 𝒞.β ∣ coeffProdDef 𝒞 k₂ ∧
      (polyDef_130 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ coeffProdDef 𝒞 k₂ ∧
      (∀ i, (polyDef_130 (𝒞.aux_sym_7331 i) (derivative (𝒞.aux_sym_7331 i))).coeff 0 ∣ coeffProdDef 𝒞 k₂) ∧
      (∀ i, (polyDef_130 (𝒞.aux_sym_7331 i) (polyDef_21 𝒞 i)).coeff 0 ∣ coeffProdDef 𝒞 k₂) ∧
      (∀ i, (polyDef_130 (𝒞.aux_sym_7331 i) (𝒞.e' i)).coeff 0 ∣ coeffProdDef 𝒞 k₂) ∧
      polyDef_47 𝒞.W (𝒞.e ^ k₂) ∣ coeffProdDef 𝒞 k₂ := by
  unfold coeffProdDef
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem of_poly_ring_hom_lem_31 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (coeffProdDef 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.aux_sym_7331 i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := coeff_lem_28 𝒞 k₂
  have hd : ∀ x, x ∣ coeffProdDef 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact of_poly_ring_hom_lem_13 hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact of_poly_ring_hom_lem_13 (h_step_51707 i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem ne_zero_of_poly_ring_hom_lem_3 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.AuxNs4126 χ A E) (hg : S.AuxStruct27 k₂) : χ (coeffProdDef 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨aux_sym_10916, aux_sym_10943, aux_sym_8111, aux_sym_2703, ge, h_step_43717⟩ := hg
  have h4 : χ ((polyDef_130 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem hW _ χ S.inj.1 S.aux_sym_9828.1).2 fun a => by
      rw [finset_eval_eq_of_poly_lem_3 χ S.aux_sym_9828.1 a]
      exact finset_prod_ne_zero_lem_3 S.inj.1 a
  have h5 : ∀ i, χ ((polyDef_130 (𝒞.aux_sym_7331 i) (derivative (𝒞.aux_sym_7331 i))).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem (h_step_51707 i) _ χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 fun σ => by
      rw [finset_eval_eq_of_poly_lem_3 χ (S.aux_sym_9828.2 i) σ]
      exact finset_prod_ne_zero_lem_3 (S.inj.2 i) σ
  have aux_sym_10106 : ∀ i, χ ((polyDef_130 (𝒞.aux_sym_7331 i) (polyDef_21 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem (h_step_51707 i) _ χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 fun σ => by
      have hd := finset_eval_eq_of_poly_lem_3 χ (eval_sum_eq_of_poly_lem (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 σ
      rw [polyDef_21, eval₂_comp]
      exact hd ▸ finset_prod_ne_zero_lem_3 (aux_sym_2703 i) σ
  have h7 : ∀ i, χ ((polyDef_130 (𝒞.aux_sym_7331 i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem (h_step_51707 i) _ χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 (ge i)
  have h_step_21241 : χ (polyDef_47 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(eval_sum_eq_of_poly_lem hW _ χ S.inj.1 S.aux_sym_9828.1).1]
    simpa only [eval₂_pow] using h_step_43717
  simp only [coeffProdDef, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_10916 aux_sym_10943) aux_sym_8111) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_10106 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h_step_21241

abbrev localizationDef_10 : Type := Localization.Away (coeffProdDef 𝒞 k₂)

def algHomDef_247 (x : B) : localizationDef_10 𝒞 k₂ := Ring.inverse (algebraMap B (localizationDef_10 𝒞 k₂) x)

def polyAlgHomCoeffDef (m a : B[X]) : (localizationDef_10 𝒞 k₂)[X] :=
  C (-algHomDef_247 𝒞 k₂ ((polyDef_130 m a).coeff 0)) *
    (divX ((polyDef_130 m a).map (algebraMap B (localizationDef_10 𝒞 k₂)))).comp (a.map (algebraMap B (localizationDef_10 𝒞 k₂)))

variable (k₁ : ℕ)

def algHomDef_101 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (localizationDef_10 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (localizationDef_10 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (localizationDef_10 𝒞 k₂) 𝒞.vp),
        C (algHomDef_247 𝒞 k₂ 𝒞.β * algHomDef_247 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * algHomDef_247 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (localizationDef_10 𝒞 k₂))]
      (Sum.elim (fun l => C (algHomDef_247 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (localizationDef_10 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.aux_sym_5344 v.2)).map (algebraMap B (localizationDef_10 𝒞 k₂)),
          C (algebraMap B (localizationDef_10 𝒞 k₂) 𝒞.vp) *
            (polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 v.2) (polyDef_21 𝒞 v.2)).comp
              ((𝒞.aux_sym_5344 v.2).map (algebraMap B (localizationDef_10 𝒞 k₂))),
          C (algebraMap B (localizationDef_10 𝒞 k₂) 𝒞.vp) *
            ((polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 v.2) (𝒞.e' v.2)).comp ((𝒞.aux_sym_5344 v.2).map (algebraMap B (localizationDef_10 𝒞 k₂))) *
              (polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 v.2) (polyDef_21 𝒞 v.2)).comp
                ((𝒞.aux_sym_5344 v.2).map (algebraMap B (localizationDef_10 𝒞 k₂))))] v.1)

def ringHomEvalDef_5 {R : Type} [CommRing R] {χ : B →+* R} (φ : localizationDef_10 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) : aux_sym_2427 R η ζ A E where
  s := S.s
  aux_sym_5344 i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (algHomDef_247 𝒞 k₂ 𝒞.D) * (𝒞.aux_sym_5578 i).eval₂ χ (S.ρ i σ)
  aux_sym_2 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (algHomDef_247 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  aux_sym_7971 a := φ (algHomDef_247 𝒞 k₂ 𝒞.β * algHomDef_247 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * algHomDef_247 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (algHomDef_247 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 i) (polyDef_21 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 i) (polyDef_21 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  aux_sym_8261 := χ 𝒞.vp * φ (algHomDef_247 𝒞 k₂ (polyDef_47 𝒞.W (𝒞.e ^ k₂)))

abbrev auxDef_8353 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def polyAlgHomFinsetDef_2 (i : ζ) (u : localizationDef_10 𝒞 k₂) (a : B[X]) (k : ℕ) : localizationDef_10 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((polyDef_94 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (localizationDef_10 𝒞 k₂) ((polyDef_94 𝒞 i).coeff j) *
      (u * algebraMap B (localizationDef_10 𝒞 k₂) (polyDef_47 (𝒞.aux_sym_7331 i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def polyAlgHomCoeffDef_2 : auxDef_8353 η ζ (∑ i, (𝒞.aux_sym_7331 i).natDegree) 𝒞.W.natDegree → localizationDef_10 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (localizationDef_10 𝒞 k₂) 𝒞.vp * algHomDef_247 𝒞 k₂ (polyDef_47 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (localizationDef_10 𝒞 k₂) ((polyDef_94 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => polyAlgHomFinsetDef_2 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => polyAlgHomFinsetDef_2 𝒞 k₂ x.1 (algHomDef_247 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.aux_sym_5578 x.1) x.2) <|
  Sum.elim (fun x => (polyDef_130 (𝒞.W.map (algebraMap B (localizationDef_10 𝒞 k₂))) (algHomDef_101 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => polyDef_47 (𝒞.W.map (algebraMap B (localizationDef_10 𝒞 k₂))) (∏ j, algHomDef_101 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : localizationDef_10 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (localizationDef_10 𝒞 k₂)) = χ)
include hφ

theorem alg_hom_eq_lem_320 (x : B) : φ (algebraMap B (localizationDef_10 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem aux_eq_lem_9537 {x : B} (hx : x ∣ coeffProdDef 𝒞 k₂) : φ (algHomDef_247 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (localizationDef_10 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← alg_hom_eq_lem_320 hφ, ← map_mul, algHomDef_247, Ring.inverse_mul_cancel _ hu, map_one]

theorem eval_eq_of_poly_coeff_lem_5 {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (polyDef_130 m a).coeff 0 ∣ coeffProdDef 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (polyAlgHomCoeffDef 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (localizationDef_10 𝒞 k₂) ((polyDef_130 m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (polyDef_130 m a) = 0 := by
    rw [← eval_map, (eval_sum_eq_of_poly_lem hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := eval_eq_of_poly_ring_hom_lem_5 φ ((polyDef_130 m a).map (algebraMap B (localizationDef_10 𝒞 k₂)))
    (a.map (algebraMap B (localizationDef_10 𝒞 k₂))) (u := algHomDef_247 𝒞 k₂ ((polyDef_130 m a).coeff 0))
    (by rw [coeff_map, algHomDef_247, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem aux_lem_20617 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) :
    S.AuxNs1035 (ringHomEvalDef_5 𝒞 k₂ k₁ φ S) := by
  have hD := aux_eq_lem_9537 hφ (coeff_lem_28 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [ringHomEvalDef_5] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem eval_eq_of_poly_lem_25 (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) (i : ζ) (σ : E i) :
    (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).g' i σ = (polyDef_21 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := finset_eval_eq_of_poly_lem_3 χ (eval_sum_eq_of_poly_lem (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 σ
  rw [polyDef_21, eval₂_comp]
  exact hd.symm

theorem of_poly_lem_164 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) : (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).AuxNs149 k₁ k₂ := by
  obtain ⟨hD, aux_sym_6589, hβ, -, -, hθ, he, aux_sym_6778⟩ := coeff_lem_28 𝒞 k₂
  have hD' := aux_eq_lem_9537 hφ hD
  have hv' := aux_eq_lem_9537 hφ aux_sym_6589
  have hβ' := aux_eq_lem_9537 hφ hβ
  have h_step_2570 := aux_eq_lem_9537 hφ aux_sym_6778
  have h_step_10227 : (φ (algHomDef_247 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have aux_sym_5336 : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have aux_sym_5555 : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [eval_eq_of_poly_lem_25 k₁ hφ h_step_51707]
    exact aux_sym_5336 (eval_eq_of_poly_coeff_lem_5 hφ (h_step_51707 i) _ (hθ i) (S.inj.2 i) (S.aux_sym_9828.2 i) (S.s i a))
  · rw [eval_eq_of_poly_lem_25 k₁ hφ h_step_51707]
    exact aux_sym_5555 (eval_eq_of_poly_coeff_lem_5 hφ (h_step_51707 i) _ (he i) (S.inj.2 i) (S.aux_sym_9828.2 i) (S.s i a))
      (eval_eq_of_poly_coeff_lem_5 hφ (h_step_51707 i) _ (hθ i) (S.inj.2 i) (S.aux_sym_9828.2 i) (S.s i a))
  · simp only [ringHomEvalDef_5, map_mul, map_pow]
    linear_combination (φ (algHomDef_247 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (algHomDef_247 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (algHomDef_247 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_step_10227
  · have hs : ∑ a, (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_2 a ^ k₂ = χ (polyDef_47 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(eval_sum_eq_of_poly_lem hW _ χ S.inj.1 S.aux_sym_9828.1).1]
      simp only [ringHomEvalDef_5, eval₂_pow]
    rw [hs]
    exact aux_sym_5336 h_step_2570

theorem eval_eq_lem_8 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_6666 j a = (algHomDef_101 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := alg_hom_eq_lem_320 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [aux_sym_2427.aux_sym_6666, algHomDef_101, ringHomEvalDef_5, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [aux_sym_2427.aux_sym_6666, algHomDef_101, ringHomEvalDef_5, eval₂_map, hφ, h']
  · fin_cases f <;> simp [aux_sym_2427.aux_sym_6666, algHomDef_101, ringHomEvalDef_5, eval₂_map, eval₂_comp, hφ, h', S.aux_sym_5344]

theorem alg_hom_coeff_of_poly_lem (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (localizationDef_10 𝒞 k₂) ((polyDef_94 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_5344 i σ))).coeff k := by
  rw [alg_hom_eq_lem_320 hφ, ← coeff_map]
  exact congrArg (coeff · k) (eval_sum_eq_of_poly_lem (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2

theorem coeff_eq_of_poly_eval_lem (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) (i : ζ) (u : localizationDef_10 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (polyAlgHomFinsetDef_2 𝒞 k₂ i u a k) = ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_9907 i b).coeff k := by
  have h' := alg_hom_eq_lem_320 hφ
  have hG : (polyDef_94 𝒞 i).map χ = ∏ τ, (X - C ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_5344 i τ)) :=
    (eval_sum_eq_of_poly_lem (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2
  have hn : (∏ τ, (X - C ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_5344 i τ))).natDegree <
      (polyDef_94 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [aux_sym_2427.aux_sym_9907, finset_coeff_lt_of_poly_lem_2 _ _ hn, polyAlgHomFinsetDef_2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (eval_sum_eq_of_poly_lem (h_step_51707 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [ringHomEvalDef_5, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem alg_hom_prod_eq_lem_2 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) :
    (𝒞.W.map (algebraMap B (localizationDef_10 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.aux_sym_9828.1]

theorem alg_hom_coeff_of_poly_lem_2 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.AuxNs4126 χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((polyDef_130 (𝒞.W.map (algebraMap B (localizationDef_10 𝒞 k₂))) (algHomDef_101 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_6666 j a))).coeff k := by
  rw [← coeff_map, (eval_sum_eq_of_poly_lem (hW.map _) (algHomDef_101 𝒞 k₂ k₁ j) φ S.inj.1 (alg_hom_prod_eq_lem_2 hφ S)).2]
  simp only [eval_eq_lem_8 k₁ hφ S]

theorem alg_hom_sum_of_poly_lem (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.AuxNs4126 χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (polyDef_47 (𝒞.W.map (algebraMap B (localizationDef_10 𝒞 k₂))) (∏ j, algHomDef_101 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_6666 j a ^ μ j := by
  rw [(eval_sum_eq_of_poly_lem (hW.map _) _ φ S.inj.1 (alg_hom_prod_eq_lem_2 hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, eval_eq_lem_8 k₁ hφ S]

theorem eq_of_poly_lem_59 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) :
    Set.range (fun x => φ (polyAlgHomCoeffDef_2 𝒞 k₂ k₁ x)) = (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_4531 := by
  have aux_sym_10311 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.aux_sym_9828.1, poly_card_eq_of_finset_lem_6, Finset.card_univ]
  have aux_sym_9789 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.aux_sym_7331 i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.aux_sym_7331 i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_step_51707 i).natDegree_map χ, S.aux_sym_9828.2 i, poly_card_eq_of_finset_lem_6, Finset.card_univ]
  have aux_sym_5214 : ∀ i b, ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_9907 i b).natDegree ≤ ∑ i, (𝒞.aux_sym_7331 i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((poly_card_eq_of_finset_lem_6 _ _).trans_le ((Finset.card_le_univ _).trans (aux_sym_9789 i)))
  have h0 : φ (algebraMap B (localizationDef_10 𝒞 k₂) 𝒞.vp * algHomDef_247 𝒞 k₂ (polyDef_47 𝒞.W (𝒞.e ^ k₂))) =
      (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).aux_sym_8261 := by
    rw [map_mul, alg_hom_eq_lem_320 hφ]
    rfl
  have h1 := alg_hom_coeff_of_poly_lem k₁ hφ h_step_51707 S
  have h2 := fun i => coeff_eq_of_poly_eval_lem k₁ hφ h_step_51707 S i 1 (𝒞.e' i) ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => coeff_eq_of_poly_eval_lem k₁ hφ h_step_51707 S i (algHomDef_247 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.aux_sym_5578 i)
    ((ringHomEvalDef_5 𝒞 k₂ k₁ φ S).ep' i * (ringHomEvalDef_5 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := alg_hom_coeff_of_poly_lem_2 k₁ hφ hW S
  have h5 := alg_hom_sum_of_poly_lem k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq aux_sym_10311.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (coeff_eq_of_poly_lem_63 ((poly_card_eq_of_finset_lem_6 _ _).trans_le (aux_sym_9789 i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (coeff_eq_of_poly_lem_63 (aux_sym_5214 i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (coeff_eq_of_poly_lem_63 (aux_sym_5214 i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (coeff_eq_of_poly_lem_63 ((poly_card_eq_of_finset_lem_6 _ _).trans_le aux_sym_10311.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq aux_sym_10311⟩)))), h5 μ⟩

end Point

def coeffDef_9 : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (polyDef_130 𝒞.W (derivative 𝒞.W)).coeff 0, polyDef_47 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (polyDef_130 (𝒞.aux_sym_7331 v.2) (![derivative (𝒞.aux_sym_7331 v.2), polyDef_21 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem prod_eq_lem_122 : coeffProdDef 𝒞 k₂ = ∏ i, coeffDef_9 𝒞 k₂ i := by
  simp only [coeffProdDef, coeffDef_9, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end AuxNs5881

open AuxNs6441

def auxDef_13983 (G : ℕ) : ℕ :=
  auxDef_10914 G + 1 + (auxDef_10914 G + 1) * G + (auxDef_10914 G + 1) + (G + G + auxDef_10914 G * G) + G * G + G + 1
def auxDef_13955 (G : ℕ) : ℕ := auxDef_10914 (auxDef_13983 G) * auxDef_10914 (auxDef_13983 G) + auxDef_10914 (auxDef_13983 G) + G
def auxDef_11931 (G : ℕ) : ℕ := (5 + 3 * G) * auxDef_13955 G
def auxDef_4423 (G : ℕ) : ℕ := 1 + (auxDef_10914 (auxDef_13983 G) + auxDef_10914 (auxDef_13983 G) * auxDef_13983 G + auxDef_10914 (auxDef_13983 G))
def auxDef_4845 (G : ℕ) : ℕ := G + (2 * (auxDef_4423 G + auxDef_4423 G * G + auxDef_4423 G) + G * G + 2 * G + 3)
def auxDef_11527 (G : ℕ) : ℕ := (3 + 4 * G) * (G * auxDef_4845 G) + auxDef_4845 G + G
def auxDef_8945 (G : ℕ) : ℕ :=
  auxDef_10914 (auxDef_11527 G) * auxDef_10914 (auxDef_11527 G) + auxDef_10914 (auxDef_11527 G) + (auxDef_13955 G + (1 + auxDef_13955 G) + auxDef_10914 G) + G + 1
def auxDef_9285 (G : ℕ) : ℕ :=
  auxDef_8945 G * (auxDef_11931 G + 1) + auxDef_11931 G + auxDef_8945 G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem exists_of_poly_card_lem {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : AuxNs6441 B) (𝒞 : AuxNs2220 B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (h_step_31792 : Φ.F G 𝒞.D) (h_step_14365 : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (aux_sym_8799 : Φ.aux_decl_80.F G 𝒞.W) (h_step_18123 : Φ.aux_decl_80.F G 𝒞.be)
    (aux_sym_3644 : Φ.aux_decl_80.F G 𝒞.e) (aux_sym_4960 : ∀ j, Φ.aux_decl_80.F G (𝒞.y j)) (h_step_54668 : ∀ i, Φ.aux_decl_80.F G (𝒞.aux_sym_5344 i)) (h_step_54610 : ∀ i, Φ.aux_decl_80.F G (𝒞.aux_sym_7331 i))
    (h_step_13231 : ∀ i, Φ.aux_decl_80.F G (𝒞.aux_sym_5578 i)) (h_step_5200 : ∀ i, Φ.aux_decl_80.F G (𝒞.θ i)) (h_step_24472 : ∀ i, Φ.aux_decl_80.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (auxDef_11931 G) (coeffProdDef 𝒞 k₂), ∀ x, (Φ.aux_decl_45 hD).F (auxDef_8945 G) (polyAlgHomCoeffDef_2 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.aux_decl_80.F a q → a ≤ auxDef_13983 G → Φ.aux_decl_80.F (auxDef_13983 G) q := Φ.aux_decl_80.mono
  have aux_sym_2902 : G + 1 ≤ auxDef_13983 G := by unfold auxDef_13983; omega
  have sym : ∀ {m a}, m.Monic → Φ.aux_decl_80.F G m → Φ.aux_decl_80.F (auxDef_13983 G) a → Φ.F (auxDef_13955 G) (polyDef_47 m a) ∧
      Φ.aux_decl_80.F (auxDef_10914 (auxDef_13983 G)) (polyDef_130 m a) ∧ ∀ k, Φ.F (auxDef_13955 G) ((polyDef_130 m a).coeff k) := fun hm h₁ h₂ =>
    have := of_poly_lem_275 Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold auxDef_13955; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold auxDef_13955; omega)⟩
  have cp : ∀ i, Φ.aux_decl_80.F (auxDef_10914 G) (polyDef_94 𝒞 i) := fun i => (of_poly_lem_275 Φ (h_step_51707 i) (h_step_54610 i) (h_step_5200 i)).2
  have h_step_23813 : ∀ i k, Φ.F (auxDef_13955 G) ((polyDef_94 𝒞 i).coeff k) := fun i =>
    (sym (h_step_51707 i) (h_step_54610 i) (up (h_step_5200 i) (by omega))).2.2
  have aux_sym_7125 : ∀ i, Φ.aux_decl_80.F (auxDef_13983 G) (polyDef_21 𝒞 i) := fun i =>
    up (Φ.aux_lem_24472 (Φ.aux_lem_5970 (cp i)) (h_step_5200 i)) (by unfold auxDef_13983; omega)
  have aux_sym_3197 : G ≤ auxDef_13955 G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (auxDef_13955 G) (coeffDef_9 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono h_step_31792 aux_sym_3197, Φ.mono h_step_14365 aux_sym_3197, Φ.mono sβ aux_sym_3197, (sym hW aux_sym_8799 (up (Φ.aux_lem_5970 aux_sym_8799) aux_sym_2902)).2.2 0,
        (sym hW aux_sym_8799 (up (Φ.aux_decl_80.pow aux_sym_3644 (by omega : k₂ ≤ G)) (by unfold auxDef_13983; omega))).1]
    · fin_cases j
      exacts [(sym (h_step_51707 i) (h_step_54610 i) (up (Φ.aux_lem_5970 (h_step_54610 i)) aux_sym_2902)).2.2 0, (sym (h_step_51707 i) (h_step_54610 i) (aux_sym_7125 i)).2.2 0,
        (sym (h_step_51707 i) (h_step_54610 i) (up (h_step_24472 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (auxDef_11931 G) (coeffProdDef 𝒞 k₂) := prod_eq_lem_122 𝒞 k₂ ▸ Φ.aux_decl_100 _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.aux_decl_45 hD).F 1 (algHomDef_247 𝒞 k₂ (coeffDef_9 𝒞 k₂ i)) := fun i =>
    Φ.localization_alg_hom_lem_5 hD ((prod_eq_lem_122 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.aux_decl_100 _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.alg_hom_lem_121 (a := a) (q := q) hD
  have aux_sym_9701 := fun {a x} => Φ.alg_hom_lem_180 (a := a) (x := x) hD
  generalize Φ.aux_decl_45 hD = Ψ at inv mp aux_sym_9701 ⊢
  have aux_sym_4077 : ∀ i {a}, Φ.aux_decl_80.F (auxDef_13983 G) a → Ψ.F 1 (algHomDef_247 𝒞 k₂ ((polyDef_130 (𝒞.aux_sym_7331 i) a).coeff 0)) →
      Ψ.aux_decl_80.F (auxDef_4423 G + auxDef_4423 G * G + auxDef_4423 G)
        ((polyAlgHomCoeffDef 𝒞 k₂ (𝒞.aux_sym_7331 i) a).comp ((𝒞.aux_sym_5344 i).map (algebraMap B (localizationDef_10 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.aux_lem_24472 (Ψ.aux_decl_80.mul (Ψ.aux_lem_22478 (Ψ.neg hi))
      (Ψ.aux_lem_24472 (Ψ.aux_lem_3079 (mp (sym (h_step_51707 i) (h_step_54610 i) ha).2.1)) (mp ha))) (mp (h_step_54668 i))
  have aux_sym_6666 : ∀ j, Ψ.aux_decl_80.F (auxDef_4845 G) (algHomDef_101 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.aux_decl_80.mul (mp aux_sym_3644) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.aux_decl_80.one' _
      · exact Ψ.aux_decl_80.mono (Ψ.aux_lem_22478 (aux_sym_9701 h_step_14365)) (by omega)
      · exact Ψ.aux_decl_80.mono (Ψ.aux_decl_80.mul (Ψ.aux_lem_22478 (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp h_step_18123)) (by omega)
    · exact Ψ.aux_decl_80.mono (Ψ.aux_decl_80.mul (Ψ.aux_lem_22478 (inv (.inl 0))) (mp (aux_sym_4960 l))) (by omega)
    · fin_cases j
      · exact Ψ.aux_decl_80.mono (mp (Φ.aux_lem_24472 (h_step_5200 i) (h_step_54668 i))) (by omega)
      · exact Ψ.aux_decl_80.mono (Ψ.aux_decl_80.mul (Ψ.aux_lem_22478 (aux_sym_9701 h_step_14365)) (aux_sym_4077 i (aux_sym_7125 i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.aux_decl_80.mono (Ψ.aux_decl_80.mul (Ψ.aux_lem_22478 (aux_sym_9701 h_step_14365)) (Ψ.aux_decl_80.mul (aux_sym_4077 i (up (h_step_24472 i) (by omega)) (inv (.inr (2, i))))
          (aux_sym_4077 i (aux_sym_7125 i) (inv (.inr (1, i)))))) (by omega)
  have aux_sym_9907 : ∀ i {u a} k, Ψ.F 1 u → Φ.aux_decl_80.F (G + G) a → Ψ.F (auxDef_8945 G) (polyAlgHomFinsetDef_2 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.aux_lem_504 (a := auxDef_13955 G + (1 + auxDef_13955 G)) (c := auxDef_10914 G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold auxDef_8945; omega)
    have hj' : j - 1 - k ≤ auxDef_10914 G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (aux_sym_9701 (h_step_23813 i j)) (Ψ.mul hu (aux_sym_9701 (sym (h_step_51707 i) (h_step_54610 i)
        (up (Φ.aux_decl_80.mul ha (Φ.aux_decl_80.pow (h_step_5200 i) hj')) (by unfold auxDef_13983; omega))).1))
    · exact Ψ.aux_sym_256 _
  have aux_sym_5687 : Ψ.aux_decl_80.F (auxDef_11527 G) (𝒞.W.map (algebraMap B (localizationDef_10 𝒞 k₂))) := Ψ.aux_decl_80.mono (mp aux_sym_8799) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (aux_sym_9701 h_step_14365) (inv (.inl 4))) (by unfold auxDef_8945; omega)
  · exact Ψ.mono (aux_sym_9701 (h_step_23813 i k)) (by unfold auxDef_8945; omega)
  · exact aux_sym_9907 i k (Ψ.one' 1) (Φ.aux_decl_80.mono (h_step_24472 i) (Nat.le_add_left _ _))
  · exact aux_sym_9907 i k (inv (.inl 0)) (Φ.aux_decl_80.mul (h_step_24472 i) (h_step_13231 i))
  · exact Ψ.mono ((of_poly_lem_275 Ψ (hW.map _) aux_sym_5687 (Ψ.aux_decl_80.mono (aux_sym_6666 j) (by unfold auxDef_11527; omega))).2.2 k) (by unfold auxDef_8945; omega)
  · refine Ψ.mono (of_poly_lem_275 Ψ (hW.map _) aux_sym_5687 (Ψ.aux_decl_80.mono (Ψ.aux_decl_80.aux_decl_100 (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.aux_decl_80.pow (aux_sym_6666 j) ((μ j).2.le.trans aux_sym_8799.1)) (by unfold auxDef_11527; omega))).1 (by unfold auxDef_8945; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem aux_lem_24755 : auxDef_8966 auxDef_9285 := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW h_step_51707 hG ⟨⟨s1, s2, aux_sym_7098⟩, ⟨aux_sym_9858, aux_sym_4813, aux_sym_2697⟩, aux_sym_6329, h_step_12797⟩
  obtain ⟨hD, hb⟩ := exists_of_poly_card_lem (mvpolyFinsetSumDef ι) 𝒞 hW h_step_51707 hG s1 s2 aux_sym_7098 (of_mvpoly_lem_92 aux_sym_9858) (of_mvpoly_lem_92 aux_sym_4813) (of_mvpoly_lem_92 aux_sym_2697)
    (fun j => of_mvpoly_lem_92 (aux_sym_6329 j)) (fun i => of_mvpoly_lem_92 (h_step_12797 i).1) (fun i => of_mvpoly_lem_92 (h_step_12797 i).2.1)
    (fun i => of_mvpoly_lem_92 (h_step_12797 i).2.2.1) (fun i => of_mvpoly_lem_92 (h_step_12797 i).2.2.2.1) fun i => of_mvpoly_lem_92 (h_step_12797 i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (auxDef_8353 η ζ (∑ i, (𝒞.aux_sym_7331 i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨coeffProdDef 𝒞 k₂, _, auxDef_8945 G, b ∘ ε, fun R _ _ χ => ⟨of_poly_ring_hom_lem_31 hW h_step_51707 χ, fun A E _ _ _ S =>
    ⟨ne_zero_of_poly_ring_hom_lem_3 hW h_step_51707 S, fun hu => ?_⟩⟩, ?_, by unfold auxDef_9285; omega,
    (mvpolyFinsetSumDef ι).mono hD (by unfold auxDef_9285; omega), fun a => (mvpolyFinsetSumDef ι).mono (hs _) (by unfold auxDef_9285; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := localizationDef_10 𝒞 k₂) (coeffProdDef 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (coeffProdDef 𝒞 k₂) hu (polyAlgHomCoeffDef_2 𝒞 k₂ k₁ x)) ∘ ε, aux_lem_20617 k₁ hφ S,
      of_poly_lem_164 k₁ hφ hW h_step_51707 S, fun a => ?_, (ε.surjective.range_comp _).trans (eq_of_poly_lem_59 k₁ hφ hW h_step_51707 S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← alg_hom_eq_lem_320 hφ (b (ε a)), ← hb, map_mul,
      alg_hom_eq_lem_320 hφ, map_pow]
  · have d1 : ∑ i, (𝒞.aux_sym_7331 i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (h_step_12797 i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right aux_sym_9858.1 2)
    have h3 := (Nat.pow_le_pow_left (aux_sym_9858.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, auxDef_9285]
    rw [Nat.succ_eq_add_one] at h3
    omega

end aux_sym_5167.aux_sym_10678.Loc.PolyMatrixNs33
