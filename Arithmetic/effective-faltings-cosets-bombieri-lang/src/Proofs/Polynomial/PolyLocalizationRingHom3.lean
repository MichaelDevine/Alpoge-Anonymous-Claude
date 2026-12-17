module
public import Proofs.General.AuxLemmas67

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.PolyLocalizationNs2
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def polyFinsetCoeffDef_23 (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem eval_eq_of_poly_lem_2 {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * polyFinsetCoeffDef_23 n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold polyFinsetCoeffDef_23
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem finset_coeff_lt_of_poly_lem (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (polyFinsetCoeffDef_23 n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold polyFinsetCoeffDef_23
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem finset_prod_eq_of_poly_lem [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = polyFinsetCoeffDef_23 n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), eval_eq_of_poly_lem_2 hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem finset_coeff_lt_of_poly_lem_2 [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = polyFinsetCoeffDef_23 n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => finset_prod_eq_of_poly_lem c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, finset_coeff_lt_of_poly_lem, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem finset_eval_eq_lem_5 {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem eval_eq_of_poly_ring_hom_lem_5 {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem coeff_eq_of_poly_lem_63 {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem finset_eval_eq_of_poly_lem_3 {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, finset_eval_eq_lem_5]

theorem finset_prod_ne_zero_lem_3 {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem coeff_ne_zero_of_poly_ring_hom_lem {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section h_step_28144
variable (hS : polyRingHomCoeffDef) {B : Type} [CommRing B]

open Classical in
def polyDef_47 (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def polyDef_130 (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem eval_sum_eq_of_poly_lem {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (polyDef_47 hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (polyDef_130 hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold polyDef_47 polyDef_130
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem of_poly_ring_hom_lem_13 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((polyDef_130 hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold polyDef_130 at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end h_step_28144

section AuxNs5881
variable (hS : polyRingHomCoeffDef) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : AuxNs2220 B η ζ)

def polyDef_94 (i : ζ) : B[X] := polyDef_130 hS (𝒞.aux_sym_7331 i) (𝒞.θ i)

def polyDef_21 (i : ζ) : B[X] := (derivative (polyDef_94 hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def coeffProdDef : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (polyDef_130 hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (polyDef_130 hS (𝒞.aux_sym_7331 i) (derivative (𝒞.aux_sym_7331 i))).coeff 0) *
    (∏ i, (polyDef_130 hS (𝒞.aux_sym_7331 i) (polyDef_21 hS 𝒞 i)).coeff 0) *
    (∏ i, (polyDef_130 hS (𝒞.aux_sym_7331 i) (𝒞.e' i)).coeff 0) * polyDef_47 hS 𝒞.W (𝒞.e ^ k₂)

theorem coeff_lem_28 :
    𝒞.D ∣ coeffProdDef hS 𝒞 k₂ ∧ 𝒞.vp ∣ coeffProdDef hS 𝒞 k₂ ∧ 𝒞.β ∣ coeffProdDef hS 𝒞 k₂ ∧
      (polyDef_130 hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ coeffProdDef hS 𝒞 k₂ ∧
      (∀ i, (polyDef_130 hS (𝒞.aux_sym_7331 i) (derivative (𝒞.aux_sym_7331 i))).coeff 0 ∣ coeffProdDef hS 𝒞 k₂) ∧
      (∀ i, (polyDef_130 hS (𝒞.aux_sym_7331 i) (polyDef_21 hS 𝒞 i)).coeff 0 ∣ coeffProdDef hS 𝒞 k₂) ∧
      (∀ i, (polyDef_130 hS (𝒞.aux_sym_7331 i) (𝒞.e' i)).coeff 0 ∣ coeffProdDef hS 𝒞 k₂) ∧
      polyDef_47 hS 𝒞.W (𝒞.e ^ k₂) ∣ coeffProdDef hS 𝒞 k₂ := by
  unfold coeffProdDef
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem of_poly_ring_hom_lem_31 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (coeffProdDef hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.aux_sym_7331 i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := coeff_lem_28 hS 𝒞 k₂
  have hd : ∀ x, x ∣ coeffProdDef hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact of_poly_ring_hom_lem_13 hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact of_poly_ring_hom_lem_13 hS (h_step_51707 i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem ne_zero_of_poly_ring_hom_lem_3 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.AuxNs4126 χ A E) (hg : S.AuxStruct27 k₂) : χ (coeffProdDef hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨aux_sym_10916, aux_sym_10943, aux_sym_8111, aux_sym_2703, ge, h_step_43717⟩ := hg
  have h4 : χ ((polyDef_130 hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem hS hW _ χ S.inj.1 S.aux_sym_9828.1).2 fun a => by
      rw [finset_eval_eq_of_poly_lem_3 χ S.aux_sym_9828.1 a]
      exact finset_prod_ne_zero_lem_3 S.inj.1 a
  have h5 : ∀ i, χ ((polyDef_130 hS (𝒞.aux_sym_7331 i) (derivative (𝒞.aux_sym_7331 i))).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem hS (h_step_51707 i) _ χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 fun σ => by
      rw [finset_eval_eq_of_poly_lem_3 χ (S.aux_sym_9828.2 i) σ]
      exact finset_prod_ne_zero_lem_3 (S.inj.2 i) σ
  have aux_sym_10106 : ∀ i, χ ((polyDef_130 hS (𝒞.aux_sym_7331 i) (polyDef_21 hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem hS (h_step_51707 i) _ χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 fun σ => by
      have hd := finset_eval_eq_of_poly_lem_3 χ (eval_sum_eq_of_poly_lem hS (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 σ
      rw [polyDef_21, eval₂_comp]
      exact hd ▸ finset_prod_ne_zero_lem_3 (aux_sym_2703 i) σ
  have h7 : ∀ i, χ ((polyDef_130 hS (𝒞.aux_sym_7331 i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    coeff_ne_zero_of_poly_ring_hom_lem χ (eval_sum_eq_of_poly_lem hS (h_step_51707 i) _ χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 (ge i)
  have h_step_21241 : χ (polyDef_47 hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(eval_sum_eq_of_poly_lem hS hW _ χ S.inj.1 S.aux_sym_9828.1).1]
    simpa only [eval₂_pow] using h_step_43717
  simp only [coeffProdDef, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_10916 aux_sym_10943) aux_sym_8111) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_10106 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h_step_21241

abbrev localizationDef_10 : Type := Localization.Away (coeffProdDef hS 𝒞 k₂)

def algHomDef_247 (x : B) : localizationDef_10 hS 𝒞 k₂ := Ring.inverse (algebraMap B (localizationDef_10 hS 𝒞 k₂) x)

def polyAlgHomCoeffDef (m a : B[X]) : (localizationDef_10 hS 𝒞 k₂)[X] :=
  C (-algHomDef_247 hS 𝒞 k₂ ((polyDef_130 hS m a).coeff 0)) *
    (divX ((polyDef_130 hS m a).map (algebraMap B (localizationDef_10 hS 𝒞 k₂)))).comp (a.map (algebraMap B (localizationDef_10 hS 𝒞 k₂)))

variable (k₁ : ℕ)

def algHomDef_101 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (localizationDef_10 hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (localizationDef_10 hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (localizationDef_10 hS 𝒞 k₂) 𝒞.vp),
        C (algHomDef_247 hS 𝒞 k₂ 𝒞.β * algHomDef_247 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * algHomDef_247 hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))]
      (Sum.elim (fun l => C (algHomDef_247 hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.aux_sym_5344 v.2)).map (algebraMap B (localizationDef_10 hS 𝒞 k₂)),
          C (algebraMap B (localizationDef_10 hS 𝒞 k₂) 𝒞.vp) *
            (polyAlgHomCoeffDef hS 𝒞 k₂ (𝒞.aux_sym_7331 v.2) (polyDef_21 hS 𝒞 v.2)).comp
              ((𝒞.aux_sym_5344 v.2).map (algebraMap B (localizationDef_10 hS 𝒞 k₂))),
          C (algebraMap B (localizationDef_10 hS 𝒞 k₂) 𝒞.vp) *
            ((polyAlgHomCoeffDef hS 𝒞 k₂ (𝒞.aux_sym_7331 v.2) (𝒞.e' v.2)).comp ((𝒞.aux_sym_5344 v.2).map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) *
              (polyAlgHomCoeffDef hS 𝒞 k₂ (𝒞.aux_sym_7331 v.2) (polyDef_21 hS 𝒞 v.2)).comp
                ((𝒞.aux_sym_5344 v.2).map (algebraMap B (localizationDef_10 hS 𝒞 k₂))))] v.1)

def ringHomEvalDef_5 {R : Type} [CommRing R] {χ : B →+* R} (φ : localizationDef_10 hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) : aux_sym_2427 R η ζ A E where
  s := S.s
  aux_sym_5344 i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (algHomDef_247 hS 𝒞 k₂ 𝒞.D) * (𝒞.aux_sym_5578 i).eval₂ χ (S.ρ i σ)
  aux_sym_2 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (algHomDef_247 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  aux_sym_7971 a := φ (algHomDef_247 hS 𝒞 k₂ 𝒞.β * algHomDef_247 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * algHomDef_247 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (algHomDef_247 hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (polyAlgHomCoeffDef hS 𝒞 k₂ (𝒞.aux_sym_7331 i) (polyDef_21 hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((polyAlgHomCoeffDef hS 𝒞 k₂ (𝒞.aux_sym_7331 i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (polyAlgHomCoeffDef hS 𝒞 k₂ (𝒞.aux_sym_7331 i) (polyDef_21 hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  aux_sym_8261 := χ 𝒞.vp * φ (algHomDef_247 hS 𝒞 k₂ (polyDef_47 hS 𝒞.W (𝒞.e ^ k₂)))

abbrev auxDef_8353 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def polyAlgHomFinsetDef_2 (i : ζ) (u : localizationDef_10 hS 𝒞 k₂) (a : B[X]) (k : ℕ) : localizationDef_10 hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((polyDef_94 hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (localizationDef_10 hS 𝒞 k₂) ((polyDef_94 hS 𝒞 i).coeff j) *
      (u * algebraMap B (localizationDef_10 hS 𝒞 k₂) (polyDef_47 hS (𝒞.aux_sym_7331 i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def polyAlgHomCoeffDef_2 : auxDef_8353 η ζ (∑ i, (𝒞.aux_sym_7331 i).natDegree) 𝒞.W.natDegree → localizationDef_10 hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (localizationDef_10 hS 𝒞 k₂) 𝒞.vp * algHomDef_247 hS 𝒞 k₂ (polyDef_47 hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (localizationDef_10 hS 𝒞 k₂) ((polyDef_94 hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => polyAlgHomFinsetDef_2 hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => polyAlgHomFinsetDef_2 hS 𝒞 k₂ x.1 (algHomDef_247 hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.aux_sym_5578 x.1) x.2) <|
  Sum.elim (fun x => (polyDef_130 hS (𝒞.W.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) (algHomDef_101 hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => polyDef_47 hS (𝒞.W.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) (∏ j, algHomDef_101 hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : localizationDef_10 hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (localizationDef_10 hS 𝒞 k₂)) = χ)
include hφ

theorem alg_hom_eq_lem_320 (x : B) : φ (algebraMap B (localizationDef_10 hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem aux_eq_lem_9537 {x : B} (hx : x ∣ coeffProdDef hS 𝒞 k₂) : φ (algHomDef_247 hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (localizationDef_10 hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← alg_hom_eq_lem_320 hφ, ← map_mul, algHomDef_247, Ring.inverse_mul_cancel _ hu, map_one]

theorem eval_eq_of_poly_coeff_lem_5 {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (polyDef_130 hS m a).coeff 0 ∣ coeffProdDef hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (polyAlgHomCoeffDef hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (localizationDef_10 hS 𝒞 k₂) ((polyDef_130 hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (polyDef_130 hS m a) = 0 := by
    rw [← eval_map, (eval_sum_eq_of_poly_lem hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := eval_eq_of_poly_ring_hom_lem_5 φ ((polyDef_130 hS m a).map (algebraMap B (localizationDef_10 hS 𝒞 k₂)))
    (a.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) (u := algHomDef_247 hS 𝒞 k₂ ((polyDef_130 hS m a).coeff 0))
    (by rw [coeff_map, algHomDef_247, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem aux_lem_20617 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) :
    S.AuxNs1035 (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S) := by
  have hD := aux_eq_lem_9537 hφ (coeff_lem_28 hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [ringHomEvalDef_5] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem eval_eq_of_poly_lem_25 (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) (i : ζ) (σ : E i) :
    (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).g' i σ = (polyDef_21 hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := finset_eval_eq_of_poly_lem_3 χ (eval_sum_eq_of_poly_lem hS (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2 σ
  rw [polyDef_21, eval₂_comp]
  exact hd.symm

theorem of_poly_lem_164 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) : (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).AuxNs149 k₁ k₂ := by
  obtain ⟨hD, aux_sym_6589, hβ, -, -, hθ, he, aux_sym_6778⟩ := coeff_lem_28 hS 𝒞 k₂
  have hD' := aux_eq_lem_9537 hφ hD
  have hv' := aux_eq_lem_9537 hφ aux_sym_6589
  have hβ' := aux_eq_lem_9537 hφ hβ
  have h_step_2570 := aux_eq_lem_9537 hφ aux_sym_6778
  have h_step_10227 : (φ (algHomDef_247 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (algHomDef_247 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (algHomDef_247 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (algHomDef_247 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_step_10227
  · have hs : ∑ a, (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_2 a ^ k₂ = χ (polyDef_47 hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(eval_sum_eq_of_poly_lem hS hW _ χ S.inj.1 S.aux_sym_9828.1).1]
      simp only [ringHomEvalDef_5, eval₂_pow]
    rw [hs]
    exact aux_sym_5336 h_step_2570

theorem eval_eq_lem_8 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_6666 j a = (algHomDef_101 hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := alg_hom_eq_lem_320 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [aux_sym_2427.aux_sym_6666, algHomDef_101, ringHomEvalDef_5, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [aux_sym_2427.aux_sym_6666, algHomDef_101, ringHomEvalDef_5, eval₂_map, hφ, h']
  · fin_cases f <;> simp [aux_sym_2427.aux_sym_6666, algHomDef_101, ringHomEvalDef_5, eval₂_map, eval₂_comp, hφ, h', S.aux_sym_5344]

theorem alg_hom_coeff_of_poly_lem (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (localizationDef_10 hS 𝒞 k₂) ((polyDef_94 hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_5344 i σ))).coeff k := by
  rw [alg_hom_eq_lem_320 hφ, ← coeff_map]
  exact congrArg (coeff · k) (eval_sum_eq_of_poly_lem hS (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2

theorem coeff_eq_of_poly_eval_lem (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) (i : ζ) (u : localizationDef_10 hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (polyAlgHomFinsetDef_2 hS 𝒞 k₂ i u a k) = ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_9907 i b).coeff k := by
  have h' := alg_hom_eq_lem_320 hφ
  have hG : (polyDef_94 hS 𝒞 i).map χ = ∏ τ, (X - C ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_5344 i τ)) :=
    (eval_sum_eq_of_poly_lem hS (h_step_51707 i) (𝒞.θ i) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).2
  have hn : (∏ τ, (X - C ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_5344 i τ))).natDegree <
      (polyDef_94 hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [aux_sym_2427.aux_sym_9907, finset_coeff_lt_of_poly_lem_2 _ _ hn, polyAlgHomFinsetDef_2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (eval_sum_eq_of_poly_lem hS (h_step_51707 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.aux_sym_9828.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [ringHomEvalDef_5, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem alg_hom_prod_eq_lem_2 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.AuxNs4126 χ A E) :
    (𝒞.W.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.aux_sym_9828.1]

theorem alg_hom_coeff_of_poly_lem_2 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.AuxNs4126 χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((polyDef_130 hS (𝒞.W.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) (algHomDef_101 hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_6666 j a))).coeff k := by
  rw [← coeff_map, (eval_sum_eq_of_poly_lem hS (hW.map _) (algHomDef_101 hS 𝒞 k₂ k₁ j) φ S.inj.1 (alg_hom_prod_eq_lem_2 hφ S)).2]
  simp only [eval_eq_lem_8 k₁ hφ S]

theorem alg_hom_sum_of_poly_lem (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.AuxNs4126 χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (polyDef_47 hS (𝒞.W.map (algebraMap B (localizationDef_10 hS 𝒞 k₂))) (∏ j, algHomDef_101 hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_6666 j a ^ μ j := by
  rw [(eval_sum_eq_of_poly_lem hS (hW.map _) _ φ S.inj.1 (alg_hom_prod_eq_lem_2 hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, eval_eq_lem_8 k₁ hφ S]

omit hφ in
theorem poly_card_eq_of_finset_lem_6 {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem eq_of_poly_lem_59 (hW : 𝒞.W.Monic) (h_step_51707 : ∀ i, (𝒞.aux_sym_7331 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.AuxNs4126 χ A E) :
    Set.range (fun x => φ (polyAlgHomCoeffDef_2 hS 𝒞 k₂ k₁ x)) = (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_4531 := by
  have aux_sym_10311 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.aux_sym_9828.1, poly_card_eq_of_finset_lem_6, Finset.card_univ]
  have aux_sym_9789 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.aux_sym_7331 i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.aux_sym_7331 i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_step_51707 i).natDegree_map χ, S.aux_sym_9828.2 i, poly_card_eq_of_finset_lem_6, Finset.card_univ]
  have aux_sym_5214 : ∀ i b, ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_9907 i b).natDegree ≤ ∑ i, (𝒞.aux_sym_7331 i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((poly_card_eq_of_finset_lem_6 _ _).trans_le ((Finset.card_le_univ _).trans (aux_sym_9789 i)))
  have h0 : φ (algebraMap B (localizationDef_10 hS 𝒞 k₂) 𝒞.vp * algHomDef_247 hS 𝒞 k₂ (polyDef_47 hS 𝒞.W (𝒞.e ^ k₂))) =
      (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).aux_sym_8261 := by
    rw [map_mul, alg_hom_eq_lem_320 hφ]
    rfl
  have h1 := alg_hom_coeff_of_poly_lem k₁ hφ h_step_51707 S
  have h2 := fun i => coeff_eq_of_poly_eval_lem k₁ hφ h_step_51707 S i 1 (𝒞.e' i) ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => coeff_eq_of_poly_eval_lem k₁ hφ h_step_51707 S i (algHomDef_247 hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.aux_sym_5578 i)
    ((ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).ep' i * (ringHomEvalDef_5 hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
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
end AuxNs5881
end aux_sym_5167.aux_sym_10678.Loc.PolyLocalizationNs2

namespace aux_sym_5167.aux_sym_10678.Loc
open PolyLocalizationNs2

theorem aux_lem_19268 : auxDef_3448 := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW h_step_51707
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (coeffProdDef hS 𝒞 k₂))
    (polyAlgHomCoeffDef_2 hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (auxDef_8353 η ζ (∑ i, (𝒞.aux_sym_7331 i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨coeffProdDef hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨of_poly_ring_hom_lem_31 hW h_step_51707 χ, fun A E _ _ _ S =>
    ⟨ne_zero_of_poly_ring_hom_lem_3 hW h_step_51707 S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := localizationDef_10 hS 𝒞 k₂) (coeffProdDef hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (coeffProdDef hS 𝒞 k₂) hu (polyAlgHomCoeffDef_2 hS 𝒞 k₂ k₁ x)) ∘ ε, aux_lem_20617 k₁ hφ S,
    of_poly_lem_164 k₁ hφ hW h_step_51707 S, fun a => ?_, (ε.surjective.range_comp _).trans (eq_of_poly_lem_59 k₁ hφ hW h_step_51707 S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← alg_hom_eq_lem_320 hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    alg_hom_eq_lem_320 hφ, map_pow]

end aux_sym_5167.aux_sym_10678.Loc
