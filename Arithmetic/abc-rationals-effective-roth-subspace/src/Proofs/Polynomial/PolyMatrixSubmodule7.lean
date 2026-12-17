import Mathlib

noncomputable section

namespace aux_sym_4781

open Polynomial Module

section
variable {R : Type} [CommRing R]

def polySumDef_27 {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem coeff_lt_lem_9 {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polySumDef_27 v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [polySumDef_27, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

theorem coeff_eq_of_poly_lem_37 {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polySumDef_27 (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeff_lt_lem_9]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeff_eq_zero_of_poly_lem_7 {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def polyDef_186 (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def matrixCoeffDef_5 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (polyDef_186 e D δ φ j).coeff i

theorem eq_of_poly_ring_hom_lem_53 {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (matrixCoeffDef_5 e D δ φ).map f = matrixCoeffDef_5 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [matrixCoeffDef_5, polyDef_186, ← coeff_map, Polynomial.map_mul]

theorem sum_of_poly_lem_2 (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • polyDef_186 e D δ φ j =
      polySumDef_27 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polySumDef_27 (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, polyDef_186, Fin.addCases_left, Fin.addCases_right,
    polySumDef_27, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

theorem aux_sym_2414 (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (matrixCoeffDef_5 e D δ φ).mulVec c i = (∑ j, c j • polyDef_186 e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, matrixCoeffDef_5, finsetSum_coeff, mul_comm]

theorem coeff_eq_zero_of_poly_lem_3 {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (polyDef_186 e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [polyDef_186, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

private theorem matrix_iff_of_poly_lem {e D : ℕ} {δ φ : R[X]}
    (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e) (c : Fin (e + D) → R) :
    (matrixCoeffDef_5 e D δ φ).mulVec c = 0 ↔
      polySumDef_27 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polySumDef_27 (fun j : Fin D => c (Fin.natAdd e j)) * φ = 0 := by
  rw [← sum_of_poly_lem_2]
  refine ⟨fun hc ↦ ?_, fun hc ↦ funext fun i ↦ by simp [aux_sym_2414, hc]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < e + D
  · simpa [aux_sym_2414] using congrFun hc ⟨i, hi⟩
  · simp [finsetSum_coeff, coeff_eq_zero_of_poly_lem_3 hδ hφ _ (not_lt.1 hi)]

private theorem aux_sym_3057 {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

private def polyLinearMapDef_5 (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

section
variable {K : Type} [Field K]

theorem poly_le_lem_53 {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (aux_sym_6035 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (matrixCoeffDef_5 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have aux_sym_8602 : h ≠ 0 := left_ne_zero_of_mul aux_sym_6035
  have aux_sym_6898 : δ' ≠ 0 := right_ne_zero_of_mul aux_sym_6035
  set k := h.natDegree
  have h_step_19852 : k + δ'.natDegree ≤ D := (natDegree_mul aux_sym_8602 aux_sym_6898).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | h_step_37511
    · simp
    · have := (natDegree_mul aux_sym_8602 h_step_37511).symm.le.trans hφ
      exact coeff_eq_zero_of_poly_lem_7 (fun _ ↦ aux_sym_3057 hw) le_rfl i (by omega)
  have aux_sym_6589 : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
    coeff_eq_zero_of_poly_lem_7 (fun _ ↦ aux_sym_3057 hw) (natDegree_neg δ').le i
      (by omega)
  let Ψ : degreeLT K k →ₗ[K] Fin (e + D) → K :=
    LinearMap.pi (Fin.addCases
      (fun j : Fin e ↦ lcoeff K j ∘ₗ LinearMap.mulRight K φ' ∘ₗ (degreeLT K k).subtype)
      (fun j : Fin D ↦ lcoeff K j ∘ₗ LinearMap.mulRight K (-δ') ∘ₗ (degreeLT K k).subtype))
  have aux_sym_5181 :
      LinearMap.range Ψ ≤ LinearMap.ker (matrixCoeffDef_5 e D (h * δ') (h * φ')).mulVecLin := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_iff_of_poly_lem hδ hφ]
    simp only [Ψ, LinearMap.pi_apply, Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply,
      lcoeff_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    rw [coeff_eq_of_poly_lem_37 (hu w hw), coeff_eq_of_poly_lem_37 (aux_sym_6589 w hw)]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ hw0
    have : w * -δ' = 0 := by
      ext i
      rcases lt_or_ge i D with hi | hi
      · rw [coeff_zero]
        have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simpa only [Ψ, LinearMap.pi_apply, Fin.addCases_right, LinearMap.comp_apply, lcoeff_apply,
          LinearMap.mulRight_apply, Submodule.subtype_apply, Pi.zero_apply, mul_neg, coeff_neg,
          neg_eq_zero] using this
      · exact aux_sym_6589 w hw i hi
    simpa [aux_sym_6898, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono aux_sym_5181)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (matrixCoeffDef_5 e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

theorem poly_le_lem_86 [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D)
    (aux_sym_6035 : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (matrixCoeffDef_5 e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ aux_sym_6035 ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd aux_sym_6035
  have h_step_32629 : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have aux_sym_6898 : δ / g ≠ 0 := fun h ↦ aux_sym_6035 (by rw [← h_step_32629, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 aux_sym_6898, h_step_32629, hδ]
  let Θ :
      LinearMap.ker (matrixCoeffDef_5 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (polyLinearMapDef_5 D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have aux_sym_6589 : polySumDef_27 (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← coeff_eq_of_poly_lem_37 (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, aux_sym_3057 hr (by omega), neg_zero]]
      refine congrArg polySumDef_27 (funext fun j ↦ ?_)
      simpa [Θ, polyLinearMapDef_5, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (matrix_iff_of_poly_lem hδ.le hφ c).1 hc
    rw [aux_sym_6589] at hu
    set u := polySumDef_27 (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * h_step_32629 - hu⟩
      by_contra aux_sym_8036
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) aux_sym_8036
      have := (natDegree_lt_iff_degree_lt aux_sym_8036).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [aux_sym_6035] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, coeff_lt_lem_9] using congrArg (coeff · j) hu0
      | right j => simpa [coeff_lt_lem_9] using congrArg (coeff · j) aux_sym_6589
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixCoeffDef_5 e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end aux_sym_4781
