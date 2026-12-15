module
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville Arithmetic2.V Polynomial

namespace PolynomialRingsAlgebraNs

section Algebra
variable {S : Type} [CommRing S]

theorem polynomial_rings_eq_lem_2288 {d w b t β matrixMatrixDef_114 : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * matrixMatrixDef_114) : d * β = matrixMatrixDef_114 :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem polynomial_rings_eq_lem_4982 {d w b t u Z c P : S} {K j : ℕ} (h_step_hyp_45132 : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_hyp_45132
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem polynomial_rings_eq_lem_6566 {d w b' matrixMatrixDef_114 t u Z c P : S} {K j : ℕ} (h_step_hyp_45132 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * matrixMatrixDef_114) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * matrixMatrixDef_114) * t * Z = d * w ^ (K - j) * b' * t * c * P) : matrixMatrixDef_114 * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_hyp_45132
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination matrixMatrixDef_114 * h - (d * b' * matrixMatrixDef_114 * t * c * P * w ^ (K - j)) * hq + (d * b' * matrixMatrixDef_114 * t * c * P * u ^ j) * hK)

theorem polynomial_rings_eq_lem_5076 {d w b t u Z g : S} {K e : ℕ} (h_le_hyp_2834 : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_le_hyp_2834
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem polynomial_rings_eq_lem_3666 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem polynomial_rings_eq_lem_4972 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem polynomial_rings_eq_lem_3812 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem sum_mem_lem_1912 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def IsTensorLiouvilleEqPred10 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def mvpolyPolyMvpolyDef_134 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (IsTensorLiouvilleEqPred10 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem polynomial_rings_eq_lem_4474 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (abelianHeightsDef_36 c x).comp (IsTensorLiouvilleEqPred10 γ σ ν) = abelianHeightsDef_36 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [abelianHeightsDef_36, IsTensorLiouvilleEqPred10])
    (fun i => by rcases i with g | l <;> simp [abelianHeightsDef_36, IsTensorLiouvilleEqPred10])

theorem polynomial_rings_eq_of_mvpoly_poly_lem_848 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    abelianHeightsDef_36 c x (mvpolyPolyMvpolyDef_134 a) = (a.map (abelianHeightsDef_36 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvpolyPolyMvpolyDef_134, hom_eval₂, polynomial_rings_eq_lem_4474, eval_map]
  congr 1
  simp [abelianHeightsDef_36]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_576 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_1352 c x 0 (C a) = abelianHeightsDef_36 c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def polynomialRingsDef_338 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvpolyPolyMvpolyDef_134 (derivative 𝒜.W)

def polynomialRingsDef_1234 : ℕ := 𝒜.W.natDegree + M + 1

def mvpolyPolyNatDegDef_2 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvpolyPolyMvpolyDef_134 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvpolyPolyMvpolyDef_134 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def mvpolyPolyDef_1080 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)) * X) τ

def mvpolyPolyCoeffDef_24 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvpolyPolyDef_1080 𝒜 τ).natDegree + 1),
    (mvpolyPolyDef_1080 𝒜 τ).coeff k * (polynomialRingsDef_338 𝒜 ^ 𝒜.W.natDegree) ^ ((mvpolyPolyDef_1080 𝒜 τ).natDegree - k)

theorem mvpoly_poly_nat_deg_eq_lem_10 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜) = 1) :
    abelianHeightsDef_36 c x (mvpolyPolyCoeffDef_24 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_1080 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => abelianHeightsDef_36 c x (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_142 (eval₂RingHom (abelianHeightsDef_36 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc abelianHeightsDef_36 c x (mvpolyPolyCoeffDef_24 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_1080 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((mvpolyPolyDef_1080 𝒜 τ).natDegree + 1),
          abelianHeightsDef_36 c x ((mvpolyPolyDef_1080 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [mvpolyPolyCoeffDef_24, map_sum]
        simp only [map_mul, map_pow]
        exact sum_mem_lem_1912 _ _ _ _ hs
    _ = (mvpolyPolyDef_1080 𝒜 τ).eval₂ (abelianHeightsDef_36 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [mvpolyPolyDef_1080, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def mvpolyPolyProdDef_38 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvpolyPolyMvpolyDef_134 (𝒜.β f)

def mvpolyPolyDerivDef : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  IsTensorLiouvilleEqPred10 γ σ ν 𝒜.D * polynomialRingsDef_338 𝒜 ^ polynomialRingsDef_1234 𝒜 M * mvpolyPolyProdDef_38 𝒜 * mvpolyPolyCoeffDef_24 𝒜 τ

def abelian_heights_le_lem_14 (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => IsTensorLiouvilleEqPred10 γ σ ν 𝒜.D * polynomialRingsDef_338 𝒜 ^ (polynomialRingsDef_1234 𝒜 M - (𝒜.W.natDegree - j)) * mvpolyPolyProdDef_38 𝒜 * mvpolyPolyCoeffDef_24 𝒜 τ *
      mvpolyPolyNatDegDef_2 𝒜 j
  | .inr (.inl (some i, j)) => polynomialRingsDef_338 𝒜 ^ (polynomialRingsDef_1234 𝒜 M - j) * mvpolyPolyProdDef_38 𝒜 * mvpolyPolyCoeffDef_24 𝒜 τ *
      mvpolyPolyMvpolyDef_134 (hasseDeriv j (𝒜.z f i)) * (-mvpolyPolyMvpolyDef_134 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => IsTensorLiouvilleEqPred10 γ σ ν 𝒜.D * polynomialRingsDef_338 𝒜 ^ (polynomialRingsDef_1234 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvpolyPolyMvpolyDef_134 (𝒜.β g)) * mvpolyPolyCoeffDef_24 𝒜 τ *
      mvpolyPolyMvpolyDef_134 (hasseDeriv j (𝒜.β f)) * (-mvpolyPolyMvpolyDef_134 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => IsTensorLiouvilleEqPred10 γ σ ν 𝒜.D * polynomialRingsDef_338 𝒜 ^ polynomialRingsDef_1234 𝒜 M * mvpolyPolyProdDef_38 𝒜 *
      (polynomialRingsDef_338 𝒜 ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_1080 𝒜 τ).natDegree

def ArtinGaloisStruct12 : CombinatoricsGraphNs30 γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := mvpolyPolyDerivDef 𝒜 M τ
  W := X
  z f w := C (abelian_heights_le_lem_14 𝒜 M τ f w)
  β f := C (polynomialRingsDef_338 𝒜 ^ polynomialRingsDef_1234 𝒜 M * mvpolyPolyProdDef_38 𝒜 * mvpolyPolyCoeffDef_24 𝒜 τ * mvpolyPolyMvpolyDef_134 (𝒜.β f))
  monic := monic_X

theorem polynomial_rings_prop_lem_340 : CoreArithmeticValuesNs 𝒜 M τ (ArtinGaloisStruct12 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝒜 M τ)) := hD
    simp only [mvpolyPolyDerivDef, map_mul, map_pow] at hD'
    have h_eq_hyp_6128 := isUnit_of_mul_isUnit_left hD'
    have h_deg_hyp_22 := isUnit_of_mul_isUnit_left h_eq_hyp_6128
    have hb := isUnit_of_mul_isUnit_right h_eq_hyp_6128
    have hd := isUnit_of_mul_isUnit_left h_deg_hyp_22
    have hw := (isUnit_pow_iff (by unfold polynomialRingsDef_1234; omega : polynomialRingsDef_1234 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right h_deg_hyp_22)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a, (a.map (abelianHeightsDef_36 c (x ∘ Sum.map id some))).eval (x (.inr none)) = abelianHeightsDef_36 c x (mvpolyPolyMvpolyDef_134 a) :=
      fun a => (polynomial_rings_eq_of_mvpoly_poly_lem_848 c x a).symm
    have hχ : ∀ q, abelianHeightsDef_36 c (x ∘ Sum.map id some) q = abelianHeightsDef_36 c x (IsTensorLiouvilleEqPred10 γ σ ν q) :=
      fun q => (RingHom.congr_fun (polynomial_rings_eq_lem_4474 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (abelianHeightsDef_36 c x (mvpolyPolyMvpolyDef_134 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => mvpolyPolyMvpolyDef_134 (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hbf, fun β hβ => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩
    · have h : abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝒜 M τ) * β =
          mvpolyPolyDef_1352 c x 0 (C (polynomialRingsDef_338 𝒜 ^ polynomialRingsDef_1234 𝒜 M * mvpolyPolyProdDef_38 𝒜 * mvpolyPolyCoeffDef_24 𝒜 τ * mvpolyPolyMvpolyDef_134 (𝒜.β f))) := hβ
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_576] at h
      simp only [mvpolyPolyDerivDef, map_mul, map_pow] at h
      rw [hχ, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact polynomial_rings_eq_lem_2288 hD' h
    have h : ∀ w, abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝒜 M τ) * Z w = abelianHeightsDef_36 c x (abelian_heights_le_lem_14 𝒜 M τ f w) := fun w => by
      have h' : abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝒜 M τ) * Z w = mvpolyPolyDef_1352 c x 0 (C (abelian_heights_le_lem_14 𝒜 M τ f w)) := IsConvexMeasureExistsPred82 w
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_576] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = abelianHeightsDef_36 c x (mvpolyPolyNatDegDef_2 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [abelian_heights_le_lem_14, mvpolyPolyDerivDef, map_mul, map_pow] at hj
      exact polynomial_rings_eq_lem_5076 (by unfold polynomialRingsDef_1234; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have h_le_hyp_8252 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12, mvpolyPolyNatDegDef_2, map_mul, map_pow, map_neg, map_one]
      exact polynomial_rings_eq_lem_4972 (by omega)
    · have h_step_hyp_31540 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [abelian_heights_le_lem_14, mvpolyPolyDerivDef, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact polynomial_rings_eq_lem_4982 (by unfold polynomialRingsDef_1234; omega) hD' hu hj
    · have h_step_hyp_31540 := j.isLt
      have hsplit : abelianHeightsDef_36 c x (mvpolyPolyProdDef_38 𝒜) =
          abelianHeightsDef_36 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvpolyPolyMvpolyDef_134 (𝒜.β g)) *
            abelianHeightsDef_36 c x (mvpolyPolyMvpolyDef_134 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [mvpolyPolyProdDef_38, ← Finset.prod_erase_mul Finset.univ (fun g => mvpolyPolyMvpolyDef_134 (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [abelian_heights_le_lem_14, mvpolyPolyDerivDef, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have val_fld_5152 := hD'
      rw [hsplit] at val_fld_5152
      simp only [hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact polynomial_rings_eq_lem_6566 (by unfold polynomialRingsDef_1234; omega) val_fld_5152 hu hj
    · have hj := h (.inr (.inr ()))
      simp only [abelian_heights_le_lem_14, mvpolyPolyDerivDef, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          abelianHeightsDef_36 c x (mvpolyPolyCoeffDef_24 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_1080 𝒜 τ).natDegree := by
        rw [mvpoly_poly_nat_deg_eq_lem_10 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have h_le_hyp_8252 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact polynomial_rings_eq_lem_3812 hu (by omega)
      rw [hτ]
      exact polynomial_rings_eq_lem_3666 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show abelianHeightsDef_36 c x (mvpolyPolyDerivDef 𝒜 M τ) ≠ 0
    have hw : abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜) ≠ 0 := by
      rw [polynomialRingsDef_338, polynomial_rings_eq_of_mvpoly_poly_lem_848, ← derivative_map]
      exact hW'
    have h_step_hyp_8462 : abelianHeightsDef_36 c x (mvpolyPolyMvpolyDef_134 𝒜.W) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_848]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have core_arithmetic_eq_lem_3242 : mvpolyPolyMvpolyDef_134 (derivative 𝒜.W) = polynomialRingsDef_338 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, abelianHeightsDef_36 c x (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have h_le_hyp_8252 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [mvpolyPolyNatDegDef_2, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, core_arithmetic_eq_lem_3242, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜) * abelianHeightsDef_36 c x (polynomialRingsDef_338 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvpolyPolyNatDegDef_2, map_mul, map_pow, h_step_hyp_8462, zero_pow h1, mul_zero, zero_mul]
    have ht : abelianHeightsDef_36 c x (mvpolyPolyCoeffDef_24 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := mvpoly_poly_nat_deg_eq_lem_10 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => abelianHeightsDef_36 c x (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : abelianHeightsDef_36 c x (mvpolyPolyProdDef_38 𝒜) ≠ 0 := by
      rw [mvpolyPolyProdDef_38, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_848]; exact hβ f
    have hd : abelianHeightsDef_36 c x (IsTensorLiouvilleEqPred10 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, polynomial_rings_eq_lem_4474]
      exact hD0
    simp only [mvpolyPolyDerivDef, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end PolynomialRingsAlgebraNs

theorem polynomial_rings_eq_lem_3438 : WittSubspaceNs28 := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨PolynomialRingsAlgebraNs.ArtinGaloisStruct12 𝒜 M τ, PolynomialRingsAlgebraNs.polynomial_rings_prop_lem_340 𝒜 M τ⟩

end Arithmetic2.V.CombinatoricsGraphNs30
