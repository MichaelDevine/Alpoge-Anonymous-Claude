import Proofs.WittSubspace.WittSubspaceNs626WittSubmoduleWitt

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem polynomial_rings_eq_lem_2704 {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem polynomial_rings_eq_lem_578 {d w b t u Z c P : S} {K j : ℕ} (h_step_hyp_45132 : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_hyp_45132
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem polynomial_rings_eq_lem_6496 {d w b' b t u Z c P : S} {K j : ℕ} (h_step_hyp_45132 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_hyp_45132
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem polynomial_rings_eq_lem_2700 {d w b t u Z g : S} {K e : ℕ} (h_le_hyp_2834 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_le_hyp_2834
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem polynomial_rings_eq_lem_7310 {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem polynomial_rings_eq_lem_412 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem polynomial_rings_eq_lem_1198 {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem sum_mem_lem_1622 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def mvpolyPolyDef_1144 (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def mvpolyPolyMvpolyDef_38 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvpolyPolyDef_1144 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem polynomial_rings_eq_lem_5238 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (mvpolyPolyDef_56 c x).comp (mvpolyPolyDef_1144 γ σ ν) = mvpolyPolyDef_56 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_56, mvpolyPolyDef_1144])
    (fun i => by rcases i with g | l <;> simp [mvpolyPolyDef_56, mvpolyPolyDef_1144])

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1344 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_38 a) =
      (a.map (mvpolyPolyDef_56 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvpolyPolyMvpolyDef_38, hom_eval₂, polynomial_rings_eq_lem_5238, eval_map]
  simp [mvpolyPolyDef_56]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1076 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    mvpolyPolyDef_56 c x (mvpolyPolyDef_1144 γ σ ν q) = mvpolyPolyDef_56 c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (polynomial_rings_eq_lem_5238 c x) q

variable {ζ φ : Type} (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def mvpolyPolyDerivDef_48 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvpolyPolyMvpolyDef_38 (derivative 𝒜.W)

def mvpolyPolyNatDegDef_8 : ℕ := 𝒜.W.natDegree + M + 1

def mvpolyPolyNatDegDef_4 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvpolyPolyMvpolyDef_38 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvpolyPolyMvpolyDef_38 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def mvpolyPolyDef_74 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvpolyPolyNatDegDef_4 𝒜 j * mvpolyPolyDerivDef_48 𝒜 ^ (j : ℕ)) * X) τ

def mvpolyPolyCoeffDef_12 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvpolyPolyDef_74 𝒜 τ).natDegree + 1),
    (mvpolyPolyDef_74 𝒜 τ).coeff k *
      (mvpolyPolyDerivDef_48 𝒜 ^ 𝒜.W.natDegree) ^ ((mvpolyPolyDef_74 𝒜 τ).natDegree - k)

private theorem mvpoly_poly_nat_deg_eq_lem_36 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48 𝒜) = 1) :
    mvpolyPolyDef_56 c x (mvpolyPolyCoeffDef_12 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_74 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => mvpolyPolyDef_56 c x (mvpolyPolyNatDegDef_4 𝒜 j * mvpolyPolyDerivDef_48 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [mvpolyPolyCoeffDef_12, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, sum_mem_lem_1622 _ _ _ _ hs, ← eval₂_eq_sum_range,
    mvpolyPolyDef_74, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def mvpolyPolyProdDef_30 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvpolyPolyMvpolyDef_38 (𝒜.β f)

def witt_subspace_eq_lem_226 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvpolyPolyDef_1144 γ σ ν 𝒜.D * mvpolyPolyDerivDef_48 𝒜 ^ mvpolyPolyNatDegDef_8 𝒜 M * mvpolyPolyProdDef_30 𝒜 * mvpolyPolyCoeffDef_12 𝒜 τ

def mvpolyPolyNatDegDef (f : φ) :
    matrixDef_596 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvpolyPolyDef_1144 γ σ ν 𝒜.D * mvpolyPolyDerivDef_48 𝒜 ^ (mvpolyPolyNatDegDef_8 𝒜 M - (𝒜.W.natDegree - j)) *
      mvpolyPolyProdDef_30 𝒜 * mvpolyPolyCoeffDef_12 𝒜 τ * mvpolyPolyNatDegDef_4 𝒜 j
  | .inr (.inl (some i, j)) => mvpolyPolyDerivDef_48 𝒜 ^ (mvpolyPolyNatDegDef_8 𝒜 M - j) * mvpolyPolyProdDef_30 𝒜 *
      mvpolyPolyCoeffDef_12 𝒜 τ * mvpolyPolyMvpolyDef_38 (hasseDeriv j (𝒜.z f i)) * (-mvpolyPolyMvpolyDef_38 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvpolyPolyDef_1144 γ σ ν 𝒜.D * mvpolyPolyDerivDef_48 𝒜 ^ (mvpolyPolyNatDegDef_8 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, mvpolyPolyMvpolyDef_38 (𝒜.β g)) * mvpolyPolyCoeffDef_12 𝒜 τ *
      mvpolyPolyMvpolyDef_38 (hasseDeriv j (𝒜.β f)) * (-mvpolyPolyMvpolyDef_38 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvpolyPolyDef_1144 γ σ ν 𝒜.D * mvpolyPolyDerivDef_48 𝒜 ^ mvpolyPolyNatDegDef_8 𝒜 M *
      mvpolyPolyProdDef_30 𝒜 * (mvpolyPolyDerivDef_48 𝒜 ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_74 𝒜 τ).natDegree

def natDegDef_8 : WittSubspaceNs526 γ (σ ⊕ Option ν) (matrixDef_596 𝒜.W.natDegree M ζ) φ where
  D := witt_subspace_eq_lem_226 𝒜 M τ
  W := X
  z f w := C (mvpolyPolyNatDegDef 𝒜 M τ f w)
  β f := C (mvpolyPolyDerivDef_48 𝒜 ^ mvpolyPolyNatDegDef_8 𝒜 M * mvpolyPolyProdDef_30 𝒜 * mvpolyPolyCoeffDef_12 𝒜 τ *
    mvpolyPolyMvpolyDef_38 (𝒜.β f))
  monic := monic_X

theorem polynomial_rings_prop_lem_104 : MvpolyPolyStruct248 𝒜 M τ (natDegDef_8 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (mvpolyPolyDef_56 c x (witt_subspace_eq_lem_226 𝒜 M τ)) := hD
    simp only [witt_subspace_eq_lem_226, map_mul, map_pow] at hD'
    have h_eq_hyp_6128 := isUnit_of_mul_isUnit_left hD'
    have h_deg_hyp_22 := isUnit_of_mul_isUnit_left h_eq_hyp_6128
    have hb := isUnit_of_mul_isUnit_right h_eq_hyp_6128
    have hw := (isUnit_pow_iff (by unfold mvpolyPolyNatDegDef_8; omega : mvpolyPolyNatDegDef_8 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right h_deg_hyp_22)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have matrix_linear_eq_of_mvpoly_poly_lem_12 (a) : (a.map (mvpolyPolyDef_56 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_38 a) := (polynomial_rings_eq_of_mvpoly_poly_lem_1344 c x a).symm
    have hχ (q) :
        mvpolyPolyDef_56 c (x ∘ Sum.map id some) q = mvpolyPolyDef_56 c x (mvpolyPolyDef_1144 γ σ ν q) :=
      (polynomial_rings_eq_of_mvpoly_poly_lem_1076 c x q).symm
    refine ⟨u, by rw [derivative_map, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left h_deg_hyp_22, fun f => ?_⟩
    have hsplit : mvpolyPolyDef_56 c x (mvpolyPolyProdDef_30 𝒜) =
        mvpolyPolyDef_56 c x (∏ g ∈ Finset.univ.erase f, mvpolyPolyMvpolyDef_38 (𝒜.β g)) *
          mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_38 (𝒜.β f)) := by
      rw [mvpolyPolyProdDef_30, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_38 (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hbf, fun β hβ => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩
    · have h : mvpolyPolyDef_56 c x (witt_subspace_eq_lem_226 𝒜 M τ) * β = mvpolyPolyDef_56 c x
          (mvpolyPolyDerivDef_48 𝒜 ^ mvpolyPolyNatDegDef_8 𝒜 M * mvpolyPolyProdDef_30 𝒜 * mvpolyPolyCoeffDef_12 𝒜 τ *
            mvpolyPolyMvpolyDef_38 (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [witt_subspace_eq_lem_226, map_mul, map_pow] at h
      rw [hχ, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact polynomial_rings_eq_lem_2704 hD' h
    have h (w) : mvpolyPolyDef_56 c x (witt_subspace_eq_lem_226 𝒜 M τ) * Z w =
        mvpolyPolyDef_56 c x (mvpolyPolyNatDegDef 𝒜 M τ f w) := (IsConvexMeasureExistsPred82 w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = mvpolyPolyDef_56 c x (mvpolyPolyNatDegDef_4 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [mvpolyPolyNatDegDef, witt_subspace_eq_lem_226, map_mul, map_pow] at hj
      exact polynomial_rings_eq_lem_2700 (by unfold mvpolyPolyNatDegDef_8; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12, mvpolyPolyNatDegDef_4, map_mul, map_pow, map_neg, map_one]
      exact polynomial_rings_eq_lem_412 (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [mvpolyPolyNatDegDef, witt_subspace_eq_lem_226, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact polynomial_rings_eq_lem_578 (by unfold mvpolyPolyNatDegDef_8; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [mvpolyPolyNatDegDef, witt_subspace_eq_lem_226, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, matrix_linear_eq_of_mvpoly_poly_lem_12]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact polynomial_rings_eq_lem_6496 (by unfold mvpolyPolyNatDegDef_8; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [mvpolyPolyNatDegDef, witt_subspace_eq_lem_226, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          mvpolyPolyDef_56 c x (mvpolyPolyCoeffDef_12 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_74 𝒜 τ).natDegree := by
        rw [mvpoly_poly_nat_deg_eq_lem_36 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact polynomial_rings_eq_lem_1198 hu (by omega)
      rw [hτ]
      exact polynomial_rings_eq_lem_7310 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change mvpolyPolyDef_56 c x (witt_subspace_eq_lem_226 𝒜 M τ) ≠ 0
    have hw : mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48 𝒜) ≠ 0 := by
      rwa [mvpolyPolyDerivDef_48, polynomial_rings_eq_of_mvpoly_poly_lem_1344, ← derivative_map]
    have h_step_hyp_8462 : mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_38 𝒜.W) = 0 := by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1344]
    set u := (mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48 𝒜))⁻¹
    have hu : u * mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        mvpolyPolyDef_56 c x (mvpolyPolyNatDegDef_4 𝒜 j * mvpolyPolyDerivDef_48 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have h_le_hyp_8252 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : mvpolyPolyMvpolyDef_38 (derivative 𝒜.W) = mvpolyPolyDerivDef_48 𝒜 := rfl
        simp only [mvpolyPolyNatDegDef_4, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(mvpolyPolyDef_56 c x (mvpolyPolyDerivDef_48 𝒜) * mvpolyPolyDef_56       c x (mvpolyPolyDerivDef_48 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvpolyPolyNatDegDef_4, map_mul, map_pow, h_step_hyp_8462,   zero_pow h1, mul_zero, zero_mul]
    have ht : mvpolyPolyDef_56 c x (mvpolyPolyCoeffDef_12 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := mvpoly_poly_nat_deg_eq_lem_36 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : mvpolyPolyDef_56 c x (mvpolyPolyProdDef_30 𝒜) ≠ 0 := by
      rw [mvpolyPolyProdDef_30, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1344]; exact hβ f
    have hd : mvpolyPolyDef_56 c x (mvpolyPolyDef_1144 γ σ ν 𝒜.D) ≠ 0 := by
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1076]
    simp only [witt_subspace_eq_lem_226, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem polynomial_rings_exists_of_mvpoly_poly_lem_110 {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, MvpolyPolyStruct248 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨natDegDef_8 𝒜 M τ, polynomial_rings_prop_lem_104 𝒜 M τ⟩

end ExplicitBounds.WittSubspaceNs626
