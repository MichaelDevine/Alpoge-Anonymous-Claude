import Proofs.WittVector.WittMvpolyPoly64

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem aux_eq_lem_6076 {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem aux_eq_lem_1459 {d w b t u Z c P : S} {K j : ℕ} (h_step_39851 : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_39851
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem aux_eq_lem_14489 {d w b' b t u Z c P : S} {K j : ℕ} (h_step_39851 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_39851
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem aux_eq_lem_6059 {d w b t u Z g : S} {K e : ℕ} (h_step_10424 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_step_10424
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem aux_eq_lem_16339 {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem aux_eq_lem_1021 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem aux_eq_lem_2984 {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem finset_sum_mem_lem_68 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def aux_sym_8714 (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def mvpolyOptionEvalDef (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (aux_sym_8714 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem eq_of_option_lem_67 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (aux_sym_416 c x).comp (aux_sym_8714 γ σ ν) = aux_sym_416 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [aux_sym_416, aux_sym_8714])
    (fun i => by rcases i with g | l <;> simp [aux_sym_416, aux_sym_8714])

private theorem eval_of_mvpoly_option_lem {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    aux_sym_416 c x (mvpolyOptionEvalDef a) =
      (a.map (aux_sym_416 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvpolyOptionEvalDef, hom_eval₂, eq_of_option_lem_67, eval_map]
  simp [aux_sym_416]

private theorem eq_of_mvpoly_option_lem_17 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    aux_sym_416 c x (aux_sym_8714 γ σ ν q) = aux_sym_416 c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (eq_of_option_lem_67 c x) q

variable {ζ φ : Type} (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def mvpolyOptionDef_16 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvpolyOptionEvalDef (derivative 𝒜.W)

def polyDef_193 : ℕ := 𝒜.W.natDegree + M + 1

def mvpolyPolyOptionDef_3 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvpolyOptionEvalDef (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvpolyOptionEvalDef 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def mvpolyOptionAevalDef : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvpolyPolyOptionDef_3 𝒜 j * mvpolyOptionDef_16 𝒜 ^ (j : ℕ)) * X) τ

def mvpolyPolyFinsetDef_11 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvpolyOptionAevalDef 𝒜 τ).natDegree + 1),
    (mvpolyOptionAevalDef 𝒜 τ).coeff k *
      (mvpolyOptionDef_16 𝒜 ^ 𝒜.W.natDegree) ^ ((mvpolyOptionAevalDef 𝒜 τ).natDegree - k)

private theorem mvpoly_poly_of_option_lem_4 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * aux_sym_416 c x (mvpolyOptionDef_16 𝒜) = 1) :
    aux_sym_416 c x (mvpolyPolyFinsetDef_11 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => aux_sym_416 c x (mvpolyPolyOptionDef_3 𝒜 j * mvpolyOptionDef_16 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * aux_sym_416 c x (mvpolyOptionDef_16 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [mvpolyPolyFinsetDef_11, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, finset_sum_mem_lem_68 _ _ _ _ hs, ← eval₂_eq_sum_range,
    mvpolyOptionAevalDef, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def mvpolyOptionProdDef_3 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvpolyOptionEvalDef (𝒜.β f)

def aux_decl_486 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  aux_sym_8714 γ σ ν 𝒜.D * mvpolyOptionDef_16 𝒜 ^ polyDef_193 𝒜 M * mvpolyOptionProdDef_3 𝒜 * mvpolyPolyFinsetDef_11 𝒜 τ

def aux_sym_1435 (f : φ) :
    optionDef_95 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => aux_sym_8714 γ σ ν 𝒜.D * mvpolyOptionDef_16 𝒜 ^ (polyDef_193 𝒜 M - (𝒜.W.natDegree - j)) *
      mvpolyOptionProdDef_3 𝒜 * mvpolyPolyFinsetDef_11 𝒜 τ * mvpolyPolyOptionDef_3 𝒜 j
  | .inr (.inl (some i, j)) => mvpolyOptionDef_16 𝒜 ^ (polyDef_193 𝒜 M - j) * mvpolyOptionProdDef_3 𝒜 *
      mvpolyPolyFinsetDef_11 𝒜 τ * mvpolyOptionEvalDef (hasseDeriv j (𝒜.z f i)) * (-mvpolyOptionEvalDef 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => aux_sym_8714 γ σ ν 𝒜.D * mvpolyOptionDef_16 𝒜 ^ (polyDef_193 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, mvpolyOptionEvalDef (𝒜.β g)) * mvpolyPolyFinsetDef_11 𝒜 τ *
      mvpolyOptionEvalDef (hasseDeriv j (𝒜.β f)) * (-mvpolyOptionEvalDef 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => aux_sym_8714 γ σ ν 𝒜.D * mvpolyOptionDef_16 𝒜 ^ polyDef_193 𝒜 M *
      mvpolyOptionProdDef_3 𝒜 * (mvpolyOptionDef_16 𝒜 ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef 𝒜 τ).natDegree

def polyOptionDef : AuxNs3197 γ (σ ⊕ Option ν) (optionDef_95 𝒜.W.natDegree M ζ) φ where
  D := aux_decl_486 𝒜 M τ
  W := X
  z f w := C (aux_sym_1435 𝒜 M τ f w)
  β f := C (mvpolyOptionDef_16 𝒜 ^ polyDef_193 𝒜 M * mvpolyOptionProdDef_3 𝒜 * mvpolyPolyFinsetDef_11 𝒜 τ *
    mvpolyOptionEvalDef (𝒜.β f))
  monic := monic_X

theorem aux_lem_1682 : MvpolyPolyOptionStruct 𝒜 M τ (polyOptionDef 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (aux_sym_416 c x (aux_decl_486 𝒜 M τ)) := hD
    simp only [aux_decl_486, map_mul, map_pow] at hD'
    have h_step_35321 := isUnit_of_mul_isUnit_left hD'
    have h_step_54001 := isUnit_of_mul_isUnit_left h_step_35321
    have hb := isUnit_of_mul_isUnit_right h_step_35321
    have hw := (isUnit_pow_iff (by unfold polyDef_193; omega : polyDef_193 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right h_step_54001)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have aux_sym_398 (a) : (a.map (aux_sym_416 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        aux_sym_416 c x (mvpolyOptionEvalDef a) := (eval_of_mvpoly_option_lem c x a).symm
    have hχ (q) :
        aux_sym_416 c (x ∘ Sum.map id some) q = aux_sym_416 c x (aux_sym_8714 γ σ ν q) :=
      (eq_of_mvpoly_option_lem_17 c x q).symm
    refine ⟨u, by rw [derivative_map, aux_sym_398]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left h_step_54001, fun f => ?_⟩
    have hsplit : aux_sym_416 c x (mvpolyOptionProdDef_3 𝒜) =
        aux_sym_416 c x (∏ g ∈ Finset.univ.erase f, mvpolyOptionEvalDef (𝒜.β g)) *
          aux_sym_416 c x (mvpolyOptionEvalDef (𝒜.β f)) := by
      rw [mvpolyOptionProdDef_3, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (aux_sym_416 c x (mvpolyOptionEvalDef (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [aux_sym_398]; exact hbf, fun β hβ => ?_, fun Z aux_sym_5944 => ?_⟩
    · have h : aux_sym_416 c x (aux_decl_486 𝒜 M τ) * β = aux_sym_416 c x
          (mvpolyOptionDef_16 𝒜 ^ polyDef_193 𝒜 M * mvpolyOptionProdDef_3 𝒜 * mvpolyPolyFinsetDef_11 𝒜 τ *
            mvpolyOptionEvalDef (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [aux_decl_486, map_mul, map_pow] at h
      rw [hχ, aux_sym_398]
      exact aux_eq_lem_6076 hD' h
    have h (w) : aux_sym_416 c x (aux_decl_486 𝒜 M τ) * Z w =
        aux_sym_416 c x (aux_sym_1435 𝒜 M τ f w) := (aux_sym_5944 w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = aux_sym_416 c x (mvpolyPolyOptionDef_3 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [aux_sym_1435, aux_decl_486, map_mul, map_pow] at hj
      exact aux_eq_lem_6059 (by unfold polyDef_193; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, aux_sym_398, mvpolyPolyOptionDef_3, map_mul, map_pow, map_neg, map_one]
      exact aux_eq_lem_1021 (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [aux_sym_1435, aux_decl_486, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, aux_sym_398, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact aux_eq_lem_1459 (by unfold polyDef_193; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [aux_sym_1435, aux_decl_486, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, aux_sym_398]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact aux_eq_lem_14489 (by unfold polyDef_193; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [aux_sym_1435, aux_decl_486, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          aux_sym_416 c x (mvpolyPolyFinsetDef_11 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef 𝒜 τ).natDegree := by
        rw [mvpoly_poly_of_option_lem_4 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact aux_eq_lem_2984 hu (by omega)
      rw [hτ]
      exact aux_eq_lem_16339 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change aux_sym_416 c x (aux_decl_486 𝒜 M τ) ≠ 0
    have hw : aux_sym_416 c x (mvpolyOptionDef_16 𝒜) ≠ 0 := by
      rwa [mvpolyOptionDef_16, eval_of_mvpoly_option_lem, ← derivative_map]
    have h_step_7449 : aux_sym_416 c x (mvpolyOptionEvalDef 𝒜.W) = 0 := by rwa [eval_of_mvpoly_option_lem]
    set u := (aux_sym_416 c x (mvpolyOptionDef_16 𝒜))⁻¹
    have hu : u * aux_sym_416 c x (mvpolyOptionDef_16 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        aux_sym_416 c x (mvpolyPolyOptionDef_3 𝒜 j * mvpolyOptionDef_16 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have h_step_29609 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * aux_sym_416 c x (mvpolyOptionDef_16          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : mvpolyOptionEvalDef (derivative 𝒜.W) = mvpolyOptionDef_16 𝒜 := rfl
        simp only [mvpolyPolyOptionDef_3, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(aux_sym_416 c x (mvpolyOptionDef_16 𝒜) * aux_sym_416       c x (mvpolyOptionDef_16 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvpolyPolyOptionDef_3, map_mul, map_pow, h_step_7449,   zero_pow h1, mul_zero, zero_mul]
    have ht : aux_sym_416 c x (mvpolyPolyFinsetDef_11 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := mvpoly_poly_of_option_lem_4 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : aux_sym_416 c x (mvpolyOptionProdDef_3 𝒜) ≠ 0 := by
      rw [mvpolyOptionProdDef_3, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_of_mvpoly_option_lem]; exact hβ f
    have hd : aux_sym_416 c x (aux_sym_8714 γ σ ν 𝒜.D) ≠ 0 := by
      rwa [eq_of_mvpoly_option_lem_17]
    simp only [aux_decl_486, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem exists_of_mvpoly_poly_lem_3 {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, MvpolyPolyOptionStruct 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨polyOptionDef 𝒜 M τ, aux_lem_1682 𝒜 M τ⟩

end aux_sym_4781.aux_sym_5760
