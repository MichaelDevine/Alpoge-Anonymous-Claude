module
public import Proofs.WittVector.WittMvpolyPoly18

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_280
open aux_sym_4249 aux_sym_5167.V Polynomial

namespace AuxNs4006

section Algebra
variable {S : Type} [CommRing S]

theorem aux_eq_lem_5226 {d w b t β aux_sym_3597 : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * aux_sym_3597) : d * β = aux_sym_3597 :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem aux_lem_22362 {d w b t u Z c P : S} {K j : ℕ} (h_step_39851 : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_39851
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem aux_lem_29376 {d w b' aux_sym_3597 t u Z c P : S} {K j : ℕ} (h_step_39851 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * aux_sym_3597) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * aux_sym_3597) * t * Z = d * w ^ (K - j) * b' * t * c * P) : aux_sym_3597 * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w h_step_39851
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination aux_sym_3597 * h - (d * b' * aux_sym_3597 * t * c * P * w ^ (K - j)) * hq + (d * b' * aux_sym_3597 * t * c * P * u ^ j) * hK)

theorem aux_eq_lem_11335 {d w b t u Z g : S} {K e : ℕ} (h_step_10424 : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_step_10424
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem aux_eq_lem_8173 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem aux_eq_lem_11133 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem aux_eq_lem_8548 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem sum_lem_230 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem aeval_of_mvpoly_lem_11 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def aux_sym_362 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def mvpolyOptionEvalDef_2 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (aux_sym_362 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem eq_of_option_lem_56 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (aux_sym_636 c x).comp (aux_sym_362 γ σ ν) = aux_sym_636 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [aux_sym_636, aux_sym_362])
    (fun i => by rcases i with g | l <;> simp [aux_sym_636, aux_sym_362])

theorem eval_eq_of_mvpoly_option_lem {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    aux_sym_636 c x (mvpolyOptionEvalDef_2 a) = (a.map (aux_sym_636 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvpolyOptionEvalDef_2, hom_eval₂, eq_of_option_lem_56, eval_map]
  congr 1
  simp [aux_sym_636]

theorem eq_of_mvpoly_lem_127 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyEvalDef_14 c x 0 (C a) = aux_sym_636 c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def auxDef_3598 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvpolyOptionEvalDef_2 (derivative 𝒜.W)

def aux_sym_10904 : ℕ := 𝒜.W.natDegree + M + 1

def mvpolyPolyOptionDef_2 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvpolyOptionEvalDef_2 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvpolyOptionEvalDef_2 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def mvpolyOptionAevalDef_13 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)) * X) τ

def mvpolyPolyFinsetDef_14 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvpolyOptionAevalDef_13 𝒜 τ).natDegree + 1),
    (mvpolyOptionAevalDef_13 𝒜 τ).coeff k * (auxDef_3598 𝒜 ^ 𝒜.W.natDegree) ^ ((mvpolyOptionAevalDef_13 𝒜 τ).natDegree - k)

theorem mvpoly_poly_of_option_lem_2 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * aux_sym_636 c x (auxDef_3598 𝒜) = 1) :
    aux_sym_636 c x (mvpolyPolyFinsetDef_14 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef_13 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => aux_sym_636 c x (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * aux_sym_636 c x (auxDef_3598 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := aeval_of_mvpoly_lem_11 (eval₂RingHom (aux_sym_636 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc aux_sym_636 c x (mvpolyPolyFinsetDef_14 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef_13 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((mvpolyOptionAevalDef_13 𝒜 τ).natDegree + 1),
          aux_sym_636 c x ((mvpolyOptionAevalDef_13 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [mvpolyPolyFinsetDef_14, map_sum]
        simp only [map_mul, map_pow]
        exact sum_lem_230 _ _ _ _ hs
    _ = (mvpolyOptionAevalDef_13 𝒜 τ).eval₂ (aux_sym_636 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [mvpolyOptionAevalDef_13, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def mvpolyOptionProdDef_4 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvpolyOptionEvalDef_2 (𝒜.β f)

def aux_decl_84 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  aux_sym_362 γ σ ν 𝒜.D * auxDef_3598 𝒜 ^ aux_sym_10904 𝒜 M * mvpolyOptionProdDef_4 𝒜 * mvpolyPolyFinsetDef_14 𝒜 τ

def aux_sym_373 (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => aux_sym_362 γ σ ν 𝒜.D * auxDef_3598 𝒜 ^ (aux_sym_10904 𝒜 M - (𝒜.W.natDegree - j)) * mvpolyOptionProdDef_4 𝒜 * mvpolyPolyFinsetDef_14 𝒜 τ *
      mvpolyPolyOptionDef_2 𝒜 j
  | .inr (.inl (some i, j)) => auxDef_3598 𝒜 ^ (aux_sym_10904 𝒜 M - j) * mvpolyOptionProdDef_4 𝒜 * mvpolyPolyFinsetDef_14 𝒜 τ *
      mvpolyOptionEvalDef_2 (hasseDeriv j (𝒜.z f i)) * (-mvpolyOptionEvalDef_2 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => aux_sym_362 γ σ ν 𝒜.D * auxDef_3598 𝒜 ^ (aux_sym_10904 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvpolyOptionEvalDef_2 (𝒜.β g)) * mvpolyPolyFinsetDef_14 𝒜 τ *
      mvpolyOptionEvalDef_2 (hasseDeriv j (𝒜.β f)) * (-mvpolyOptionEvalDef_2 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => aux_sym_362 γ σ ν 𝒜.D * auxDef_3598 𝒜 ^ aux_sym_10904 𝒜 M * mvpolyOptionProdDef_4 𝒜 *
      (auxDef_3598 𝒜 ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef_13 𝒜 τ).natDegree

def aux_sym_363 : aux_sym_280 γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := aux_decl_84 𝒜 M τ
  W := X
  z f w := C (aux_sym_373 𝒜 M τ f w)
  β f := C (auxDef_3598 𝒜 ^ aux_sym_10904 𝒜 M * mvpolyOptionProdDef_4 𝒜 * mvpolyPolyFinsetDef_14 𝒜 τ * mvpolyOptionEvalDef_2 (𝒜.β f))
  monic := monic_X

theorem aux_lem_5792 : AuxNs311 𝒜 M τ (aux_sym_363 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (aux_sym_636 c x (aux_decl_84 𝒜 M τ)) := hD
    simp only [aux_decl_84, map_mul, map_pow] at hD'
    have h_step_35321 := isUnit_of_mul_isUnit_left hD'
    have h_step_54001 := isUnit_of_mul_isUnit_left h_step_35321
    have hb := isUnit_of_mul_isUnit_right h_step_35321
    have hd := isUnit_of_mul_isUnit_left h_step_54001
    have hw := (isUnit_pow_iff (by unfold aux_sym_10904; omega : aux_sym_10904 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right h_step_54001)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have aux_sym_398 : ∀ a, (a.map (aux_sym_636 c (x ∘ Sum.map id some))).eval (x (.inr none)) = aux_sym_636 c x (mvpolyOptionEvalDef_2 a) :=
      fun a => (eval_eq_of_mvpoly_option_lem c x a).symm
    have hχ : ∀ q, aux_sym_636 c (x ∘ Sum.map id some) q = aux_sym_636 c x (aux_sym_362 γ σ ν q) :=
      fun q => (RingHom.congr_fun (eq_of_option_lem_56 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, aux_sym_398]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (aux_sym_636 c x (mvpolyOptionEvalDef_2 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => mvpolyOptionEvalDef_2 (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [aux_sym_398]; exact hbf, fun β hβ => ?_, fun Z aux_sym_5944 => ?_⟩
    · have h : aux_sym_636 c x (aux_decl_84 𝒜 M τ) * β =
          mvpolyPolyEvalDef_14 c x 0 (C (auxDef_3598 𝒜 ^ aux_sym_10904 𝒜 M * mvpolyOptionProdDef_4 𝒜 * mvpolyPolyFinsetDef_14 𝒜 τ * mvpolyOptionEvalDef_2 (𝒜.β f))) := hβ
      rw [eq_of_mvpoly_lem_127] at h
      simp only [aux_decl_84, map_mul, map_pow] at h
      rw [hχ, aux_sym_398]
      exact aux_eq_lem_5226 hD' h
    have h : ∀ w, aux_sym_636 c x (aux_decl_84 𝒜 M τ) * Z w = aux_sym_636 c x (aux_sym_373 𝒜 M τ f w) := fun w => by
      have h' : aux_sym_636 c x (aux_decl_84 𝒜 M τ) * Z w = mvpolyPolyEvalDef_14 c x 0 (C (aux_sym_373 𝒜 M τ f w)) := aux_sym_5944 w
      rwa [eq_of_mvpoly_lem_127] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = aux_sym_636 c x (mvpolyPolyOptionDef_2 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [aux_sym_373, aux_decl_84, map_mul, map_pow] at hj
      exact aux_eq_lem_11335 (by unfold aux_sym_10904; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have h_step_29609 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, aux_sym_398, mvpolyPolyOptionDef_2, map_mul, map_pow, map_neg, map_one]
      exact aux_eq_lem_11133 (by omega)
    · have h_step_27819 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [aux_sym_373, aux_decl_84, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, aux_sym_398, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact aux_lem_22362 (by unfold aux_sym_10904; omega) hD' hu hj
    · have h_step_27819 := j.isLt
      have hsplit : aux_sym_636 c x (mvpolyOptionProdDef_4 𝒜) =
          aux_sym_636 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvpolyOptionEvalDef_2 (𝒜.β g)) *
            aux_sym_636 c x (mvpolyOptionEvalDef_2 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [mvpolyOptionProdDef_4, ← Finset.prod_erase_mul Finset.univ (fun g => mvpolyOptionEvalDef_2 (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [aux_sym_373, aux_decl_84, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have aux_sym_8433 := hD'
      rw [hsplit] at aux_sym_8433
      simp only [hasseDeriv_map, aux_sym_398]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact aux_lem_29376 (by unfold aux_sym_10904; omega) aux_sym_8433 hu hj
    · have hj := h (.inr (.inr ()))
      simp only [aux_sym_373, aux_decl_84, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          aux_sym_636 c x (mvpolyPolyFinsetDef_14 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef_13 𝒜 τ).natDegree := by
        rw [mvpoly_poly_of_option_lem_2 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have h_step_29609 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact aux_eq_lem_8548 hu (by omega)
      rw [hτ]
      exact aux_eq_lem_8173 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show aux_sym_636 c x (aux_decl_84 𝒜 M τ) ≠ 0
    have hw : aux_sym_636 c x (auxDef_3598 𝒜) ≠ 0 := by
      rw [auxDef_3598, eval_eq_of_mvpoly_option_lem, ← derivative_map]
      exact hW'
    have h_step_7449 : aux_sym_636 c x (mvpolyOptionEvalDef_2 𝒜.W) = 0 := by
      rw [eval_eq_of_mvpoly_option_lem]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * aux_sym_636 c x (auxDef_3598 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have aux_sym_1538 : mvpolyOptionEvalDef_2 (derivative 𝒜.W) = auxDef_3598 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, aux_sym_636 c x (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have h_step_29609 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * aux_sym_636 c x (auxDef_3598 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [mvpolyPolyOptionDef_2, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, aux_sym_1538, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(aux_sym_636 c x (auxDef_3598 𝒜) * aux_sym_636 c x (auxDef_3598 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvpolyPolyOptionDef_2, map_mul, map_pow, h_step_7449, zero_pow h1, mul_zero, zero_mul]
    have ht : aux_sym_636 c x (mvpolyPolyFinsetDef_14 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := mvpoly_poly_of_option_lem_2 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => aux_sym_636 c x (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : aux_sym_636 c x (mvpolyOptionProdDef_4 𝒜) ≠ 0 := by
      rw [mvpolyOptionProdDef_4, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_eq_of_mvpoly_option_lem]; exact hβ f
    have hd : aux_sym_636 c x (aux_sym_362 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, eq_of_option_lem_56]
      exact hD0
    simp only [aux_decl_84, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end AuxNs4006

theorem aux_sym_5319 : AuxNs122 := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨AuxNs4006.aux_sym_363 𝒜 M τ, AuxNs4006.aux_lem_5792 𝒜 M τ⟩

end aux_sym_5167.V.aux_sym_280
