module
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe8

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {σ : AuxNs38} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.aux_sym_4509 → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace AuxNs38

private theorem eq_zero_of_poly_lem_34 {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem eq_of_poly_lem_134 {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact eq_zero_of_poly_lem_34 h0 h)

theorem eq_of_poly_lem_171 (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (aux_sym_6589 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : AuxNs5989 d q) :
    aevalAeval X₀ Y₀ (σ.auxDef_9070 N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [auxDef_9070, eq_of_alg_hom_lem_80, ← hu, ← aux_sym_6589, hq.aux_eq_lem_2266]

theorem poly_eq_lem_161 (h0 : aevalAeval X₀ Y₀ (G σ.aux_decl_918) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (aux_sym_6589 : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.polyDef_147 G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.auxDef_1669 + 2) *
          aevalAeval X₀ Y₀ (σ.polyDef_147 G N c) ^ σ.auxDef_1669) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.auxDef_1669 ^ 2 * (aevalAeval X₀ Y₀ (σ.polyDef_168 G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.aux_decl_918)) ^ (σ.auxDef_1669 - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), AuxNs5989 (k * σ.auxDef_1669 ^ 2) q' → σ.AuxNs260 G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.auxDef_1669 + 2) *
      aevalAeval X₀ Y₀ (σ.polyDef_147 G N c) ^ σ.auxDef_1669) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.auxDef_1669 ^ 2 * (aevalAeval X₀ Y₀ (σ.polyDef_168 G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.aux_decl_918)) ^ (σ.auxDef_1669 - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.auxDef_1669 + 2) * aevalAeval X₀ Y₀ (σ.polyDef_147 G N c) ^ σ.auxDef_1669),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := eq_of_poly_lem_134 h0 hT
  simp only [map_mul, map_pow] at h
  rw [eq_of_poly_lem_171 hu aux_sym_6589 hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.aux_eq_zero_lem_1144 {x : σ.AuxInd2 → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (polyDef_45 x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (polyDef_198 x (σ.s c 0)) = aevalAeval X₀ Y₀ (polyDef_198 x (σ.s c 1)))
    (aux_sym_6589 : v * aevalAeval X₀ Y₀ (polyDef_198 x (σ.s c 0)) = aevalAeval X₀ Y₀ (polyDef_198 x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (polyDef_198 x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) c))) :
    aevalAeval u v (aux_sym_4716 x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (aux_sym_4716 x c))) ∧
      aevalAeval u v (aux_sym_1845 x c (σ.s c 0)) * aevalAeval u v (polyDef_17 x c) =
        aevalAeval u v (derivative (aux_sym_4716 x c)) ^ (4 * σ.auxDef_1669 + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (polyDef_198 x s) = aevalAeval u v (aux_sym_1845 x c s) * κ ^ σ.wt s := by
  have hq := (aux_lem_20963 x c).aux_lem_224
  have heq : aevalAeval u v (aux_sym_4716 x c) = 0 := by
    have h1 := eq_zero_of_poly_lem_34 h0 (h.eqn c)
    rw [eq_of_poly_lem_171 hu aux_sym_6589 (aux_lem_20963 x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [polyDef_147, eq_of_poly_lem_171 hu aux_sym_6589 hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := eq_of_poly_lem_134 (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := poly_eq_lem_161 (G := aux_sym_4716 x) (N := polyDef_198 x) h0 hu aux_sym_6589 hd hp
    have ht := fun s => hκ (σ.wt s) (polyDef_198 x s) (aux_sym_1845 x c s) (aux_lem_11053 x c s) (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.aux_sym_8720 c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end AuxNs38

end aux_sym_5167.aux_sym_3096
