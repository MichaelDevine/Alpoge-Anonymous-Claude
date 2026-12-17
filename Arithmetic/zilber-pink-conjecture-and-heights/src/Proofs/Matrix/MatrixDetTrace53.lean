import Proofs.MvPolynomial.MvpolyPolyMatrixEq79

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset
variable {n : ℕ} {Z R : Type} [CommRing Z] [Algebra ℚ Z] {ψ a x y : M n ℚ} {X Y : M n Z}
variable (ψ) in
def aux_sym_92 : M n Z →ₗ[Z] M n Z := LinearMap.mulLeftRight Z (up Z ψ⁻¹, up Z ψ) ∘ₗ (transposeLinearEquiv _ _ Z Z).toLinearMap
theorem aux_sym_7060 (X : M n Z) : aux_sym_92 ψ X = up Z ψ⁻¹ * Xᵀ * up Z ψ := rfl
theorem aux_eq_lem_14421 {Z' : Type} [CommRing Z'] [Algebra ℚ Z'] (f : Z →+* Z') (X : M n Z) : f.mapMatrix (aux_sym_92 ψ X) = aux_sym_92 ψ (f.mapMatrix X) := by
  rw [aux_sym_7060, map_mul, map_mul, aux_eq_lem_6579, aux_eq_lem_6579]; rfl
theorem aux_eq_lem_3455 (x : M n ℚ) : aux_sym_92 ψ (up Z x) = up Z (aux_sym_92 ψ x) := (aux_eq_lem_14421 (algebraMap ℚ Z) x).symm
def aux_sym_6650 (ψ : M n ℚ) : Prop := ψᵀ = -ψ ∧ ψ.det ≠ 0
section
variable (h : aux_sym_6650 ψ)
include h
theorem aux_sym_6650.i : up Z ψ * up Z ψ⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ h.2.isUnit, map_one]
theorem aux_sym_6650.i' : up Z ψ⁻¹ * up Z ψ = 1 := mul_eq_one_comm.1 h.i
theorem aux_sym_6650.iff : aux_sym_92 ψ X = Y ↔ Xᵀ * up Z ψ = up Z ψ * Y :=
  ⟨fun e => by rw [← e, aux_sym_7060, ← mul_assoc, ← mul_assoc, h.i, one_mul], fun e => by rw [aux_sym_7060, mul_assoc, e, ← mul_assoc, h.i', one_mul]⟩
theorem aux_sym_6650.aux_sym_62 : aux_sym_92 ψ (1 : M n Z) = 1 := h.iff.2 (by simp)
theorem aux_sym_6650.mul (X Y : M n Z) : aux_sym_92 ψ (X * Y) = aux_sym_92 ψ Y * aux_sym_92 ψ X :=
  h.iff.2 (by rw [transpose_mul, mul_assoc, h.iff.1 rfl, ← mul_assoc, h.iff.1 rfl, mul_assoc])
theorem aux_sym_6650.aux_sym_4684 (X : M n Z) : aux_sym_92 ψ (aux_sym_92 ψ X) = X := h.iff.2 (neg_injective (by
  simpa only [transpose_mul, transpose_transpose, ← aux_eq_lem_12487, h.1, map_neg, neg_mul, mul_neg] using
    congrArg transpose (h.iff.1 (rfl : aux_sym_92 ψ X = _)).symm))
theorem aux_sym_6650.aux_sym_79 (X : M n Z) : (aux_sym_92 ψ X).trace = X.trace := by rw [aux_sym_7060, trace_mul_cycle, h.i, one_mul, trace_transpose]
theorem aux_sym_6650.det (X : M n Z) : (aux_sym_92 ψ X).det = X.det := by rw [aux_sym_7060, det_mul_comm, ← mul_assoc, h.i, one_mul, det_transpose]
theorem aux_sym_6650.aux_sym_3790 : Xᵀ * up Z ψ * X = up Z ψ ↔ aux_sym_92 ψ X * X = 1 := by
  rw [h.iff.1 rfl, mul_assoc, (IsUnit.of_mul_eq_one _ h.i).mul_eq_left]
theorem aux_sym_6650.aux_sym_1126 (s : aux_sym_92 ψ Y = -Y) (c : Commute Y X) : Commute Y (aux_sym_92 ψ X) := neg_injective (by
  simpa only [h.mul, s, neg_mul, mul_neg] using congrArg (aux_sym_92 ψ) c.symm.eq)
end
def B (a : M n ℚ) : Subalgebra ℚ (M n ℚ) := (Subalgebra.centralizer ℚ {a}).copy {x | Commute a x} (Set.ext fun x => by
  simp [Set.mem_centralizer_iff, Commute, SemiconjBy])
structure aux_sym_4831 (ψ a : M n ℚ) : Prop where
  sk : aux_sym_6650 ψ
  as : aux_sym_92 ψ a = -a
  a0 : a ≠ 0
  aux_sym_4696 : ∀ c, (∀ x ∈ B a, Commute x c) → c ∈ Algebra.adjoin ℚ {a} ∧ (c ≠ 0 → IsUnit c)
  nd : aux_sym_10849 (B a).toSubmodule
theorem aux_sym_8942 (m : x ∈ B a) : ∀ y ∈ (B a).toSubmodule, x * y ∈ (B a).toSubmodule ∧ y * x ∈ (B a).toSubmodule :=
  fun _ k => ⟨(B a).mul_mem m k, (B a).mul_mem k m⟩
theorem aux_sym_4831.aux_decl_130 (f : aux_sym_4831 ψ a) (c : ∀ x ∈ B a, Commute x y) (z : y ≠ 0) : ∃ y', y * y' = 1 ∧ ∀ x ∈ B a, Commute x y' := by
  obtain ⟨u, rfl⟩ := (f.aux_sym_4696 y c).2 z
  exact ⟨_, u.mul_inv, fun x m => (c x m).units_inv_right⟩
theorem aux_sym_4831.aux_sym_344 (f : aux_sym_4831 ψ a) : ∃ (k : ℕ) (b b' : Fin k → M n ℚ) (ν : M n ℚ), aux_sym_8737 (B a).toSubmodule b b' ∧
    (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ ∀ x ∈ B a, Commute x ν := by
  obtain ⟨k, b, b', h, o⟩ := aux_sym_10312 f.nd
  obtain ⟨t, ht⟩ : ∃ t : M n ℚ →ₗ[ℚ] M n ℚ, ∀ y, ∑ i, b i * y * b' i = t y :=
    ⟨∑ i, LinearMap.mulLeftRight ℚ (b i, b' i), fun y => by simp⟩
  have c : ∀ y, ∀ x ∈ B a, Commute x (t y) := fun y x m => ht y ▸ h.aux_sym_1126 (aux_sym_8942 m) y
  have n0 : (1 : M n ℚ) ≠ 0 := fun e => f.a0 (by rw [← mul_one a, e, mul_zero])
  obtain ⟨r, r1, r2⟩ := f.aux_decl_130 (c 1) fun e => n0 (by
    have := congrArg trace ((ht 1).trans e)
    simp only [mul_one, trace_sum, trace_mul_comm (b _), o, trace_zero, sum_const, card_fin, nsmul_eq_mul, Nat.cast_eq_zero] at this
    subst this
    exact (h.e 1 (B a).one_mem).symm)
  refine (f.aux_decl_130 (y := ∑ k, t (b k) * b' k) (fun x m => ?_) fun e => n0 ?_).elim fun ν k => ⟨_, b, b', ν, h, by simpa only [ht] using k.1, k.2⟩
  · have u : ∀ y, t (x * y) = t (y * x) := fun y => by
      simpa only [← ht, mul_assoc, LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply] using
        h.sum_eq_lem_194 ((LinearMap.mul ℚ _).compl₂ (LinearMap.mulLeft ℚ y)) (aux_sym_8942 m)
    have v := h.aux_sym_8755 (LinearMap.mul ℚ _ ∘ₗ t) (aux_sym_8942 m)
    simp only [u, h.sum_eq_lem_194 (LinearMap.mul ℚ _ ∘ₗ t) (aux_sym_8942 m), LinearMap.comp_apply] at v
    have w := h.sum_eq_lem_194 (LinearMap.mul ℚ _ ∘ₗ t) (aux_sym_8942 m)
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', ← mul_assoc, ← (c _ x m).eq] at v w
    simpa only [Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc] using w.symm.trans v
  let F : M n ℚ →ₗ[ℚ] M n ℚ := ∑ i, (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (b' i)).smulRight (t (b i) * r)
  have aux_sym_5369 : ∀ y, F y = t (∑ i, (b' i * y).trace • b i) * r := fun y => by simp [F, sum_mul]
  have aux_sym_4354 : ∀ y, (∀ x ∈ B a, Commute x y) → F y = y := fun y u => by
    rw [aux_sym_5369, h.e y (u a (Commute.refl a)), ← ht, sum_congr rfl fun i _ => by rw [(u _ (h.m i)).eq, ← mul_one (b i), mul_assoc],
      ← mul_sum, ht, mul_assoc, r1, mul_one]
  rw [← aux_sym_4354 1 fun x _ => .one_right x, (LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := F) (LinearMap.ext fun y =>
    aux_sym_4354 _ fun x m => aux_sym_5369 y ▸ (c _ x m).mul_right (r2 x m))).1 ?_, LinearMap.zero_apply]
  simpa [F, LinearMap.trace_smulRight, mul_sum, trace_mul_comm (b' _), trace_mul_comm r, mul_assoc, (r2 _ (h.m' _)).eq]
    using congrArg (fun y => (r * y).trace) e

variable [StarRing Z] [Ring R] [Algebra ℚ R] [StarRing R] [Algebra Z R] [IsScalarTower ℚ Z R] [StarModule Z R]
abbrev aux_sym_2528 : M n Z →+* M n Z := (starRingEnd Z).mapMatrix
theorem aux_eq_lem_3440 (z : Z) (X : M n Z) : aux_sym_2528 (z • X) = star z • aux_sym_2528 X := Matrix.ext fun _ _ => star_mul' _ _
theorem aux_eq_lem_9094 (X : M n Z) : aux_sym_2528 (aux_sym_2528 X) = X := Matrix.ext fun _ _ => star_star _
variable (ψ a) in
structure aux_sym_10430 (κ : M n ℚ →ₗ[ℚ] R) : Prop where
  one : κ 1 = 1
  mul : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y
  st : ∀ {x}, x ∈ B a → κ (aux_sym_92 ψ x) = star (κ x)
  aux_sym_625 : ∀ x, (∀ y ∈ B a, Commute (κ y) x) → ∀ y, Commute y x
variable (ψ a) in
structure aux_sym_4578 (κ : M n ℚ →ₗ[ℚ] R) (s : R →ₗ[Z] M n Z) (π : M n Z →ₗ[Z] R) : Prop where
  aux_sym_10448 : ∀ x y, s (x * y) = s x * s y
  sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y
  aux_sym_6886 : ∀ x, π (s x) = x
  pm : ∀ {X}, Commute (up Z a) X → ∀ Y, π (X * Y) = π X * π Y
  pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y
  aux_sym_8149 : ∀ {X}, Commute (up Z a) X → π (aux_sym_92 ψ (aux_sym_2528 X)) = star (π X)
  fld_2875 : ∀ x, s (star x) = aux_sym_92 ψ (aux_sym_2528 (s x))
theorem aux_sym_5344 {ι : Type} [Fintype ι] {b b' : ι → M n ℚ} {ν : M n ℚ} (f : aux_sym_4831 ψ a) (h : aux_sym_8737 (B a).toSubmodule b b')
    (n1 : (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1) (aux_sym_6544 : ∀ x ∈ B a, Commute x ν) {κ : M n ℚ →ₗ[ℚ] R} (k : aux_sym_10430 ψ a κ)
    (inj : Function.Injective (algebraMap Z R)) (aux_sym_625 : ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x) :
    ∃ s π, aux_sym_4578 (Z := Z) ψ a κ s π ∧ ∀ x, algebraMap Z R (s x).trace = ∑ i, κ (b i) * x * κ (b' i * ν) := by
  have aux_sym_6050 : ν ∈ B a := aux_sym_6544 a (Commute.refl a)
  have m : ∀ i, b i ∈ B a := h.m
  have m' : ∀ i, b' i ∈ B a := h.m'
  let β := fun x : R => ((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeftRight ℚ (x, κ ν))).compl₁₂ κ κ
  have hβ : ∀ x u v, β x u v = κ u * (x * κ v * κ ν) := fun _ _ _ => rfl
  have zc : ∀ c ∈ B a, (∀ x ∈ B a, Commute x c) → ∀ y, Commute y (κ c) := fun c p q =>
    k.aux_sym_625 _ fun y r => (k.mul r p).symm.trans ((congrArg κ (q y r)).trans (k.mul p r))
  choose aux_sym_8380 hT using fun x => aux_sym_625 (∑ i, κ (b i) * (x * κ (b' i) * κ ν)) (k.aux_sym_625 _ fun y p => by
    simpa only [hβ, Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc, k.mul p (m _), k.mul (m' _) p, (zc ν aux_sym_6050 aux_sym_6544 (κ y)).eq]
      using h.aux_sym_8755 (β x) (aux_sym_8942 p))
  obtain ⟨T, rfl⟩ : ∃ T : R →ₗ[Z] Z, T = aux_sym_8380 := ⟨⟨⟨aux_sym_8380, fun x y => inj (by simp only [map_add, hT, mul_add, add_mul, sum_add_distrib])⟩,
    fun z x => inj (by simp only [RingHom.id_apply, smul_eq_mul, map_mul, hT, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_sum])⟩, rfl⟩
  have aux_sym_5369 : ∀ y ∈ B a, ∀ x, T (κ y * x) = T (x * κ y) := fun y p x => inj (by
    simpa only [hβ, hT, mul_assoc, k.mul p (m' _), k.mul (m _) p] using h.sum_eq_lem_194 (β x) (aux_sym_8942 p))
  obtain ⟨s, hs⟩ : ∃ s : R →ₗ[Z] M n Z, ∀ x, s x = ∑ i, T (κ (b' i) * x) • up Z (b i) :=
    ⟨∑ i, (T ∘ₗ LinearMap.mulLeft Z (κ (b' i))).smulRight (up Z (b i)), fun x => by simp⟩
  obtain ⟨π, hπ⟩ : ∃ π : M n Z →ₗ[Z] R, ∀ X, π X = ∑ i, (up Z (b' i) * X).trace • κ (b i) :=
    ⟨∑ i, (traceLinearMap _ Z Z ∘ₗ LinearMap.mulLeft Z (up Z (b' i))).smulRight (κ (b i)), fun x => by simp⟩
  let γ := fun x : R => LinearMap.mk₂ ℚ (fun u v : M n ℚ => T (κ v * x) • up Z u) (by simp) (by simp [smul_comm (T _)]) (by simp [add_mul, add_smul])
    (by simp)
  have sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y := fun p x => ⟨by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, mul_sum, mul_smul_comm, k.mul (m' _) p, mul_assoc] using (h.aux_sym_8755 (γ x) (aux_sym_8942 p)).symm, by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, sum_mul, smul_mul_assoc, k.mul p (m' _), mul_assoc, aux_sym_5369 _ p] using
      (h.sum_eq_lem_194 (γ x) (aux_sym_8942 p)).symm⟩
  have pl : ∀ {y}, y ∈ B a → ∀ X, π (up Z y * X) = κ y * π X := fun {y} p X => by
    have : ∑ i, (up Z (b' i) * X).trace • κ (y * b i) = ∑ i, (up Z (b' i * y) * X).trace • κ (b i) := h.aux_sym_8755 (LinearMap.mk₂ ℚ
      (fun u v : M n ℚ => (up Z v * X).trace • κ u) (by simp) (by simp [smul_comm (trace _)]) (by simp [add_mul, add_smul]) (by simp)) (aux_sym_8942 p)
    simpa only [hπ, map_mul, mul_sum, mul_smul_comm, k.mul p (m _), mul_assoc] using this.symm
  have pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y := fun p => by
    simpa only [hπ, ← map_mul, trace_alg_hom_eq_lem, algebraMap_smul, map_sum, map_smul] using congrArg κ (h.e _ p)
  have sp : ∀ {X}, Commute (up Z a) X → ∃ z : ι → Z, ∑ i, z i • up Z (b i) = X := fun c => ⟨_, h.trace_sum_eq_of_subalgebra_lem fun y p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (by simpa [← AlgHom.map_adjoin_singleton] using ⟨y, (f.aux_sym_4696 y p).1, rfl⟩ :
      up Z y ∈ Algebra.adjoin ℚ {up Z a}) c.symm⟩
  have aux_sym_6886 : ∀ x, π (s x) = x := fun x => by
    have e : ∀ j, ∑ i, κ (b i) * (κ (b j) * (κ (b' i) * x * κ (b' j) * κ ν)) = x * κ ((∑ i, b i * b j * b' i) * b' j * ν) := fun j => by
      have c := fun x p => h.aux_sym_1126 (aux_sym_8942 (x := x) p) (b j)
      rw [k.mul (mul_mem (c a (Commute.refl a)) (m' j)) aux_sym_6050, k.mul (c a (Commute.refl a)) (m' j), ← mul_assoc, ← mul_assoc,
        (zc _ (c a (Commute.refl a)) c x).eq]
      simp only [map_sum, k.mul (mul_mem (m _) (m _)) (m' _), k.mul (m _) (m _), sum_mul, ← mul_assoc]
    simp only [hs, map_sum, map_smul, pu (m _)]
    simp only [Algebra.smul_def, Algebra.commutes]
    simp only [hT, mul_sum]
    rw [sum_comm, sum_congr rfl fun j _ => e j, ← mul_sum, ← map_sum, ← sum_mul, n1, k.one, mul_one]
  have s1 : ∀ {X}, Commute (up Z a) X → ∀ x, s (π X * x) = X * s x ∧ s (x * π X) = s x * X := fun c x => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, sl (m _), and_self]
  have aux_sym_6198 : ∀ x, Commute (up Z a) (s x) := fun x => (sl (Commute.refl a) x).1.symm.trans
    ((congrArg s (zc a (Commute.refl a) (fun _ p => Commute.symm p) x).symm).trans (sl (Commute.refl a) x).2)
  have aux_sym_8149 : ∀ {X}, Commute (up Z a) X → π (aux_sym_92 ψ (aux_sym_2528 X)) = star (π X) := fun c => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), aux_eq_lem_3440, aux_eq_lem_6579, aux_eq_lem_3455, pu (f.sk.aux_sym_1126 f.as (m _)), k.st (m _), star_sum, star_smul]
  have sa' : ∀ x, Commute (up Z a) (aux_sym_92 ψ (aux_sym_2528 (s x))) := fun x =>
    f.sk.aux_sym_1126 (by rw [aux_eq_lem_3455, f.as, map_neg]) (by simpa only [aux_eq_lem_6579] using (aux_sym_6198 x).map aux_sym_2528)
  have aux_sym_10448 : ∀ x y, s (x * y) = s x * s y := fun x y => by rw [← (s1 (aux_sym_6198 x) y).1, aux_sym_6886]
  have e0 := (s1 (sa' 1) 1).2
  rw [aux_sym_8149 (aux_sym_6198 1), aux_sym_6886, star_one, mul_one] at e0
  have e1 : aux_sym_92 ψ (aux_sym_2528 (s 1)) = s 1 := by rw [e0, map_mul, f.sk.mul, aux_eq_lem_14421, aux_eq_lem_9094, f.sk.aux_sym_4684]
  refine ⟨s, π, ⟨aux_sym_10448, sl, aux_sym_6886, fun c Y => ?_, pu, aux_sym_8149, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, smul_mul_assoc, pl (m _)]
  · have := (s1 (sa' x) 1).1
    rwa [aux_sym_8149 (aux_sym_6198 x), aux_sym_6886, mul_one, ← e1, ← f.sk.mul, ← map_mul, ← aux_sym_10448, one_mul] at this
  have := congrArg (fun y => T (κ y * x)) (h.e' 1 (B a).one_mem)
  simp only [map_sum, map_smul, sum_mul, smul_mul_assoc, mul_one, k.one, one_mul, LinearMap.map_smul_of_tower] at this
  simp only [hs, trace_sum, trace_smul, trace_alg_hom_eq_lem, smul_eq_mul, mul_comm (T _), ← Algebra.smul_def, this, hT, k.mul (m' _) aux_sym_6050, mul_assoc]

end aux_sym_6671.aux_sym_532
