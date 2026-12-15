import Proofs.ArtinGalois.MatrixLinearNs1842SumStruct60
import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticExists

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 WittSubspaceNs1120)
variable {g r : ℕ}

def pp : ArtinGaloisFramesNs (g + r) →ₗ[ℤ] ArtinGaloisFramesNs g := LinearMap.funLeft ℤ ℤ fun i => matrix_linear_eq_lem_9940 g r (.inl i)
def convexMeasureDef_42 : ArtinGaloisFramesNs (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => matrix_linear_eq_lem_9940 g r (.inr (.inl j))
def wt : ArtinGaloisFramesNs (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j))
def primeSpectrumIdealPrimeSpectrumDef_10 (g : ℕ) (w : Fin r → ℤ) : ArtinGaloisFramesNs (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (matrix_linear_eq_lem_9940 g r).symm
lemma matrix_linear_eq_lem_4300 {x y : ArtinGaloisFramesNs (g + r)} (h1 : pp x = pp y) (h2 : convexMeasureDef_42 x = convexMeasureDef_42 y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma core_arithmetic_eq_zero_lem_592 (a : ArtinGaloisFramesNs g) : pp (matrix_det_eq_lem a : ArtinGaloisFramesNs (g + r)) = a := by ext i; simp [pp, matrix_det_eq_lem]
@[simp] lemma core_arithmetic_eq_zero_lem_518 (a : ArtinGaloisFramesNs g) : convexMeasureDef_42 (matrix_det_eq_lem a : ArtinGaloisFramesNs (g + r)) = 0 := by ext i; simp [convexMeasureDef_42, matrix_det_eq_lem]
@[simp] lemma core_arithmetic_eq_zero_lem_704 (a : ArtinGaloisFramesNs g) : wt (matrix_det_eq_lem a : ArtinGaloisFramesNs (g + r)) = 0 := by ext i; simp [wt, matrix_det_eq_lem]
@[simp] lemma core_arithmetic_eq_zero_lem_768 (w : Fin r → ℤ) : pp (primeSpectrumIdealPrimeSpectrumDef_10 g w) = 0 := by ext i; simp [pp, primeSpectrumIdealPrimeSpectrumDef_10]
@[simp] lemma core_arithmetic_eq_zero_lem_444 (w : Fin r → ℤ) : convexMeasureDef_42 (primeSpectrumIdealPrimeSpectrumDef_10 g w) = 0 := by ext i; simp [convexMeasureDef_42, primeSpectrumIdealPrimeSpectrumDef_10]
@[simp] lemma core_arithmetic_eq_lem_21690 (w : Fin r → ℤ) : wt (primeSpectrumIdealPrimeSpectrumDef_10 g w) = w := by ext i; simp [wt, primeSpectrumIdealPrimeSpectrumDef_10]
lemma matrix_linear_iff_lem_246 (j : Fin r) : low ℤ g j = Pi.single (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) 1 := rfl
@[simp] lemma artin_galois_eq_lem_3868 (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, matrix_linear_iff_lem_246]
@[simp] lemma core_arithmetic_eq_zero_lem_834 (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, matrix_linear_iff_lem_246]
@[simp] lemma core_arithmetic_eq_lem_1786 (j : Fin r) : convexMeasureDef_42 (low ℤ g j) = Pi.single j 1 := by ext i; simp [convexMeasureDef_42, matrix_linear_iff_lem_246, Pi.single_apply]
lemma matrix_linear_eq_of_submodule_lem_124 (a b : ArtinGaloisFramesNs g) : (matrix_det_eq_lem (a + b) : ArtinGaloisFramesNs (g + r)) = matrix_det_eq_lem a + matrix_det_eq_lem b := matrix_linear_eq_lem_4300 (by simp) (by simp) (by simp)
lemma core_arithmetic_eq_lem_25742 (a b : ArtinGaloisFramesNs g) : (matrix_det_eq_lem (a - b) : ArtinGaloisFramesNs (g + r)) = matrix_det_eq_lem a - matrix_det_eq_lem b := matrix_linear_eq_lem_4300 (by simp) (by simp) (by simp)
lemma core_arithmetic_eq_zero_lem_286 (a : ArtinGaloisFramesNs g) : (matrix_det_eq_lem (-a) : ArtinGaloisFramesNs (g + r)) = -matrix_det_eq_lem a := matrix_linear_eq_lem_4300 (by simp) (by simp) (by simp)
lemma bij_eq_lem : (matrix_det_eq_lem 0 : ArtinGaloisFramesNs (g + r)) = 0 := matrix_linear_eq_lem_4300 (by simp) (by simp) (by simp)
lemma core_arithmetic_eq_lem_2944 (k : ℤ) (a : ArtinGaloisFramesNs g) : (matrix_det_eq_lem (k • a) : ArtinGaloisFramesNs (g + r)) = k • matrix_det_eq_lem a :=
  matrix_linear_eq_lem_4300 (by rw [map_smul, core_arithmetic_eq_zero_lem_592, core_arithmetic_eq_zero_lem_592]) (by rw [map_smul, core_arithmetic_eq_zero_lem_518, core_arithmetic_eq_zero_lem_518, smul_zero])
    (by rw [map_smul, core_arithmetic_eq_zero_lem_704, core_arithmetic_eq_zero_lem_704, smul_zero])
lemma artin_galois_eq_lem_1022 (x y : ArtinGaloisFramesNs (g + r)) : coreArithmeticDef_62 x y = coreArithmeticDef_62 (pp x) (pp y) + (wt x ⬝ᵥ convexMeasureDef_42 y - convexMeasureDef_42 x ⬝ᵥ wt y) := by
  rw [matrix_linear_eq_lem_6746, matrix_linear_eq_lem_6746, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma core_arithmetic_eq_lem_5194 (a : ArtinGaloisFramesNs g) (y : ArtinGaloisFramesNs (g + r)) : coreArithmeticDef_62 (matrix_det_eq_lem a) y = coreArithmeticDef_62 a (pp y) := by simp [artin_galois_eq_lem_1022]
lemma core_arithmetic_eq_lem_18960 (a : ArtinGaloisFramesNs g) (y : ArtinGaloisFramesNs (g + r)) : coreArithmeticDef_62 y (matrix_det_eq_lem a) = coreArithmeticDef_62 (pp y) a := by simp [artin_galois_eq_lem_1022]

structure CoreArithmeticNs3798 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : ArtinGaloisFramesNs (g + r) → F) : Prop where
  pure : WittSubspaceNs1120 h ζ fun a => u (matrix_det_eq_lem a)
  even : ∀ a, u (-a) = u a
  convex_measure_exists_lem_240 : ∀ a n, u (a + (2 * h) • matrix_det_eq_lem n) = ζ (4 * h ^ 2 * sumDef_8 n + 2 * h * coreArithmeticDef_62 (matrix_det_eq_lem n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (coreArithmeticDef_62 d a) * u a
  core_arithmetic_prop_of_sum_lem_62 : ∃ s : (artinGaloisDef_1040 g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : artinGaloisDef_1040 g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * coreArithmeticDef_62 y (matrix_det_eq_lem (coreArithmeticDef_20 e))) *
      (u (a + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)) * u (b + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)) * u (c + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)) * u (d + y + h • matrix_det_eq_lem (coreArithmeticDef_20 e)))
def ArtinGaloisMemNs {F : Type} [CommRing F] (h : ℤ) (u : ArtinGaloisFramesNs (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • matrix_det_eq_lem e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F}
lemma abs_sum_mem_lem_6 (S : SumStruct60 h ζ u) : CoreArithmeticNs3798 h ζ u := by
  refine ⟨S.pure, S.even, S.convex_measure_exists_lem_240, fun a d h1 h2 => ?_, 0, by simpa using S.core_arithmetic_prop_of_sum_lem_62⟩
  have z : ∀ x y : ArtinGaloisFramesNs (g + r), pp x = 0 → wt x = 0 → wt y = 0 → coreArithmeticDef_62 x y = 0 := fun x y a b c => by simp [artin_galois_eq_lem_1022, a, b, c]
  let H : AddSubgroup (ArtinGaloisFramesNs (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (coreArithmeticDef_62 d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩
        refine ⟨by simp [x1, core_arithmetic_le_lem_1694], by simp [core_arithmetic_le_lem_5742, y2], fun a => ?_⟩
        rw [← add_assoc, h_val_hyp_172, core_arithmetic_le_lem_5916, matrix_linear_eq_lem_2212, z y x core_arithmetic_le_lem_1694 y2 core_arithmetic_le_lem_5742, add_zero, matrix_linear_eq_lem_7984, S.pure.core_arithmetic_le_lem_4540]; ring
      neg_mem' := by
        rintro x ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩
        refine ⟨by simp [x1], by simp [core_arithmetic_le_lem_5742], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, core_arithmetic_le_lem_5916, S.even, matrix_linear_eq_lem_13932, matrix_linear_eq_lem_7912] }
  have e : d = ∑ j, convexMeasureDef_42 d j • low ℤ g j := matrix_linear_eq_lem_4300
    (by simp only [map_sum, map_smul, artin_galois_eq_lem_3868, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, core_arithmetic_eq_lem_1786]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, core_arithmetic_eq_zero_lem_834, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨artin_galois_eq_lem_3868 j, core_arithmetic_eq_zero_lem_834 j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma CoreArithmeticNs3798.sum_eq_lem_20 (S : CoreArithmeticNs3798 h ζ u) (a : ArtinGaloisFramesNs (g + r)) {d : ArtinGaloisFramesNs (g + r)} (n : ArtinGaloisFramesNs g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (coreArithmeticDef_62 d a) * u a := by
  have e : a + d = a + (d - (4 * h) • matrix_det_eq_lem n) + (2 * h) • matrix_det_eq_lem ((2 : ℤ) • n) := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
  have p : pp (d - (4 * h) • matrix_det_eq_lem n) = 0 := by rw [map_sub, map_smul, core_arithmetic_eq_zero_lem_592, h1, sub_self]
  rw [e, S.convex_measure_exists_lem_240, S.low _ _ p (by rw [map_sub, map_smul, core_arithmetic_eq_zero_lem_704, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.core_arithmetic_le_lem_4540,
    matrix_linear_eq_lem_13994, matrix_linear_eq_lem_2212, core_arithmetic_eq_lem_5194 _ (_ - _), p]
  congr 1
  refine matrix_linear_eq_lem_12598 S.pure (2 * sumDef_8 n) ?_
  simp only [core_arithmetic_eq_lem_2944, matrix_linear_eq_lem_2928, matrix_linear_eq_lem_5892, matrix_linear_eq_zero_lem_186]; ring
lemma CoreArithmeticNs3798.map {F' : Type} [CommRing F'] (S : CoreArithmeticNs3798 h ζ u) (f : F →+* F') : CoreArithmeticNs3798 h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨matrix_linear_eq_lem_11118 S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.convex_measure_exists_lem_240, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma CoreArithmeticNs3798.tensorLiouvilleDef_10 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : CoreArithmeticNs3798 h (fun n => f (ζ n)) fun a => f (u a)) : CoreArithmeticNs3798 h ζ u :=
  ⟨matrix_linear_prop_of_inj_lem_34 f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.convex_measure_exists_lem_240 a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma CoreArithmeticNs3798.smul (S : CoreArithmeticNs3798 h ζ u) (κ : F) : CoreArithmeticNs3798 h ζ fun a => κ * u a :=
  ⟨matrix_linear_eq_lem_6698 S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.convex_measure_exists_lem_240]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma ArtinGaloisMemNs.convex_measure_le_lem_18 (H : ArtinGaloisMemNs h u) : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs300 h fun a => u (matrix_det_eq_lem a) := fun a => (H (matrix_det_eq_lem a)).imp fun m hm => by
  simpa only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure WittSubspaceNs282 (h : ℤ) (φ ψ : ArtinGaloisFramesNs (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  core_arithmetic_prop_of_sum_lem_62 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : ArtinGaloisFramesNs g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • matrix_det_eq_lem m) * φ (b + y + h • matrix_det_eq_lem m) * φ (c + y + h • matrix_det_eq_lem m) * φ (d + y + h • matrix_det_eq_lem m)
  le : ∀ a m, φ (a + h • matrix_det_eq_lem m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • matrix_det_eq_lem m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : ArtinGaloisFramesNs (g + r) → Γ}
lemma WittSubspaceNs282.witt_subspace_le_of_fin_place_ideal_lem_2 (T : WittSubspaceNs282 h φ ψ) (a b : ArtinGaloisFramesNs (g + r)) (m : ArtinGaloisFramesNs g) (e : b = a + h • matrix_det_eq_lem m) : φ b ≤ ψ a := e ▸ T.le a m
lemma WittSubspaceNs282.matrix_linear_le_lem_2210 (T : WittSubspaceNs282 h φ ψ) (a b : ArtinGaloisFramesNs (g + r)) (m : ArtinGaloisFramesNs g) (e : b = -(a + h • matrix_det_eq_lem m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma WittSubspaceNs282.convex_measure_exists_lem_240 (T : WittSubspaceNs282 h φ ψ) (a : ArtinGaloisFramesNs (g + r)) (n : ArtinGaloisFramesNs g) : ψ (a + h • matrix_det_eq_lem n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • matrix_det_eq_lem n)
    rw [← hm]; exact T.witt_subspace_le_of_fin_place_ideal_lem_2 _ _ (n + m) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.witt_subspace_le_of_fin_place_ideal_lem_2 _ _ (m - n) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
lemma WittSubspaceNs282.mvpoly_poly_eq_lem_14 (T : WittSubspaceNs282 h φ ψ) (a : ArtinGaloisFramesNs (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.matrix_linear_le_lem_2210 _ _ (-m) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma WittSubspaceNs282.congr (T : WittSubspaceNs282 h φ ψ) {a b : ArtinGaloisFramesNs (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.witt_subspace_le_of_fin_place_ideal_lem_2 _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma WittSubspaceNs282.matrix_linear_le_lem_1846 (T : WittSubspaceNs282 (2 * l) φ ψ) (X Y : ArtinGaloisFramesNs (g + r)) (s : ArtinGaloisFramesNs g) :
    (ψ (X + l • matrix_det_eq_lem s) * ψ (Y + l • matrix_det_eq_lem s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • matrix_det_eq_lem s)
  obtain ⟨polynomial_rings_not_lem_24, h2⟩ := T.ex (Y + l • matrix_det_eq_lem s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • matrix_det_eq_lem s + (2 * l) • matrix_det_eq_lem n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • matrix_det_eq_lem s + (2 * l) • matrix_det_eq_lem polynomial_rings_not_lem_24 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.core_arithmetic_prop_of_sum_lem_62 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.witt_subspace_le_of_fin_place_ideal_lem_2 0 (p + -p + (2 * l) • matrix_det_eq_lem m) m (by module)
  have e2 := T.matrix_linear_le_lem_2210 (X - Y) (q + -p + (2 * l) • matrix_det_eq_lem m) (n1 - polynomial_rings_not_lem_24 - m) (by rw [hp, hq]; (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  have matrix_linear_eq_lem_9940 := T.matrix_linear_le_lem_2210 (X + Y) (-q + -p + (2 * l) • matrix_det_eq_lem m) (s + n1 + polynomial_rings_not_lem_24 - m) (by rw [hp, hq]; (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  calc _ = ψ (X + l • matrix_det_eq_lem s) * ψ (X + l • matrix_det_eq_lem s) * ψ (Y + l • matrix_det_eq_lem s) * ψ (Y + l • matrix_det_eq_lem s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   matrix_linear_eq_lem_9940
    _ = _ := by ac_rfl
lemma WittSubspaceNs282.artin_galois_eq_lem_1714 (T : WittSubspaceNs282 (2 * l) φ ψ) (X Y : ArtinGaloisFramesNs (g + r)) :
    ∃ s : ArtinGaloisFramesNs g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • matrix_det_eq_lem s) * ψ (Y + l • matrix_det_eq_lem s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨log_sum_prod_exists_lem, h2⟩ := T.ex (X - Y)
  obtain ⟨abelian_heights_eq_lem_2914, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + log_sum_prod_exists_lem + (2 : ℤ) • abelian_heights_eq_lem_2914 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.core_arithmetic_prop_of_sum_lem_62 (X + Y + (2 * l) • matrix_det_eq_lem m1) (X - Y + (2 * l) • matrix_det_eq_lem log_sum_prod_exists_lem) (0 + (2 * l) • matrix_det_eq_lem abelian_heights_eq_lem_2914)
    (0 + (2 * l) • matrix_det_eq_lem abelian_heights_eq_lem_2914) (-X - l • matrix_det_eq_lem s) (by rw [hs]; (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.matrix_linear_le_lem_1846 X Y s)⟩
  have e1 := T.witt_subspace_le_of_fin_place_ideal_lem_2 (Y + l • matrix_det_eq_lem s) (X + Y + (2 * l) • matrix_det_eq_lem m1 + (-X - l • matrix_det_eq_lem s) + (2 * l) • matrix_det_eq_lem m) (m1 + m - s) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  have e2 := T.matrix_linear_le_lem_2210 (Y + l • matrix_det_eq_lem s) (X - Y + (2 * l) • matrix_det_eq_lem log_sum_prod_exists_lem + (-X - l • matrix_det_eq_lem s) + (2 * l) • matrix_det_eq_lem m) (-log_sum_prod_exists_lem - m) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  have matrix_linear_eq_lem_9940 := T.matrix_linear_le_lem_2210 (X + l • matrix_det_eq_lem s) (0 + (2 * l) • matrix_det_eq_lem abelian_heights_eq_lem_2914 + (-X - l • matrix_det_eq_lem s) + (2 * l) • matrix_det_eq_lem m) (-abelian_heights_eq_lem_2914 - m) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  calc _ ≤ ψ (Y + l • matrix_det_eq_lem s) * ψ (Y + l • matrix_det_eq_lem s) * ψ (X + l • matrix_det_eq_lem s) * ψ (X + l • matrix_det_eq_lem s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) matrix_linear_eq_lem_9940) matrix_linear_eq_lem_9940
    _ = _ := by rw [sq]; ac_rfl

lemma WittSubspaceNs282.submodule_abs_le_of_matrix_lem (T : WittSubspaceNs282 (2 * l) φ ψ) (hl : Odd l) (convexMeasureDef_642 : 0 < l) (q : ArtinGaloisFramesNs (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • matrix_det_eq_lem c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • matrix_det_eq_lem c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (matrix_det_eq_lem a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : ArtinGaloisFramesNs (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [bij_eq_lem] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := matrix_linear_mem_of_ideal_submodule_lem_2 (fun a : ArtinGaloisFramesNs g × Set.Icc (-l) l => Additive.ofMul (p (matrix_det_eq_lem a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => matrix_linear_finite_lem_12 (fun a => Additive.ofMul (p (matrix_det_eq_lem a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : matrix_det_eq_lem (a + (2 * l) • n) + μ.1 • q = matrix_det_eq_lem a + μ.1 • q + (2 * l) • matrix_det_eq_lem n := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
        simp only [p, this, T.convex_measure_exists_lem_240]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • matrix_det_eq_lem a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.artin_galois_eq_lem_1714 ((l - k) • matrix_det_eq_lem a + (ν + δ) • q) ((-k) • matrix_det_eq_lem a + ν • q)
      have e1 : (l - k) • matrix_det_eq_lem a + (ν + δ) • q + ((-k) • matrix_det_eq_lem a + ν • q) = matrix_det_eq_lem a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • matrix_det_eq_lem a + (ν + δ) • q - ((-k) • matrix_det_eq_lem a + ν • q) = l • matrix_det_eq_lem a + δ • q := by module
      have matrix_linear_eq_lem_9940 : (l - k) • matrix_det_eq_lem a + (ν + δ) • q + l • matrix_det_eq_lem s = matrix_det_eq_lem ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
      have matrix_linear_eq_lem_662 : (-k) • matrix_det_eq_lem a + ν • q + l • matrix_det_eq_lem s = matrix_det_eq_lem ((-k) • a + l • s) + ν • q := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
      rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩, ⟨(-k) • a + l • s, ν, polynomial_rings_not_lem_24, convexMeasureDef_106⟩, ?_⟩
      have : p (matrix_det_eq_lem a + μ • q) * p (l • matrix_det_eq_lem a + δ • q) * p 0 * p 0 =
          (p (matrix_det_eq_lem ((l - k) • a + l • s) + (ν + δ) • q) * p (matrix_det_eq_lem ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [polynomial_rings_le_lem_1080, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (matrix_det_eq_lem a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (matrix_det_eq_lem a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma WittSubspaceNs282.shift (T : WittSubspaceNs282 (2 * l) φ ψ) (convexMeasureDef_642 : l ≠ 0) (G : ∀ a, ψ (matrix_det_eq_lem a) = 1) (P : ArtinGaloisFramesNs (g + r)) (a : ArtinGaloisFramesNs g) :
    ψ (P + matrix_det_eq_lem a) = ψ P := by
  have z : ψ 0 = 1 := bij_eq_lem (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := combinatorics_graph_exists_lem_178 (fun a => ψ (P + matrix_det_eq_lem a)) (N := 2 * l) (by omega) fun a n => by
    rw [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944, ← add_assoc, T.convex_measure_exists_lem_240]
  have k : ∀ a, ψ (P + matrix_det_eq_lem a) = ψ (P + matrix_det_eq_lem b) := fun a => by
    have := T.matrix_linear_le_lem_1846 (P + matrix_det_eq_lem b) (matrix_det_eq_lem (a - b)) 0
    rw [bij_eq_lem, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + matrix_det_eq_lem b + matrix_det_eq_lem (a - b) = P + matrix_det_eq_lem a by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module, show P + matrix_det_eq_lem b - matrix_det_eq_lem (a - b) = P + matrix_det_eq_lem (b - (a - b)) by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, bij_eq_lem, add_zero]
lemma WittSubspaceNs282.weighted_homog_sum_iff_lem (T : WittSubspaceNs282 (2 * l) φ ψ) (convexMeasureDef_642 : l ≠ 0) (G : ∀ a, ψ (matrix_det_eq_lem a) = 1) {a b : ArtinGaloisFramesNs (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift convexMeasureDef_642 G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma WittSubspaceNs282.matrixMatrixDef_250 (T : WittSubspaceNs282 (2 * l) φ ψ) (convexMeasureDef_642 : l ≠ 0) (G : ∀ a, ψ (matrix_det_eq_lem a) = 1) : CoreArithmeticNs2378 (fun a => matrixLinearDef_900 (ψ a)) 0 := by
  have z : ψ 0 = 1 := bij_eq_lem (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, matrixLinearDef_900 (ψ (P + Q)) + matrixLinearDef_900 (ψ (P - Q)) = matrixLinearDef_900 (ψ P) + matrixLinearDef_900 (ψ P) + matrixLinearDef_900 (ψ Q) + matrixLinearDef_900 (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.artin_galois_eq_lem_1714 P Q
    rw [← core_arithmetic_eq_lem_2944, T.shift convexMeasureDef_642 G, T.shift convexMeasureDef_642 G, z, mul_one, mul_one] at hs
    rw [← artin_galois_le_lem_1172 (T.ne _) (T.ne _), hs, card_eq_lem_550 (mul_ne_zero (T.ne _) (T.ne _)), artin_galois_le_lem_1172 (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.mvpoly_poly_eq_lem_14], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma WittSubspaceNs282.pow (T : WittSubspaceNs282 (2 * l) φ ψ) (convexMeasureDef_642 : l ≠ 0) (G : ∀ a, ψ (matrix_det_eq_lem a) = 1) (P : ArtinGaloisFramesNs (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← log_le_lem_776 (T.ne _) n0, card_eq_lem_550 (T.ne P)]; simpa using (T.matrixMatrixDef_250 convexMeasureDef_642 G).mul P n
  · rw [← log_le_lem_776 n0 (T.ne _), card_eq_lem_550 (T.ne P)]; simpa using (T.matrixMatrixDef_250 convexMeasureDef_642 G).mvpoly_poly_eq_lem_14.mul P n
def coeffDef_70 (o : complexAnalyticDef_96 r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma abs_exists_lem_424 (o : complexAnalyticDef_96 r) (j : Fin r) : (coeffDef_70 o j : ℚ) = suppCoeffDef o j := by
  rcases o with _ | p <;> simp [coeffDef_70, suppCoeffDef]
lemma core_arithmetic_exists_lem_848 (i : Fin r) : ∃ o, coeffDef_70 o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [coeffDef_70, Pi.single_apply]⟩
lemma core_arithmetic_exists_lem_406 {i i' : Fin r} (h : i ≠ i') : ∃ o, coeffDef_70 o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [coeffDef_70, Pi.single_apply]
lemma WittSubspaceNs282.all (T : WittSubspaceNs282 (2 * l) φ ψ) (convexMeasureDef_642 : l ≠ 0) (G : ∀ a, ψ (matrix_det_eq_lem a) = 1) (G' : ∀ o, ψ (primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) = 1)
    (a : ArtinGaloisFramesNs (g + r)) : ψ a = 1 := by
  have Q := T.matrixMatrixDef_250 convexMeasureDef_642 G
  have h1 : ∀ i, matrixLinearDef_900 (ψ (primeSpectrumIdealPrimeSpectrumDef_10 g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := core_arithmetic_exists_lem_848 i; rw [← e, G', matrix_linear_eq_zero_lem_146]
  have h2 : ∀ i i', i ≠ i' → matrixLinearDef_900 (ψ (primeSpectrumIdealPrimeSpectrumDef_10 g (Pi.single i 1) + primeSpectrumIdealPrimeSpectrumDef_10 g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := core_arithmetic_exists_lem_406 c
    rw [T.weighted_homog_sum_iff_lem convexMeasureDef_642 G (b := primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) (by simp [e]), G', matrix_linear_eq_zero_lem_146]
  rw [T.weighted_homog_sum_iff_lem convexMeasureDef_642 G (b := ∑ i, wt a i • primeSpectrumIdealPrimeSpectrumDef_10 g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, core_arithmetic_eq_lem_21690]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← log_le_lem_776 (T.ne _) one_ne_zero, matrix_linear_eq_zero_lem_146]
    simpa only [add_zero, smul_zero] using Q.core_arithmetic_prop_lem_8 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← log_le_lem_776 one_ne_zero (T.ne _), matrix_linear_eq_zero_lem_146, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.mvpoly_poly_eq_lem_14.core_arithmetic_prop_lem_8 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F}
lemma CoreArithmeticNs3798.polynomial_rings_eq_lem_48 (S : CoreArithmeticNs3798 h ζ u) (H : ArtinGaloisMemNs h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, WittSubspaceNs282 h (fun a => v (u a)) ψ := by
  have z := core_arithmetic_eq_lem_13824 v S.pure h0
  choose m hm using fun a => combinatorics_graph_exists_lem_178 (fun m => v (u (a + h • matrix_det_eq_lem m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • matrix_det_eq_lem (m + (2 : ℤ) • n) = a + h • matrix_det_eq_lem m + (2 * h) • matrix_det_eq_lem n := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
    rw [this, S.convex_measure_exists_lem_240, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • matrix_det_eq_lem (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : artinGaloisDef_1040 g → Fin 2 => v (u (a + y + h • matrix_det_eq_lem (coreArithmeticDef_20 m))) *
      v (u (b + y + h • matrix_det_eq_lem (coreArithmeticDef_20 m))) * v (u (c + y + h • matrix_det_eq_lem (coreArithmeticDef_20 m))) * v (u (d + y + h • matrix_det_eq_lem (coreArithmeticDef_20 m)))
    refine ⟨coreArithmeticDef_20 m, ?_⟩
    have := congrArg v (S.core_arithmetic_prop_of_sum_lem_62.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end OptimalSubvarieties.CoreArithmeticInjNs
