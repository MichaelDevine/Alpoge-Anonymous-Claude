import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearNs708

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)}

theorem matrix_linear_mem_lem_2148 {u w : K} (hu : u ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    u + w ∈ Y.localRing b q :=
  (primeDef_240 Y b q).add_mem hu hw

theorem matrix_linear_mem_lem_2468 {u w : K} (hu : u ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    u * w ∈ Y.localRing b q :=
  (primeDef_240 Y b q).mul_mem hu hw

theorem matrix_linear_mem_lem_102 : (1 : K) ∈ Y.localRing b q :=
  (primeDef_240 Y b q).one_mem

theorem sum_mem_lem_1528 : (0 : K) ∈ Y.localRing b q :=
  (primeDef_240 Y b q).zero_mem

theorem sum_mem_lem_624 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing b q) :
    ∑ i ∈ s, f i ∈ Y.localRing b q :=
  (primeDef_240 Y b q).sum_mem hf

theorem prod_mem_lem_380 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing b q) :
    ∏ i ∈ s, f i ∈ Y.localRing b q :=
  (primeDef_240 Y b q).prod_mem hf

theorem matrix_linear_mem_lem_1480 {u : K} (hu : u ∈ Y.localRing b q) (m : ℕ) : u ^ m ∈ Y.localRing b q :=
  (primeDef_240 Y b q).pow_mem hu m

open Classical in
def matrixLinearDef_568 (ψ : primeDef_240 Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.localRing b q then ψ ⟨w, h⟩ else 0

variable (ψ : primeDef_240 Y b q →+* ℂ)

theorem matrix_linear_mem_lem_856 {w : K} (h : w ∈ Y.localRing b q) : matrixLinearDef_568 ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [matrixLinearDef_568]
  exact dite_eq_left h

theorem matrix_linear_eq_lem_13364 {u w : K} (hu : u ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    matrixLinearDef_568 ψ (u + w) = matrixLinearDef_568 ψ u + matrixLinearDef_568 ψ w := by
  rw [matrix_linear_mem_lem_856 ψ (matrix_linear_mem_lem_2148 hu hw), matrix_linear_mem_lem_856 ψ hu, matrix_linear_mem_lem_856 ψ hw, ← map_add]
  rfl

theorem matrix_linear_eq_lem_10146 {u w : K} (hu : u ∈ Y.localRing b q) (hw : w ∈ Y.localRing b q) :
    matrixLinearDef_568 ψ (u * w) = matrixLinearDef_568 ψ u * matrixLinearDef_568 ψ w := by
  rw [matrix_linear_mem_lem_856 ψ (matrix_linear_mem_lem_2468 hu hw), matrix_linear_mem_lem_856 ψ hu, matrix_linear_mem_lem_856 ψ hw, ← map_mul]
  rfl

theorem matrix_linear_eq_zero_lem_1074 : matrixLinearDef_568 ψ 1 = 1 := by
  rw [matrix_linear_mem_lem_856 ψ matrix_linear_mem_lem_102, ← map_one ψ]
  rfl

theorem sum_eq_zero_lem_230 : matrixLinearDef_568 ψ 0 = 0 := by
  rw [matrix_linear_mem_lem_856 ψ sum_mem_lem_1528, ← map_zero ψ]
  rfl

theorem sum_mem_lem_1680 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing b q) :
    matrixLinearDef_568 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, matrixLinearDef_568 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sum_eq_zero_lem_230 ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRing b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      matrix_linear_eq_lem_13364 ψ (hf j (Finset.mem_insert_self j s)) (sum_mem_lem_624 s hs), ih hs]

theorem prod_mem_lem_70 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing b q) :
    matrixLinearDef_568 ψ (∏ i ∈ s, f i) = ∏ i ∈ s, matrixLinearDef_568 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_zero_lem_1074 ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRing b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      matrix_linear_eq_lem_10146 ψ (hf j (Finset.mem_insert_self j s)) (prod_mem_lem_380 s hs), ih hs]

theorem matrix_linear_eq_lem_2894 {u : K} (hu : u ∈ Y.localRing b q) (m : ℕ) :
    matrixLinearDef_568 ψ (u ^ m) = matrixLinearDef_568 ψ u ^ m := by
  rw [matrix_linear_mem_lem_856 ψ (matrix_linear_mem_lem_1480 hu m), matrix_linear_mem_lem_856 ψ hu, ← map_pow]
  rfl

theorem matrix_linear_eq_lem_5822 [Algebra k ℂ] {φ : Y.artin_galois_eq_lem_7100 b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.artin_galois_eq_lem_7100 b, ψ ⟨w, schemes_curves_mem_of_prime_lem_6 Y b q w.2⟩ = φ w) (w : Y.artin_galois_eq_lem_7100 b) :
    matrixLinearDef_568 ψ w = φ w := by
  rw [matrix_linear_mem_lem_856 ψ (schemes_curves_mem_of_prime_lem_6 Y b q w.2), hψ]

def matrixLinearDef_1628 (y : K) : SchemesCurvesStruct252 k K →ₗ[K] K where
  toFun w := primeDef_18 w y
  map_add' u w := by
    simp only [primeDef_18, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [primeDef_18, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem submodule_iff_lem_184 (y : K) (w : SchemesCurvesStruct252 k K) : matrixLinearDef_1628 y w = primeDef_18 w y := rfl

theorem matrix_linear_iff_of_submodule_lem_48 {J : Submodule (Y.artin_galois_eq_lem_7100 b) K} {w : SchemesCurvesStruct252 k K} :
    w ∈ submoduleSubmoduleDef_18 Y b J ↔ (∀ a ∈ Y.artin_galois_eq_lem_7100 b, w.1 a ∈ Y.artin_galois_eq_lem_7100 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.artin_galois_eq_lem_7100 b :=
  Iff.rfl

theorem matrix_linear_iff_of_submodule_lem_44 {N : Submodule (Y.artin_galois_eq_lem_7100 b) (SchemesCurvesStruct252 k K)}
    {ω : Module.Dual K (SchemesCurvesStruct252 k K)} : ω ∈ submoduleSubmoduleDef_20 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.artin_galois_eq_lem_7100 b :=
  Iff.rfl

theorem matrix_linear_mem_of_submodule_lem_14 {J : Submodule (Y.artin_galois_eq_lem_7100 b) K} {w : SchemesCurvesStruct252 k K}
    (hw : w ∈ submoduleSubmoduleDef_18 Y b J) (l : Fin (Y.M + 1)) : primeDef_18 w (Y.x l) / Y.x b ∈ Y.artin_galois_eq_lem_7100 b := by
  obtain ⟨h1, -, h3⟩ := matrix_linear_iff_of_submodule_lem_48.mp hw
  have hb := Y.x_ne b
  have key : primeDef_18 w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [primeDef_18, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (submodule_abs_mem_lem_46 Y b l)) (mul_mem (submodule_abs_mem_lem_46 Y b l) h3)

theorem sum_eq_of_submodule_lem_10 {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range f)) :
    ∃ r : Fin s → Y.artin_galois_eq_lem_7100 b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.artin_galois_eq_lem_7100 b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem matrix_linear_eq_zero_of_submodule_lem_40 {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.artin_galois_eq_lem_7100 b)
    (h0 : ∀ j, matrixLinearDef_568 ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range f)) :
    matrixLinearDef_568 ψ u = 0 := by
  obtain ⟨r, rfl⟩ := sum_eq_of_submodule_lem_10 hu
  have hm : ∀ j, (r j : K) ∈ Y.localRing b q := fun j => schemes_curves_mem_of_prime_lem_6 Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.localRing b q := fun j => schemes_curves_mem_of_prime_lem_6 Y b q (hf j)
  rw [sum_mem_lem_1680 ψ _ fun j _ => matrix_linear_mem_lem_2468 (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [matrix_linear_eq_lem_10146 ψ (hm j) (hf' j), h0 j, mul_zero]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
