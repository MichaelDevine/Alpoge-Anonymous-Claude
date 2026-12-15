import Proofs.ArtinGalois.PolynomialRingsNs14SubstPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp
import Proofs.MatrixLinear.PolynomialRingsNs10LinIndepSubmodulePart3

section

noncomputable section
namespace ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs14
open Arithmetic2 Arithmetic2.V _root_.AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm MatrixLinearNs1236.PolynomialRingsNs54
open Fintype (card)

namespace MatrixLinearNs214

def matrixLinearDef_1592 {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem matrix_linear_eq_lem_1412 {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (matrixLinearDef_1592 e l₀ v d l) = matrixLinearDef_1592 e l₀ (φ ∘ v) (φ d) l := by
  unfold matrixLinearDef_1592
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem sum_eq_of_inj_lem_8 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * matrixLinearDef_1592 e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold matrixLinearDef_1592
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem matrix_det_eq_zero_of_submodule_inj_lem {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (h_mem_hyp_2074 : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * matrixLinearDef_1592 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := matrixLinearDef_1592 e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have artin_galois_le_lem_3434 : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [sum_eq_of_inj_lem_8 he]
    have core_arithmetic_eq_lem_15176 : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [core_arithmetic_eq_lem_15176]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ artin_galois_le_lem_3434 i
  exact hle (h_mem_hyp_2074 m)

theorem inj_prop_of_matrix_det_lem_2 {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' h_le_hyp_916
  by_contra coeff_ne_zero_of_val_lem
  exact h (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun i => by simp [h_le_hyp_916])

theorem matrix_linear_exists_of_matrix_det_lem_12 {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (h_exists_hyp_20 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := h_exists_hyp_20
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have he := inj_prop_of_matrix_det_lem_2 M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (core_arithmetic_eq_lem_7230 l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := core_arithmetic_eq_lem_7230 l
    exact congrFun hz k)

theorem abs_le_lem_204 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : g * (g + g) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases g with _ | g
  · simp
  · calc (g + 1) * (g + 1 + (g + 1)) ≤ (g + 1 + 2) * ((g + 1 + 2) * (g + 1 + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (g + 1 + 2) ^ 3 := by ring
      _ ≤ (g + 1 + 2) ^ (g + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end MatrixLinearNs214

open MatrixLinearNs214 in
theorem matrix_linear_eq_lem_7794 : MatrixLinearNs214 := by
  intro G G' hL hQ g F π μ ι _ _ _ _ p A hι hA h_exists_hyp_20
  classical
  set M : μ → ι → F := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := PolynomialRingsNs54.PolynomialRingsNs10.MatrixLinearNs724.matrix_det_ne_zero_lem_44 M
  have he := inj_prop_of_matrix_det_lem_2 M diff_det_eq_of_matrix_lem_6
  obtain ⟨l₀, hl₀⟩ := matrix_linear_exists_of_matrix_det_lem_12 M diff_det_eq_of_matrix_lem_6 h_exists_hyp_20
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    matrixLinearDef_1592 e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* F := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] F).toRingHom
  have mvpoly_poly_coeff_eq_lem_106 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = matrixLinearDef_1592 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [matrix_linear_eq_lem_1412]
    congr 1
    · funext k
      simp only [Function.comp_apply, mvpoly_poly_coeff_eq_lem_106]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, mvpoly_poly_coeff_eq_lem_106]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (abs_le_lem_204 hL.1 g)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ l, Bounded2 (G g) (Q l) := by
    intro l
    have h_step_hyp_58096 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded2 g (N i j)) →
        Bounded2 (G g) N.det := fun N hN =>
      PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by simpa using hsize) (PolynomialRingsNs54.CombinatoricsGraphNs518.det_card_prop_of_mvpoly_poly_lem_8 N hN)
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have coeff_ne_zero_of_val_lem : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, matrixLinearDef_1592, Pi.add_apply, he.extend_apply, Pi.single_apply, coeff_ne_zero_of_val_lem, ↓reduceIte,
          add_zero]
      refine h_step_hyp_58096 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, matrixLinearDef_1592, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20 (h_step_hyp_58096 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _
  refine ⟨fun l => φ (Q l), ?_, fun l => ?_, fun m => ?_⟩
  · intro h0
    have h := congrFun h0 l₀
    rw [heval] at h
    simp only [matrixLinearDef_1592, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, neg_eq_zero] at h
    exact diff_det_eq_of_matrix_lem_6 h
  · have hq : QuotOfSize (G g) p (φ (Q l)) :=
      ⟨Q l, 1, supp_coeff_le_of_mvpoly_poly_lem_80 l, by simpa using PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := π) (g := G g) (m := 1)
                                                           (by simpa using Nat.one_le_two_pow),
        by simp, by simp [φ]⟩
    have h1 := hQ (G g) F π p _ hq
    have hpos : 0 ≤ 1 + ∑ k, ht (p k) := by
      have : ∀ k, 0 ≤ ht (p k) := fun k =>
          div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k]
    have h_step_hyp_40434 : G (G g) ≤ G' g := by
      have h3 := PolynomialRingsNs54.PolynomialRingsNs10.MatrixLinearNs724.abelian_heights_le_lem_756 hL.1 g
      have hmono : G (G g) ≤ G (G (G g)) := hL.1.1 (PolynomialRingsNs54.PolynomialRingsNs10.MatrixLinearNs724.abelian_heights_le_lem_8 hL.1 _)
      exact (hmono.trans h3).trans (hL.2 g)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact_mod_cast h_step_hyp_40434
  · have h := matrix_det_eq_zero_of_submodule_inj_lem M he l₀ h_mem_hyp_2074 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs14
