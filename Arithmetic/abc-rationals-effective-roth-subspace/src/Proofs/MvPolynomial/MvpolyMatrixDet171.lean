import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly140
import Proofs.MvPolynomial.MvpolyPolyMatrix146
import Proofs.MvPolynomial.MvpolyMatrixDetEq55

section

noncomputable section
namespace aux_sym_4781.AuxNs3157.AuxNs47
open aux_sym_5167 aux_sym_5167.V _root_.aux_sym_4157 MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3157.AuxNs210
open Fintype (card)

namespace AuxNs653

def auxDef_13963 {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem eq_of_ring_hom_lem_48 {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (auxDef_13963 e l₀ v d l) = auxDef_13963 e l₀ (φ ∘ v) (φ d) l := by
  unfold auxDef_13963
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem sum_eq_lem_398 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * auxDef_13963 e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold auxDef_13963
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem matrix_det_eq_zero_of_submodule_lem {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (h_step_26873 : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * auxDef_13963 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := auxDef_13963 e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have aux_sym_10077 : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [sum_eq_lem_398 he]
    have aux_sym_6589 : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [aux_sym_6589]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ aux_sym_10077 i
  exact hle (h_step_26873 m)

theorem injective_of_det_lem {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' h_step_3248
  by_contra aux_sym_8036
  exact h (Matrix.det_zero_of_column_eq aux_sym_8036 fun i => by simp [h_step_3248])

theorem exists_of_matrix_det_lem_4 {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (h_step_2799 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := h_step_2799
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have he := injective_of_det_lem M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (aux_sym_3246 l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := aux_sym_3246 l
    exact congrFun hz k)

theorem aux_le_lem_802 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : g * (g + g) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases g with _ | g
  · simp
  · calc (g + 1) * (g + 1 + (g + 1)) ≤ (g + 1 + 2) * ((g + 1 + 2) * (g + 1 + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (g + 1 + 2) ^ 3 := by ring
      _ ≤ (g + 1 + 2) ^ (g + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end AuxNs653

open AuxNs653 in
theorem aux_lem_18352 : AuxNs653 := by
  intro G G' hL hQ g F π μ ι _ _ _ _ p A hι hA h_step_2799
  classical
  set M : μ → ι → F := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, aux_sym_6395, h_step_26873⟩ := AuxNs210.AuxNs32.AuxNs1834.det_ne_zero_lem_26 M
  have he := injective_of_det_lem M aux_sym_6395
  obtain ⟨l₀, hl₀⟩ := exists_of_matrix_det_lem_4 M aux_sym_6395 h_step_2799
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    auxDef_13963 e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* F := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] F).toRingHom
  have aux_sym_5060 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = auxDef_13963 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [eq_of_ring_hom_lem_48]
    congr 1
    · funext k
      simp only [Function.comp_apply, aux_sym_5060]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, aux_sym_5060]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (aux_le_lem_802 hL.1 g)
  have aux_sym_7917 : ∀ l, aux_sym_388 (G g) (Q l) := by
    intro l
    have h_step_51398 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, aux_sym_388 g (N i j)) →
        aux_sym_388 (G g) N.det := fun N hN =>
      AuxNs210.AuxNs3435.aux_sym_6714 (by simpa using hsize) (AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 N hN)
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have aux_sym_8036 : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, auxDef_13963, Pi.add_apply, he.extend_apply, Pi.single_apply, aux_sym_8036, ↓reduceIte,
          add_zero]
      refine h_step_51398 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, auxDef_13963, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact AuxNs210.AuxNs3435.aux_lem_16499 (h_step_51398 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact AuxNs210.AuxNs3435.mvpoly_lem_83 _
  refine ⟨fun l => φ (Q l), ?_, fun l => ?_, fun m => ?_⟩
  · intro h0
    have h := congrFun h0 l₀
    rw [heval] at h
    simp only [auxDef_13963, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, neg_eq_zero] at h
    exact aux_sym_6395 h
  · have hq : AuxNs6360 (G g) p (φ (Q l)) :=
      ⟨Q l, 1, aux_sym_7917 l, by simpa using AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := π) (g := G g) (m := 1)
                                    (by simpa using Nat.one_le_two_pow),
        by simp, by simp [φ]⟩
    have h1 := hQ (G g) F π p _ hq
    have hpos : 0 ≤ 1 + ∑ k, ht (p k) := by
      have : ∀ k, 0 ≤ ht (p k) := fun k =>
          div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k]
    have h_step_35702 : G (G g) ≤ G' g := by
      have h3 := AuxNs210.AuxNs32.AuxNs1834.aux_le_lem_6886 hL.1 g
      have hmono : G (G g) ≤ G (G (G g)) := hL.1.1 (AuxNs210.AuxNs32.AuxNs1834.aux_le_lem_22 hL.1 _)
      exact (hmono.trans h3).trans (hL.2 g)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact_mod_cast h_step_35702
  · have h := matrix_det_eq_zero_of_submodule_lem M he l₀ h_step_26873 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end aux_sym_4781.AuxNs3157.AuxNs47
