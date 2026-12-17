import Proofs.General.AuxLemmas1345
import Proofs.MvPolynomial.MvpolyMatrixDet171

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
open Fintype (card)

namespace AuxNs4380

theorem aux_le_lem_22 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem aux_sym_582 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aux_le_lem_22 hG _)

theorem aux_le_lem_8874 (a g : ℕ) : g * (g + g) ≤ aux_sym_6031 a g := by
  unfold aux_sym_6031
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem aux_le_lem_9784 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h_step_256 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (aux_sym_582 h.1 8 g)
  exact (aux_le_lem_8874 a g).trans ((h.1.2 g).trans (h_step_256.trans (h.2 g)))

end AuxNs4380

open AuxNs4380 in
theorem aux_lem_31785 : AuxNs2985 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA h_step_2799
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, aux_sym_6395, h_step_26873⟩ := AuxNs3157.AuxNs210.AuxNs32.AuxNs1834.det_ne_zero_lem_26 M
  have he := AuxNs3157.AuxNs47.AuxNs653.injective_of_det_lem M aux_sym_6395
  obtain ⟨l₀, hl₀⟩ := AuxNs3157.AuxNs47.AuxNs653.exists_of_matrix_det_lem_4 M aux_sym_6395 h_step_2799
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    AuxNs3157.AuxNs47.AuxNs653.auxDef_13963 e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have aux_sym_5060 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = AuxNs3157.AuxNs47.AuxNs653.auxDef_13963 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [AuxNs3157.AuxNs47.AuxNs653.eq_of_ring_hom_lem_48]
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
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (aux_le_lem_9784 hS g)
  have h_step_51398 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, aux_sym_388 g (N i j)) →
      aux_sym_388 (G' g) N.det := fun N hN =>
    AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by simpa using hsize) (AuxNs3157.AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have aux_sym_8036 : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, AuxNs3157.AuxNs47.AuxNs653.auxDef_13963, Pi.add_apply, he.extend_apply,
          Pi.single_apply, aux_sym_8036, ↓reduceIte,
          add_zero]
      refine h_step_51398 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, AuxNs3157.AuxNs47.AuxNs653.auxDef_13963, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499 (h_step_51398 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [AuxNs3157.AuxNs47.AuxNs653.auxDef_13963, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact aux_sym_6395
  · have h := AuxNs3157.AuxNs47.AuxNs653.matrix_det_eq_zero_of_submodule_lem M he l₀ h_step_26873 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end aux_sym_4781.aux_sym_9190.aux_sym_2892
