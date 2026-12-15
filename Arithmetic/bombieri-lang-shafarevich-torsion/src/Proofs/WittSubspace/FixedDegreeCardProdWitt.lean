import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22
import Proofs.WittSubspace.WittSubspaceNs606SubmoduleLe70

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544 IsWittPrimeMonoMemPred)
open Arithmetic2.FixedDegree.WittSubspaceNs606

namespace WittSubspaceNs110

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem card_prod_prop_of_witt_lem {ι : Type} [Fintype ι] (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, IsWittExistsPred p m K w c (f i)) :
    IsWittExistsPred p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf' i

theorem witt_matrix_eq_lem_4 {N : ℕ} (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, ArtinGaloisNs544 p K (m + 1) w c (a i k)) (hd : ∀ i, IsWittExistsPred p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, ArtinGaloisNs544 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have diff_det_eq_of_matrix_lem_6 : IsWittExistsPred p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := card_prod_prop_of_witt_lem hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := witt_matrix_card_eq_lem hL w a h diff_det_eq_of_matrix_lem_6
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem core_arithmetic_le_lem_66 {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end WittSubspaceNs110

open WittSubspaceNs110 in
theorem witt_subspace_eq_lem_3270 : WittSubspaceNs110 := by
  intro hL lin linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI IsPolyCoeffNatDegLePred6
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.matrix_linear_le_lem_2140
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_eq_hyp_5914⟩ := hC.convex_measure_eq_zero_lem_160
  obtain ⟨-, -, h_step_hyp_20038⟩ := h_eq_hyp_5914 f
  obtain ⟨-, witt_subspace_eq_zero_lem_174, hfr, -⟩ := h_step_hyp_20038 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨core_arithmetic_eq_lem_15176, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_step_hyp_380 : IsWittExistsPred p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', core_arithmetic_eq_lem_15176⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, ArtinGaloisNs544 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_mem_hyp_2074 : ∀ i k, ArtinGaloisNs544 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (witt_subspace_prop_of_witt_lem_40 hL w (hb (i, k)) (witt_subspace_prop_of_witt_lem_78 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, IsWittExistsPred p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact witt_subspace_prop_of_witt_lem_12 hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (witt_subspace_prop_of_witt_lem_46 hL w ((hU j).2 f i) (witt_subspace_prop_of_witt_lem_68 hL w h_step_hyp_380 (P.σ j i)))
  have h_eq_hyp_6180 : a.BlockTriangular id := fun i k hki => by
    rw [ha, witt_subspace_eq_zero_lem_174 (i, k) hki, zero_mul]
  obtain ⟨M, haM, h_step_hyp_15548, hM⟩ := witt_matrix_eq_lem_4 hL w a h_eq_hyp_6180 h_mem_hyp_2074 hdiag
  have h_step_hyp_21166 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixDef_68 z j = P.artin_galois_eq_lem_7100 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [WittSubspaceNs422.matrixDef_68, WittSubspaceNs422.artin_galois_eq_lem_7100, Matrix.mul_apply, ha]
    calc z.x l * P.matrixDef_10 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.matrixDef_10 z j l k) := by
          linear_combination (-(z.x l * P.matrixDef_10 z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.matrixDef_10 z j l k * h_step_hyp_21166 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have h_step_hyp_260 : P.artin_galois_eq_lem_7100 z j f = P.matrixDef_68 z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.matrixDef_68 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => h_step_hyp_15548 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 IsPolyCoeffNatDegLePred6)
  rw [h_step_hyp_260]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (submodule_le_lem_70 hL w ?_) key
  exact_mod_cast core_arithmetic_le_lem_66 (s := s) (r := r) (by omega) (by omega)

end Arithmetic2.FixedDegree
