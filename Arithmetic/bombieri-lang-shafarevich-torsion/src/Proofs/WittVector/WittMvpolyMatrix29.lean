import Proofs.WittVector.WittMvpolyMatrix4
import Proofs.WittVector.WittMatrixDetLe

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362 wittPrimeDef_11)
open aux_sym_5167.AuxNs1036.AuxNs3646

namespace AuxNs650

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem card_prod_of_witt_lem {ι : Type} [Fintype ι] (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, wittDef_17 p m K w c (f i)) :
    wittDef_17 p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact card_prod_mem_of_witt_lem hL w Finset.univ fun i _ => hf' i

theorem witt_matrix_eq_lem_2 {N : ℕ} (hL : wittPrimeDef_11) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, AuxNs1362 p K (m + 1) w c (a i k)) (hd : ∀ i, wittDef_17 p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, AuxNs1362 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have aux_sym_6395 : wittDef_17 p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := card_prod_of_witt_lem hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := witt_matrix_eq_of_det_lem hL w a h aux_sym_6395
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem aux_le_lem_68 {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end AuxNs650

open AuxNs650 in
theorem aux_lem_30368 : AuxNs650 := by
  intro hL lin aux_sym_3081 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI aux_sym_8921
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.aux_sym_9480
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_step_34073⟩ := hC.aux_sym_1605
  obtain ⟨-, -, h_step_17731⟩ := h_step_34073 f
  obtain ⟨-, aux_sym_6647, hfr, -⟩ := h_step_17731 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨aux_sym_6589, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_step_293 : wittDef_17 p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', aux_sym_6589⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, AuxNs1362 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_step_26873 : ∀ i k, AuxNs1362 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact of_witt_lem_48 hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (of_witt_lem_25 hL w (hb (i, k)) (of_witt_lem_43 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, wittDef_17 p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact of_witt_lem_6 hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (of_witt_lem_28 hL w ((hU j).2 f i) (of_witt_lem_37 hL w h_step_293 (P.σ j i)))
  have h_step_35581 : a.BlockTriangular id := fun i k hki => by
    rw [ha, aux_sym_6647 (i, k) hki, zero_mul]
  obtain ⟨M, haM, h_step_13727, hM⟩ := witt_matrix_eq_lem_2 hL w a h_step_35581 h_step_26873 hdiag
  have h_step_18722 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.aux_sym_900 z j = P.aux_sym_7565 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_7565, Matrix.mul_apply, ha]
    calc z.x l * P.aux_sym_288 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.aux_sym_288 z j l k) := by
          linear_combination (-(z.x l * P.aux_sym_288 z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.aux_sym_288 z j l k * h_step_18722 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have h_step_206 : P.aux_sym_7565 z j f = P.aux_sym_900 z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := aux_sym_3081 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.aux_sym_900 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => h_step_13727 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 aux_sym_8921)
  rw [h_step_206]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (aux_lem_8859 hL w ?_) key
  exact_mod_cast aux_le_lem_68 (s := s) (r := r) (by omega) (by omega)

end aux_sym_5167.AuxNs1036
