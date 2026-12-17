module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe19
public import Proofs.Polynomial.PolyComplexNormLe4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace65
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPlace65

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain aux_sym_4157
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem aux_le_lem_7782 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (h_step_25156 : n * D ≤ B) : auxDef_4155 m n D B ≤ G^[i + 25] b := by
  unfold auxDef_4155
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.aux_le_lem_105 hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.aux_sym_32 (hG.aux_le_lem_55 hn) hn1
  have hc : ⌈normFinsetCoeffDef B⌉₊ + 1 ≤ G^[i + 11] b := hG.aux_le_lem_105 (hG.aux_le_lem_28 (aux_le_lem_575 hG hB))
  have h3 : (m + 1) * (⌈normFinsetCoeffDef B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.aux_sym_351 (hG.aux_sym_351 (hG.up (hG.aux_le_lem_105 hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.aux_sym_351 hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_sym_351 hsq (hG.aux_sym_1341 hn)) (hG.up (hG.aux_le_lem_105 (h_step_25156.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.aux_sym_32 h4 (hG.up hn1 (by omega))
  exact hG.up (hG.aux_sym_351 (hG.up h2 (by omega)) (hG.aux_sym_351 h3 (hG.up h5 (by omega)))) (by omega)

theorem AuxNs6782.norm_log_le_of_number_field_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : AuxNs6782 F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (h_step_25156 : n * D ≤ B) (hE : S.SubmoduleStruct E k n D)
    (hu : LinearIndependent F u) (h_step_26873 : Submodule.span F (Set.range u) = E)
    (aux_sym_6778 : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (auxDef_6454 F J).size
      (((S.frame c).polyTraceDef (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ AuxNs6812 E (S.aux_decl_422 E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have h_step_36039 : ∀ a, u a ∈ E := fun a => h_step_26873 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (auxDef_6454 F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).auxDef_6991 k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.matrix_sum_le_of_number_field_lem hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (h_step_36039 a)) (aux_sym_6778 c)
  choose γ I P hγ hP hx using hex
  have aux_sym_5406 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have aux_sym_6647 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).polyTraceDef ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_step_36039 a)).pow (j + 1)).poly_le_lem_68).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have h_step_33525 : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.card_le_lem_177 (hG.up hΦ (by omega)) (hG.card_le_lem_177 (hG.up (hG.card_le_lem_283 hm) (by omega))
      (hG.card_le_lem_177 (hG.up (hG.card_le_lem_283 hn) (by omega)) (hG.card_le_lem_283 (hG.aux_le_lem_105 (h_step_25156.trans hB)))))
  have h_step_27056 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.card_le_lem_177 (hG.up hΦ (by omega)) (hG.card_le_lem_177 (hG.card_le_lem_283 hm) (hG.card_le_lem_283 hm))) (by omega)
  obtain ⟨N₁, hN₁, h_step_48964, hval₁, h_step_47598⟩ := place_log_le_of_finrank_lem (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).polyTraceDef ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) h_step_33525 fun q => by
    have := aux_sym_6778 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [aux_sym_5406] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, h_step_34759, hval₂, h_step_40332⟩ := place_log_le_of_finrank_lem (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) h_step_27056 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨auxDef_4155 m n D B * N₁ ^ (n + 1) * N₂, ?_, norm_of_place_matrix_lem h_step_25156 hE hu h_step_26873 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => h_step_40332 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.aux_sym_266 (hG.aux_sym_266 le_rfl (hG.up (hG.aux_sym_351 (hG.up (hG.aux_le_lem_105 hn) (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < auxDef_4155 m n D B := by
      exact_mod_cast (show 0 < auxDef_4155 m n D B by unfold auxDef_4155; positivity)
    have aux_sym_9274 : Real.log (auxDef_4155 m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast aux_le_lem_7782 hG hm hn hB h_step_25156)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left h_step_48964 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add aux_sym_9274 h1) h_step_34759
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [aux_sym_6647 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact h_step_47598 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [aux_sym_6647 c a j i hj (by omega), map_zero]; positivity

end aux_sym_5167.aux_sym_3096
