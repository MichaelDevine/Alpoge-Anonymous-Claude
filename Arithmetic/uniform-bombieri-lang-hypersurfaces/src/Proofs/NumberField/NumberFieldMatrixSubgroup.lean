module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

private def matrixZmodDef_16 (p : ℕ) : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma matrix_zmod_lem_3 (p n : ℕ) :
    ((matrixZmodDef_16 p ^ n : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![1, (n : ZMod p); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixZmodDef_16, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma zmod_card_of_prime_lem (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card SL(2, ZMod p) := by
  have h1 : matrixZmodDef_16 p ^ p = 1 := by
    ext i j
    rw [matrix_zmod_lem_3]
    fin_cases i <;> fin_cases j <;> simp
  have h2 : matrixZmodDef_16 p ≠ 1 := by
    intro h
    have aux_sym_3145 := congrArg (fun g : SL(2, ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
    simp [matrixZmodDef_16] at aux_sym_3145
  have hdvd := orderOf_dvd_natCard (matrixZmodDef_16 p)
  rwa [orderOf_eq_prime h1 h2] at hdvd

private lemma aux_eq_lem_12345 {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0] = u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(u 1)⁻¹; u 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![u 0, 0; u 1, (u 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matrix_zmod_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {v w : Fin 2 → ZMod p}
    (aux_sym_6589 : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = w := by
  obtain ⟨a, ha⟩ := aux_eq_lem_12345 v aux_sym_6589
  obtain ⟨b, hb⟩ := aux_eq_lem_12345 w hw
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right b a, hb]

private lemma eq_of_matrix_zmod_lem_94 {p : ℕ} [Fact p.Prime] (x : SL(2, ZMod p))
    (hx : ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      ∃ c : ZMod p, (x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = c • w) :
    x * x = 1 := by
  obtain ⟨c₁, h₁⟩ := hx ![1, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨c₂, h₂⟩ := hx ![0, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨c₃, h₃⟩ := hx ![1, 1] (fun h => by simpa using congrFun h 0)
  have aux_sym_10327 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₁ 1
  have h_step_39727 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₂ 0
  have a₀ := congrFun h₃ 0
  have a₁ := congrFun h₃ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, aux_sym_10327, h_step_39727] at a₀ a₁
  have hd : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
    rw [a₀, a₁]
  have aux_sym_6395 := x.det_coe
  rw [Matrix.det_fin_two, h_step_39727, aux_sym_10327] at aux_sym_6395
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_step_39727, aux_sym_10327]
    linear_combination aux_sym_6395 + (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_step_39727]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, aux_sym_10327]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_step_39727, aux_sym_10327]
    linear_combination aux_sym_6395 - (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * hd

theorem zmod_mem_of_matrix_subgroup_lem (hT : matrixSubgroupZmodDef_6) {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (H : Subgroup (GL (Fin 2) (ZMod p)))
    (h : H.relIndex (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p) :
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ H := by
  have hpp : p.Prime := Fact.out
  set K : Subgroup SL(2, ZMod p) := H.comap Matrix.SpecialLinearGroup.toGL with hK
  have h_step_15994 : K.index < p := by rw [hK, Subgroup.index_comap]; exact h
  have h_step_9493 : K.normalCore.index ∣ Nat.factorial K.index := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  have h_step_13302 : p ∣ Nat.card K.normalCore := by
    have h_step_7780 := zmod_card_of_prime_lem p
    rw [← K.normalCore.card_mul_index] at h_step_7780
    rcases (Nat.Prime.dvd_mul hpp).1 h_step_7780 with h1 | h1
    · exact h1
    · exact absurd ((Nat.Prime.dvd_factorial hpp).1 (h1.trans h_step_9493)) (not_le.2 h_step_15994)
  have h_step_7780 : p ∣ Nat.card (K.normalCore.map Matrix.SpecialLinearGroup.toGL) := by
    rwa [Subgroup.card_map_of_injective Matrix.SpecialLinearGroup.toGL_injective]
  rcases hT p _ h_step_7780 with ⟨v, aux_sym_6589, hfix⟩ | aux_sym_3246
  · exfalso
    have hsq : ∀ x ∈ K.normalCore, x * x = 1 := by
      intro x hx
      refine eq_of_matrix_zmod_lem_94 x fun w hw => ?_
      obtain ⟨g, hg⟩ := matrix_zmod_eq_of_prime_lem_4 aux_sym_6589 hw
      have hy : g⁻¹ * x * g ∈ K.normalCore := by
        simpa using K.normalCore_normal.conj_mem x hx g⁻¹
      obtain ⟨c, hc⟩ := hfix _ (Subgroup.mem_map_of_mem _ hy)
      refine ⟨c, ?_⟩
      have hc' := congrArg (fun u => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u) hc
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mulVec_mulVec,
        Matrix.mulVec_smul, ← Matrix.SpecialLinearGroup.coe_mul] at hc'
      rw [show g * (g⁻¹ * x * g) = x * g by group, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, hg] at hc'
      exact hc'
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h_step_13302
    have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      rw [pow_two]
      exact hsq x x.2))
    rw [hx] at h2
    have := Nat.le_of_dvd two_pos h2
    omega
  · intro g
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.1 (aux_sym_3246 g)
    rw [← Matrix.SpecialLinearGroup.toGL_injective hyg]
    exact K.normalCore_le hy

end AuxNs3019.AuxNs273
