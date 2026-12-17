module
public import Proofs.Derivation.DerivationMatrixDetEq
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs6660
open aux_sym_5167.AuxNs416 aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (aux_sym_5016 hG) h b

private theorem aux_lem_8610 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem sum_eq_lem_664 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, aux_sym_1508 j x * D (τ j) := by
  conv_lhs => rw [sum_eq_of_derivation_lem_34 aux_sym_2511 D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem of_derivation_lem_92 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, aux_sym_9536 g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    aux_sym_9536 (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | aux_sym_1930
  · exact l.elim0
  let E : AuxNs1828 := { K := K, τ := Fin n, y := τ, indep := hτ }
  have aux_sym_4939 : ∀ b, b ≤ G b := aux_sym_5016 hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (aux_le_lem_5421 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → aux_sym_9536 (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, aux_sym_1930⟩) (hy ⟨0, aux_sym_1930⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : aux_sym_9536 (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : aux_sym_9536 (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have h_step_1308 : ∀ i k, aux_sym_9536 (G (G g)) τ (aux_sym_1508 k (y i)) := by
    intro i k
    have aux_sym_9871 : E.AuxStruct302 (G g) (fun a => aux_sym_1508 k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change aux_sym_9536 (G g) τ (aux_sym_1508 k (τ a))
        rw [aux_sym_2511 a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (aux_sym_1508 k) (y i) aux_sym_9871 (aux_lem_8610 (aux_sym_4939 g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => aux_sym_1508 k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', sum_eq_lem_664 aux_sym_2511 (d l') (y i)]
    rfl
  have aux_sym_1515 : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have aux_sym_6395 : aux_sym_9536 (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => h_step_1308 i k
  have h_step_28212 : aux_sym_9536 (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [aux_lem_8610 (aux_sym_4939 _) h1, aux_lem_8610 (aux_sym_4939 _) h0]
    · exact h_step_1308 i k
  have hinv : aux_sym_9536 (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ aux_sym_6395 aux_sym_6395).2.2.2.1
  have aux_sym_8200 :
      aux_sym_9536 (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (aux_lem_8610 (aux_sym_4939 _) h_step_28212)).2.1
  rw [aux_sym_1515]
  exact aux_lem_8610 (aux_le_lem_5421 hG (by norm_num : 5 ≤ 6) g) aux_sym_8200

end aux_sym_5167.AuxNs416.AuxNs6660
