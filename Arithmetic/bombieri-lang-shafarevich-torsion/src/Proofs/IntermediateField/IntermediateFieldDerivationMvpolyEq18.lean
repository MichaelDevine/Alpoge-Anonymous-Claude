import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly50
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace aux_sym_10004.AuxNs6173
open MvPolynomial hiding funext
open IntermediateField Matrix aux_sym_10583
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] in
theorem eq_of_mvpoly_lem_13 {P : MvPolynomial ι k} {n : ℕ} (h : P.IsHomogeneous n) : homogeneousComponent n P = P :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule n P).2 h)).trans (if_pos rfl)
omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem mvpoly_matrix_eq_lem_5 {n : ℕ} (h : aux_sym_328 (n + 1) F) (B w : Matrix ι ι (MvPolynomial ι k)) (c : k) (aux_sym_1371 : w ∈ aux_sym_1921 X)
    (hB : ∀ i j, (B i j).IsHomogeneous ((n + 1) * 2)) (e : w.map (bind₁ F) = B + c • (aux_sym_9735 F * w * (aux_sym_9735 F)ᵀ)) :
    ∃ w : Matrix ι ι (MvPolynomial ι k), (∀ i j, (w i j).IsHomogeneous 2) ∧ w ∈ aux_sym_1921 X ∧
      w.map (bind₁ F) = B + c • (aux_sym_9735 F * w * (aux_sym_9735 F)ᵀ) := by
  have aux_sym_10163 : ∀ i j, (aux_sym_9735 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  refine ⟨of fun i j => homogeneousComponent 2 (w i j), fun i j => homogeneousComponent_isHomogeneous _ _,
    ⟨fun i j => ?_, fun i j l => ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, of_apply, aux_sym_1371.1 i j, map_neg]
  · have : homogeneousComponent (1 + 2) (X i * w j l + X l * w i j) = homogeneousComponent (1 + 2) (X j * w i l) := by
      rw [aux_sym_1371.2 i j l]
    rw [map_add, aux_eq_lem_6519 (isHomogeneous_X k i), aux_eq_lem_6519 (isHomogeneous_X k l), aux_eq_lem_6519 (isHomogeneous_X k j)] at this
    exact this
  · have e1 : bind₁ F (w i j) = _ := (congrFun₂ e i j).trans (aux_sym_6188 c _ _ _ i j)
    rw [aux_sym_6188, Matrix.map_apply, of_apply, ← h.aux_decl_427, e1, map_add, eq_of_mvpoly_lem_13 (hB i j), map_smul, map_sum]
    refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (n + 1) * 2 = n + n + 2 by ring]
    exact aux_eq_lem_6519 ((aux_sym_10163 i a).mul (aux_sym_10163 j b)) _ 2
omit [IsAlgClosed k] in
theorem mvpoly_eq_of_matrix_lem_4 [Nonempty ι] (w : Matrix ι ι (MvPolynomial ι k)) (aux_sym_1808 : ∀ i j, (w i j).IsHomogeneous 2) (aux_sym_1371 : w ∈ aux_sym_1921 X) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ w = aux_sym_9138 X η := by
  have n0 : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have aux_sym_5336 : ∀ (a : ι) (u : ι → MvPolynomial ι k), ∑ i, pderiv i (X a * u i) = X a * ∑ i, pderiv i (u i) + u a := fun a u => by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine ⟨fun j => (Fintype.card ι : k)⁻¹ • ∑ i, pderiv i (w i j), fun j => (homogeneousSubmodule ι k 1).smul_mem _
    (Submodule.sum_mem _ fun i _ => (aux_sym_1808 i j).pderiv), Matrix.ext fun j l => ?_⟩
  have aux_sym_5555 : ∑ i, pderiv i (X i * w j l) = 2 * w j l + (Fintype.card ι : MvPolynomial ι k) * w j l := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X_self, mul_one, (aux_sym_1808 j l).sum_X_mul_pderiv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have aux_sym_3657 : ∑ i, pderiv i (X i * w j l) + ∑ i, pderiv i (X l * w i j) = ∑ i, pderiv i (X j * w i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_add, aux_sym_1371.2 i j l]
  rw [aux_sym_5555, aux_sym_5336 l fun i => w i j, aux_sym_5336 j fun i => w i l] at aux_sym_3657
  have aux_sym_9236 : w l j = -w j l := aux_sym_1371.1 j l
  rw [aux_eq_lem_996, mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_inv_smul_iff₀ n0, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination aux_sym_3657 - aux_sym_9236
theorem mvpoly_eq_lem_117 [Nontrivial ι] {n : ℕ} (h : aux_sym_328 (n + 1) F) (B η : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous (n + 1))
    (h1 : ∀ i, (η i).IsHomogeneous 1) (e : (aux_sym_9138 X η).map (bind₁ F) = aux_sym_9138 F (B + aux_sym_9735 F *ᵥ η)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (aux_sym_9735 F *ᵥ η) i = bind₁ F (η i) := by
  have aux_sym_10163 : ∀ i j, (aux_sym_9735 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι k, ∀ i, G i = B i + (aux_sym_9735 F *ᵥ η) i - bind₁ F (η i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ i j, F i * G j = G i * F j := fun i j => by
    have := congrFun₂ e i j
    simp only [Matrix.map_apply, aux_eq_lem_996, map_sub, map_mul, bind₁_X_right, Pi.add_apply] at this
    rw [hG, hG]
    linear_combination -this
  obtain ⟨i, j, aux_sym_9412⟩ := exists_pair_ne ι
  have c := h.aux_sym_1175 (a := X i) (b := X j) ((X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 aux_sym_9412))
  rw [bind₁_X_right, bind₁_X_right] at c
  obtain ⟨r, hr⟩ : F i ∣ G i := c.dvd_of_dvd_mul_right ⟨_, (g1 i j).symm⟩
  have aux_sym_6347 : (G i).IsHomogeneous (n + 1 + 0) := by
    have a1 : ((aux_sym_9735 F *ᵥ η) i).IsHomogeneous (n + 1) :=
      IsHomogeneous.sum Finset.univ (fun l => aux_sym_9735 F i l * η l) _ fun l _ => (aux_sym_10163 i l).mul (h1 l)
    have a2 := (h1 i).aeval F h.hom
    rw [mul_one] at a2
    rw [hG]
    exact ((hB i).add a1).sub a2
  have g2 := aux_eq_lem_6519 (h.hom i) r 0
  rw [← hr, eq_of_mvpoly_lem_13 aux_sym_6347, homogeneousComponent_zero] at g2
  have n1 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two; omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : k, r.coeff 0 = ρ * n := ⟨r.coeff 0 / n, (div_mul_cancel₀ _ n1).symm⟩
  rw [hρ] at g2
  have aux_sym_1305 : F i ≠ 0 := by
    have := h.aux_sym_82 (X_ne_zero i)
    rwa [bind₁_X_right] at this
  refine ⟨η - ρ • (X : ι → MvPolynomial ι k), fun l => (homogeneousSubmodule ι k 1).sub_mem (h1 l)
    (Submodule.smul_mem _ _ (isHomogeneous_X k l)), fun l => ?_⟩
  have aux_sym_8244 : G l = C (ρ * n) * F l := mul_left_cancel₀ aux_sym_1305 (by rw [g1 i l, g2, mul_assoc])
  rw [hG] at aux_sym_8244
  rw [mulVec_sub, mulVec_smul, eq_of_mvpoly_lem_10 h.hom]
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, bind₁_X_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_succ] at aux_sym_8244 ⊢
  linear_combination aux_sym_8244
theorem aux_sym_328.aux_decl_80 [Nontrivial ι] (h : aux_sym_328 d F) (B : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous d)
    (w : Matrix ι ι (MvPolynomial ι k)) (aux_sym_1371 : w ∈ aux_sym_1921 X) (e : w.map (bind₁ F) = aux_sym_9138 F B + (d : k)⁻¹ • (aux_sym_9735 F * w * (aux_sym_9735 F)ᵀ)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (aux_sym_9735 F *ᵥ η) i = bind₁ F (η i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := h.two; omega⟩
  obtain ⟨w, aux_sym_1808, aux_sym_1371, e⟩ := mvpoly_matrix_eq_lem_5 h _ w _ aux_sym_1371 (fun i j => by
    rw [mul_two, aux_eq_lem_996]
    exact ((h.hom i).mul (hB j)).sub ((hB i).mul (h.hom j))) e
  obtain ⟨η, h1, rfl⟩ := mvpoly_eq_of_matrix_lem_4 w aux_sym_1808 aux_sym_1371
  exact mvpoly_eq_lem_117 h B η hB h1 (e.trans (eq_of_matrix_lem_616 n.succ_ne_zero (eq_of_mvpoly_lem_10 h.hom) B η))

end
end aux_sym_10004.AuxNs6173
