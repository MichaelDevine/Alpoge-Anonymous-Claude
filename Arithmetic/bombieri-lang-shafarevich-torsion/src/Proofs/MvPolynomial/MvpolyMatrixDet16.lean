import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial Matrix AuxNs4304

namespace AuxNs6288

variable {g M : ℕ}

def auxDef_693 (S : AuxNs312 g M) : Equiv.Perm (aux_sym_10374 g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def auxDef_8632 (σ : Equiv.Perm (aux_sym_10374 g M)) (π : Equiv.Perm (auxDef_3815 g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → aux_sym_10374 g M × aux_sym_10374 g M) ×
      (Fin D → Fin n × (Fin g → auxDef_3815 g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def matrixDetComplexDef_62 (S : AuxNs312 g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → auxDef_3815 g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def complexFinsetProdDef_3 (S : AuxNs312 g M) (q : (Fin g → auxDef_3815 g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def complexProdDef_19 (S : AuxNs312 g M) {n D : ℕ} (q : (Fin n → aux_sym_10374 g M × aux_sym_10374 g M) ×
    (Fin D → Fin n × (Fin g → auxDef_3815 g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, complexFinsetProdDef_3 S (q.2 i).2

variable {S : AuxNs312 g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (auxDef_3815 g M)}

theorem aux_lem_12150 (h : AuxNs5572 S Ω W κ A) (E : Fin g → aux_sym_10374 g M) :
    (of fun i j => matrixComplexMultisetDef_6 {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => matrixComplexMultisetDef_6 {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem prod_lem_81 (h : AuxNs5572 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → auxDef_3815 g M) :
    matrixComplexDef_119 M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * matrixComplexDef_119 M W (π ∘ E)) ^ 4 := by
  have hW : matrixComplexDef_119 M W (π ∘ E) = (of fun i j => matrixComplexMultisetDef_6 {j} M W 0 (S.map (E i).1)).det := by
    simp only [matrixComplexDef_119, matrixDetComplexDef_47, Function.comp_apply, hπ]
  have h_step_54887 : matrixComplexDef_119 M Ω E = (of fun i j => matrixComplexMultisetDef_6 {j} M Ω 0 (E i).1).det := rfl
  rw [hW, h_step_54887, aux_lem_12150 h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => matrixComplexMultisetDef_6 {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem aeval_sum_lem_4 (h : AuxNs5572 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → auxDef_3815 g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (mvpolyMatrixDetDef_12 Ω q) =
      C (matrixDetComplexDef_62 S κ A q) * mvpolyMatrixDetDef_12 W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have h_step_47478 : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (matrixComplexDef Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (matrixComplexDef W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, matrixComplexDef, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [mvpolyMatrixDetDef_12]
  rw [AlgHom.map_det, h_step_47478, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, matrixDetComplexDef_62, map_mul,
    map_prod]
  ring

theorem aux_eq_lem_5978 (h : AuxNs5572 S Ω W κ A) (q : (Fin g → auxDef_3815 g M) × Fin g) :
    matrixDetComplexDef_62 S κ A q ^ 4 = κ ^ (4 * (g + 1)) * complexFinsetProdDef_3 S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [matrixDetComplexDef_62, complexFinsetProdDef_3, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have h_step_21241 : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h_step_21241]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem prod_mem_of_complex_finset_lem_15 (aux_sym_8385 : ∀ c : aux_sym_10374 g M × aux_sym_10374 g M, IsLinearMap ℂ (mvpolyMatrixComplexDef W c)) (h : AuxNs5572 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : aux_sym_10374 g M × aux_sym_10374 g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → auxDef_3815 g M) × Fin g) :
    mvpolyMatrixComplexDef Ω c (∏ i ∈ t, mvpolyMatrixDetDef_12 Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, matrixDetComplexDef_62 S κ A (F i)) *
        mvpolyMatrixComplexDef W (S.map c.1, S.map c.2) (∏ i ∈ t, mvpolyMatrixDetDef_12 W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [aeval_sum_lem_4 h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (aux_sym_8385 _).map_smul, smul_eq_mul]
  ring

theorem eq_of_complex_lem_975 (aux_sym_8385 : ∀ c : aux_sym_10374 g M × aux_sym_10374 g M, IsLinearMap ℂ (mvpolyMatrixComplexDef W c)) (h : AuxNs5572 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → aux_sym_10374 g M × aux_sym_10374 g M) ×
      (Fin D → Fin n × (Fin g → auxDef_3815 g M) × Fin g)) :
    matrixComplexProdDef Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (complexProdDef_19 S q * matrixComplexProdDef W (auxDef_8632 (auxDef_693 S) π n D q)) ^ 4 := by
  have hW : matrixComplexProdDef W (auxDef_8632 (auxDef_693 S) π n D q) = ∏ j, mvpolyMatrixComplexDef W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, mvpolyMatrixDetDef_12 W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, matrixComplexProdDef, Finset.prod_congr rfl fun j _ => prod_mem_of_complex_finset_lem_15 aux_sym_8385 h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, matrixDetComplexDef_62 S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, complexFinsetProdDef_3 S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => aux_eq_lem_5978 h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [complexProdDef_19, mul_pow, mul_pow, hA, hB]
  ring

end AuxNs6288

open AuxNs6288 in
theorem aux_lem_26178 : AuxNs6288 := by
  intro h_step_43374 h_step_14023 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_step_43374 g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ h_step_54887 hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.aux_sym_757]
    · obtain ⟨A, hA⟩ := hT Ω W κ h_step_54887 hW hG
      exact ⟨hA.null, fun E => prod_lem_81 hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_step_43374 g M hM h4 T
    refine ⟨S, auxDef_8632 (auxDef_693 S) π n D, complexProdDef_19 S, fun q => ?_, fun Ω W κ h_step_54887 hW hG => ?_⟩
    · simp [complexProdDef_19, complexFinsetProdDef_3, mul_pow, ← Finset.prod_pow, S.aux_sym_757]
    · obtain ⟨A, hA⟩ := hT Ω W κ h_step_54887 hW hG
      exact ⟨hA.null, fun q => eq_of_complex_lem_975 (fun c => (h_step_14023 g M W c hW).1) hA hπ q⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656
