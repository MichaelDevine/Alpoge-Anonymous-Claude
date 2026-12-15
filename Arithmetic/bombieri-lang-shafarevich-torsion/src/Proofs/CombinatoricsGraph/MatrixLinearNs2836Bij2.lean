import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial Matrix CoreArithmeticNs2522

namespace CombinatoricsGraphNs984

variable {g M : ℕ}

def bijDef_2 (S : CoreArithmeticNs160 g M) : Equiv.Perm (CoreArithmeticNs3768 g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def combinatoricsGraphDef_434 (σ : Equiv.Perm (CoreArithmeticNs3768 g M)) (π : Equiv.Perm (MatrixStruct28 g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) ×
      (Fin D → Fin n × (Fin g → MatrixStruct28 g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def matrixDef_818 (S : CoreArithmeticNs160 g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → MatrixStruct28 g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def prodDef_54 (S : CoreArithmeticNs160 g M) (q : (Fin g → MatrixStruct28 g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def combinatoricsGraphDef_518 (S : CoreArithmeticNs160 g M) {n D : ℕ} (q : (Fin n → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) ×
    (Fin D → Fin n × (Fin g → MatrixStruct28 g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, prodDef_54 S (q.2 i).2

variable {S : CoreArithmeticNs160 g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (MatrixStruct28 g M)}

theorem combinatorics_graph_eq_lem_2212 (h : MatrixLinearNs2306 S Ω W κ A) (E : Fin g → CoreArithmeticNs3768 g M) :
    (of fun i j => matrixDef_900 {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => matrixDef_900 {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem prod_eq_lem_378 (h : MatrixLinearNs2306 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → MatrixStruct28 g M) :
    matrixDef_550 M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * matrixDef_550 M W (π ∘ E)) ^ 4 := by
  have hW : matrixDef_550 M W (π ∘ E) = (of fun i j => matrixDef_900 {j} M W 0 (S.map (E i).1)).det := by
    simp only [matrixDef_550, matrixDetMatrixDef_14, Function.comp_apply, hπ]
  have h_step_hyp_61992 : matrixDef_550 M Ω E = (of fun i j => matrixDef_900 {j} M Ω 0 (E i).1).det := rfl
  rw [hW, h_step_hyp_61992, combinatorics_graph_eq_lem_2212 h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => matrixDef_900 {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem sum_eq_lem_770 (h : MatrixLinearNs2306 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → MatrixStruct28 g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (mvpolyPolyMatrixDef_62 Ω q) =
      C (matrixDef_818 S κ A q) * mvpolyPolyMatrixDef_62 W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have h_eq_hyp_8270 : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (mvpolyPolyMatrixDef Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (mvpolyPolyMatrixDef W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, mvpolyPolyMatrixDef, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [mvpolyPolyMatrixDef_62]
  rw [AlgHom.map_det, h_eq_hyp_8270, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, matrixDef_818, map_mul,
    map_prod]
  ring

theorem combinatorics_graph_eq_lem_2182 (h : MatrixLinearNs2306 S Ω W κ A) (q : (Fin g → MatrixStruct28 g M) × Fin g) :
    matrixDef_818 S κ A q ^ 4 = κ ^ (4 * (g + 1)) * prodDef_54 S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [matrixDef_818, prodDef_54, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have h_dvd_hyp_98 : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h_dvd_hyp_98]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem prod_mem_lem_350 (matrixLinearDef_1242 : ∀ c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M, IsLinearMap ℂ (mvpolyPolyDef_22 W c)) (h : MatrixLinearNs2306 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → MatrixStruct28 g M) × Fin g) :
    mvpolyPolyDef_22 Ω c (∏ i ∈ t, mvpolyPolyMatrixDef_62 Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, matrixDef_818 S κ A (F i)) *
        mvpolyPolyDef_22 W (S.map c.1, S.map c.2) (∏ i ∈ t, mvpolyPolyMatrixDef_62 W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [sum_eq_lem_770 h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (matrixLinearDef_1242 _).map_smul, smul_eq_mul]
  ring

theorem combinatorics_graph_eq_lem_5518 (matrixLinearDef_1242 : ∀ c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M, IsLinearMap ℂ (mvpolyPolyDef_22 W c)) (h : MatrixLinearNs2306 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) ×
      (Fin D → Fin n × (Fin g → MatrixStruct28 g M) × Fin g)) :
    matrixDef_238 Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (combinatoricsGraphDef_518 S q * matrixDef_238 W (combinatoricsGraphDef_434 (bijDef_2 S) π n D q)) ^ 4 := by
  have hW : matrixDef_238 W (combinatoricsGraphDef_434 (bijDef_2 S) π n D q) = ∏ j, mvpolyPolyDef_22 W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, mvpolyPolyMatrixDef_62 W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, matrixDef_238, Finset.prod_congr rfl fun j _ => prod_mem_lem_350 matrixLinearDef_1242 h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, matrixDef_818 S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, prodDef_54 S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => combinatorics_graph_eq_lem_2182 h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [combinatoricsGraphDef_518, mul_pow, mul_pow, hA, hB]
  ring

end CombinatoricsGraphNs984

open CombinatoricsGraphNs984 in
theorem combinatorics_graph_eq_lem_4912 : CombinatoricsGraphNs984 := by
  intro h_eq_hyp_7568 h_step_hyp_15902 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_eq_hyp_7568 g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ h_step_hyp_61992 hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.combinatorics_graph_eq_lem_258]
    · obtain ⟨A, hA⟩ := hT Ω W κ h_step_hyp_61992 hW hG
      exact ⟨hA.null, fun E => prod_eq_lem_378 hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_eq_hyp_7568 g M hM h4 T
    refine ⟨S, combinatoricsGraphDef_434 (bijDef_2 S) π n D, combinatoricsGraphDef_518 S, fun q => ?_, fun Ω W κ h_step_hyp_61992 hW hG => ?_⟩
    · simp [combinatoricsGraphDef_518, prodDef_54, mul_pow, ← Finset.prod_pow, S.combinatorics_graph_eq_lem_258]
    · obtain ⟨A, hA⟩ := hT Ω W κ h_step_hyp_61992 hW hG
      exact ⟨hA.null, fun q => combinatorics_graph_eq_lem_5518 (fun c => (h_step_hyp_15902 g M W c hW).1) hA hπ q⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
