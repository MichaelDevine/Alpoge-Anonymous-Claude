module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Polynomial.PolyMatrixZmod
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq8
public import Proofs.Polynomial.PolyMatrixLinearMap7
public import Proofs.Matrix.MatrixFinsetSum12
public import Proofs.Polynomial.PolyMatrixDetNeZero5
public import Proofs.Polynomial.PolyMatrixSubmoduleLe4

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020
open scoped ENNReal NNReal

namespace AuxNs5681

theorem matrix_eq_lem_93 (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← AuxStruct26.Sub.aux_eq_lem_195, h1, AuxStruct26.Sub.eq_of_matrix_lem_14]

theorem finset_sum_eq_lem_86 {M : Type} [AddCommMonoid M] {aux_sym_7579 b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579)
    (f : ℕ → M) :
    ∑ i ∈ finsetDef_414 aux_sym_7579 b, f i = ∑ t ∈ Finset.range (2 * aux_sym_7579 / b), f (2 * aux_sym_7579 - t * b) := by
  unfold finsetDef_414
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * aux_sym_7579 / b * b = 2 * aux_sym_7579 := Nat.div_mul_cancel h_step_25814
  refine Finset.sum_nbij' (fun s => 2 * aux_sym_7579 / b - s) (fun t => 2 * aux_sym_7579 / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * aux_sym_7579 / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_le_lem_7611 {b t : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579) (ht : t < 2 * F.aux_sym_7579 / b) :
    t * b + b ≤ 2 * F.aux_sym_7579 ∧ 2 * F.aux_sym_7579 - t * b ∈ finsetDef_414 F.aux_sym_7579 b := by
  have hnb : 2 * F.aux_sym_7579 / b * b = 2 * F.aux_sym_7579 := Nat.div_mul_cancel h_step_25814
  have h1 : (t + 1) * b ≤ 2 * F.aux_sym_7579 / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold finsetDef_414
  refine Finset.mem_image.2 ⟨2 * F.aux_sym_7579 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem aux_le_lem_8448 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579)
    (B : ℕ → AuxNs4727 A.M) {t : ℕ} (ht : t < 2 * F.aux_sym_7579 / b) (e : ℕ) :
    (A.aux_sym_2528 ℓ ((B (2 * F.aux_sym_7579 - t * b)).b e)).map (F.matrixDef_120 b e) ≤
      (aux_decl_49 (A.pl ℓ).T (A.aux_sym_2528 ℓ ((F.auxDef_3948 b B).map (aux_sym_9362 ℚ F.AuxNs51))) (fun s => polyMatrixCoeffDef_9 F b (s * b)) t).map
        (polyMatrixCoeffDef_9 F b (t * b)) := by
  obtain ⟨hR, hi⟩ := aux_le_lem_7611 F hb h_step_25814 ht
  rw [← aux_eq_lem_13122 F (m := t * b) hR e, ← AuxStruct26.Sub.aux_eq_lem_195]
  apply AuxStruct26.Sub.aux_lem_91
  have hsub : 2 * F.aux_sym_7579 - (2 * F.aux_sym_7579 - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := aux_le_lem_2483 F hb h_step_25814 B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.aux_sym_2528 ℓ ((B (2 * F.aux_sym_7579 - t * b)).b e)).map (lift F (t * b) e) ≤
      aux_decl_49 (A.pl ℓ).T (A.aux_sym_2528 ℓ ((F.auxDef_3948 b B).map (aux_sym_9362 ℚ F.AuxNs51))) (fun s => polyMatrixCoeffDef_9 F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have aux_sym_8090 : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.aux_sym_2528 ℓ ((B (2 * F.aux_sym_7579 - t * b)).b e)).map (lift F (t * b) e)).map
        (polyMatrixCoeffDef_9 F b (s * b)) = ⊥ := by
      rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_zero_lem_1716 F aux_sym_8090 e, matrix_eq_lem_93]
    exact AuxStruct26.Sub.iff_of_matrix_lem_2.1 h0.le

theorem ennreal_sum_le_of_finset_lem_2 (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end AuxNs5681

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

open AuxNs5681 in
theorem zmod_ennreal_le_lem_2 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579) {B : ℕ → AuxNs4727 A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) :
    ENNReal.ofReal (1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) ≤
      A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (F.auxDef_3948 b B) +
        ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have h_step_51502 : A.aux_sym_2528 ℓ ((F.auxDef_3948 b B).map (aux_sym_9362 ℚ F.AuxNs51)) ∈ (A.pl ℓ).T.C _ := (A.fld_288 ℓ _).1.1
  have h_step_16121 : (A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map F.AuxNs51 ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.matrix_fld_28 F.AuxNs51 _ (A.fld_288 ℓ _).1.1
  have hBA : (A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map F.AuxNs51 ≤ A.aux_sym_2528 ℓ ((F.auxDef_3948 b B).map (aux_sym_9362 ℚ F.AuxNs51)) :=
    A.aux_sym_6195 ℓ F.AuxNs51 _
  have hsplit := finset_sum_le_of_matrix_lem (A.pl ℓ).T h_step_51502 h_step_16121 hBA (fun s => polyMatrixCoeffDef_9 F b (s * b))
    (2 * F.aux_sym_7579 / b)
  have hN2 : 1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.aux_sym_7579 / b), (B (2 * F.aux_sym_7579 - t * b)).aux_sym_332 *
        (((2 * F.aux_sym_7579 - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) := by
    unfold sumDef_67
    generalize (∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) = s
    rw [finset_sum_eq_lem_86 hb h_step_25814, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have h_step_26621 : ∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.aux_sym_7579 / b),
        ∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ (B (2 * F.aux_sym_7579 - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, finset_sum_eq_lem_86 hb h_step_25814]
  have hy : ∀ t ∈ Finset.range (2 * F.aux_sym_7579 / b),
      0 ≤ ∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ (B (2 * F.aux_sym_7579 - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (aux_sym_9833.aux_lem_29087 ℓ (hfin _) _ _)
    unfold auxDef_12490
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) ≤
        A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (F.auxDef_3948 b B) +
          ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.aux_sym_7579 / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, h_step_26621, ENNReal.ofReal_sum_of_nonneg hy]
    refine (ennreal_sum_le_of_finset_lem_2 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((aux_decl_49 (A.pl ℓ).T (A.aux_sym_2528 ℓ ((F.auxDef_3948 b B).map (aux_sym_9362 ℚ F.AuxNs51))) (fun s => polyMatrixCoeffDef_9 F b (s * b)) t).map
          (polyMatrixCoeffDef_9 F b (t * b)))
        ((aux_decl_49 (A.pl ℓ).T ((A.aux_sym_2528 ℓ (F.auxDef_3948 b B)).map F.AuxNs51) (fun s => polyMatrixCoeffDef_9 F b (s * b)) t).map
          (polyMatrixCoeffDef_9 F b (t * b))) +
        ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ (B (2 * F.aux_sym_7579 - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := aux_le_lem_7611 F hb h_step_25814 ht'
      have aux_sym_6026 : b ≤ 2 * F.aux_sym_7579 - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.zmod_ennreal_le_lem ℓ (hfin (2 * F.aux_sym_7579 - t * b)) hb aux_sym_6026 (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (AuxNs5911.aux_le_lem_5168 _ (aux_le_lem_8448 F ℓ hb h_step_25814 B ht' e)).trans
        (AuxNs5911.aux_le_lem_9646 _ (aux_le_lem_866 F ℓ hb h_step_25814 hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.aux_sym_7579 / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.aux_sym_7579 / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end AuxNs5834

end aux_sym_10207.aux_sym_4778
