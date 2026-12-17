module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
import Proofs.NumberField.NumberFieldPlaceFinrankLt5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe47
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892
open AuxNs3019.AuxNs6255.AuxNs4494

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem aux_lem_8945 {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : AuxNs6188 P t y) (h_step_1237 : P.Monic) (h_step_38128 : auxDef_682 P g)
    (h_step_31056 : aux_decl_136 P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ aux_sym_96 F t y g H (f i))
    (h_step_26873 : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ aux_sym_1962 F t d ∧
        aux_sym_96 F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ aux_sym_1962 F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set aux_sym_1559 := g * g + (g + 1) ^ 2 with hDN
  set aux_sym_2733 := g * (d + aux_sym_1559 + 1) + g with h_step_16038
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with aux_sym_9176
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => aux_sym_6339 _) h_step_31056
  set n := P.natDegree with hn
  have aux_sym_1930 : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := h_step_38128.1
  have h_step_33559 : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have h_step_40752 : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have h_step_16288 : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have h_step_20113 : 0 ≤ C0 := by positivity
  choose A B hB0 h_step_29732 h_step_18310 h_step_45033 h_step_21441 hAB using fun i => (hf i).2
  choose Q R h_step_9259 h_step_11261 h_step_51560 h_step_46787 using fun i => aux_lem_11190 h_step_1237 h_step_38128 h_step_31056 (h_step_29732 i) (h_step_45033 i) hH hH
  set aux_sym_7990 : F[X] := ∏ i, B i with hBc
  have h_step_45533 : aux_sym_7990 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨h_step_20904, h_step_48550⟩ := prod_lem_77 Finset.univ B hH h_step_18310 h_step_21441
  have h_step_52447 : aux_sym_7990.natDegree ≤ g * g := h_step_20904.trans (Nat.mul_le_mul_right _ hι)
  have h_step_25695 : ∀ m, ht (aux_sym_7990.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (h_step_48550 m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans h_step_16288) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [aux_sym_9176]; ring
  set aux_sym_594 : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with h_step_1106
  have hsplit : ∀ i, aux_sym_7990 = B i * aux_sym_594 i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set h_step_16530 : ι → Fin n → F[X] := fun i j => aux_sym_594 i * (R i).coeff j with h_step_36282
  have hBf : ∀ i, aeval t aux_sym_7990 * f i = ∑ j : Fin n, aeval t (h_step_16530 i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [h_step_9259 i, eval₂_add, eval₂_mul, h_step_33559, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum aux_sym_1930 (h_step_11261 i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_step_36282, map_mul]
    ring
  have h_step_52726 : ∀ i j, (h_step_16530 i j).natDegree ≤ aux_sym_1559 := by
    intro i j
    obtain ⟨hd, -⟩ := prod_lem_77 (Finset.univ.erase i) B hH h_step_18310 h_step_21441
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (aux_sym_594 i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (h_step_51560 i j)
  have h_step_2426 : ∀ i j m, ht ((h_step_16530 i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := prod_lem_77 (Finset.univ.erase i) B hH h_step_18310 h_step_21441
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have h_step_30088 : ∀ k, ht ((aux_sym_594 i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans h_step_16288) (by linarith)
        _ = _ := by ring
    have h1 := coeff_le_of_poly_lem_47 (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) h_step_30088
      (fun k => h_step_46787 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [aux_sym_9176]; ring
  set aux_sym_9090 := d + aux_sym_1559 with h_step_47264
  let E : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let aux_sym_8306 : (((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (aux_sym_9090 + 1),
      if p.1 = j then C (v (Sum.inl p)) * (aux_sym_7990 * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * h_step_16530 i j
  let entry : Fin n → ℕ → ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (aux_sym_7990 * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (h_step_16530 i j).coeff m)
  have hcoeff : ∀ v j m, (aux_sym_8306 v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [aux_sym_8306, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have h_step_4459 : ∀ i, aeval t aux_sym_7990 * f i = ∑ j : Fin n, aeval t (h_step_16530 i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F, aeval t aux_sym_7990 * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (aux_sym_8306 v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (aux_sym_9090 + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (aux_sym_7990 * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (aux_sym_9090 + 1), aeval t aux_sym_7990 * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * h_step_16530 i j) * y ^ (j : ℕ) =
        ∑ i, aeval t aux_sym_7990 * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, h_step_4459 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [aux_sym_8306, map_add, add_mul, map_sum, Finset.sum_mul]
  set h_step_55613 := aux_sym_9090 + g * g + aux_sym_1559 + 1 with h_step_3182
  have h_step_52045 : ∀ v j, (aux_sym_8306 v j).natDegree ≤ aux_sym_9090 + g * g + aux_sym_1559 := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((h_step_52726 i j).trans ?_)
      linarith
  have h_step_1308 : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact h_step_25695 _
        · rw [aux_sym_2091]; positivity
      · rw [aux_sym_2091]; positivity
    | inr i => exact h_step_2426 i j m
  have aux_sym_5181 : ∀ v : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin h_step_55613 //
        d + aux_sym_7990.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + aux_sym_7990.natDegree < m + e * (j : ℕ) → (aux_sym_8306 v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < h_step_55613
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_step_52045 v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, h_step_50776, h_step_11078⟩ := matrix_submodule_eq_zero_lem_2
    (fun (r : {r : Fin n × Fin h_step_55613 // d + aux_sym_7990.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => h_step_1308 _ _ _)
  have h_step_11990 : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have h_step_6147 := of_poly_lem_140 hM h_step_1237
  have h_step_34361 : ∀ v : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (h_step_11990.pow _).mul (h_step_6147.pow _)
    | inr i => exact (hf i).1
  have aux_sym_8526 : ∀ v : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F, aeval t aux_sym_7990 * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then aux_sym_8306 v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then aux_sym_8306 v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + aux_sym_7990.natDegree < m + e * (j : ℕ) → (aux_sym_8306 v j).coeff m = 0) →
      ∑ c, v c • E c ∈ aux_sym_1962 F t d := by
    intro v aux_sym_6589
    refine ⟨h_step_34361 v, (poly_iff_of_aeval_sum_lem hM e d hw hinf aux_sym_7990 h_step_45533 _ _ (h_step_34361 v) (aux_sym_8526 v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact aux_sym_6589 ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) ≤ aux_sym_2733 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [h_step_16038]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have h_step_5108 : ∀ k j m, ht ((aux_sym_8306 (w k) j).coeff m) ≤
      (aux_sym_2733 : ℝ) * (C0 + aux_sym_2733.factorial * (aux_sym_2733 * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (sum_le_of_finset_lem_67 _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι)
    have h_step_12338 : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (aux_sym_8418 _ _).trans (add_le_add (h_step_1308 j m c) (h_step_11078 k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => h_step_12338 c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := aux_le_lem_4304 hcard h_step_20113 hH
  have h_step_43695 : 1 ≤ aux_sym_2733 := by rw [h_step_16038]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (aux_sym_5181 (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have h_step_30459 : ∀ i, (∑ j : Fin n, C (aux_sym_8306 (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (aux_sym_8306 (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = aux_sym_8306 (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have h_step_34892 : C0 * (1 + H) ≤ (aux_sym_2733 : ℝ) * (C0 + aux_sym_2733.factorial * (aux_sym_2733 * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ aux_sym_2733 := by exact_mod_cast h_step_43695
      have h2 : C0 ≤ (aux_sym_2733 : ℝ) * (C0 + aux_sym_2733.factorial * (aux_sym_2733 * C0 + 1) + 1) := by
        have : C0 ≤ C0 + aux_sym_2733.factorial * (aux_sym_2733 * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ aux_sym_2733.factorial * (aux_sym_2733 * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (aux_sym_8306 (w k) j) * (X : F[X][X]) ^ (j : ℕ), aux_sym_7990, h_step_45533, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (h_step_25695 m).trans h_step_34892, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases h_step_30459 i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (h_step_52045 _ _).trans ?_; linarith
    · linarith
    · rcases h_step_30459 i with h | ⟨j, h⟩
      · rw [h, coeff_zero, aux_sym_2091]; positivity
      · rw [h]; exact h_step_5108 k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨aux_sym_2105, c, hx0⟩ := h_step_26873 x hx.1
    set aux_sym_7579 := aux_sym_2105 %ₘ P with h_step_12408
    have h_step_8784 : ∀ j, n ≤ j → aux_sym_7579.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc aux_sym_7579.degree < P.degree := degree_modByMonic_lt _ h_step_1237
        _ = n := degree_eq_natDegree h_step_1237.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have h_step_37854 : aux_sym_2105.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        aux_sym_7579.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div aux_sym_2105 P]
      rw [eval₂_add, eval₂_mul, h_step_33559, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => aux_sym_7990 * aux_sym_7579.coeff j + ∑ i, C (c i) * h_step_16530 i j
    have h_step_23264 : aeval t aux_sym_7990 * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t aux_sym_7990 * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * h_step_16530 i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, h_step_4459 i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, h_step_37854, eval₂_eq_sum aux_sym_1930 h_step_8784, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have h_step_42628 : aeval t aux_sym_7990 * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [h_step_23264, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have h_step_28198 := (poly_iff_of_aeval_sum_lem hM e d hw hinf aux_sym_7990 h_step_45533 _ x hx.1 h_step_42628).mp hx.2
    have h_step_14504 : ∀ j : Fin n, ∀ m, d + aux_sym_7990.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := h_step_28198 j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have h_step_33843 : ∀ j : Fin n, (aux_sym_7579.coeff j).natDegree < aux_sym_9090 + 1 := by
      intro j
      have h_step_53112 : (M' j).natDegree ≤ d + aux_sym_7990.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h_step_14504 j m (by
          have : d + aux_sym_7990.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * h_step_16530 i j).natDegree ≤ aux_sym_1559 :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (h_step_52726 i j)
      by_cases h0 : aux_sym_7579.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : aux_sym_7990 * aux_sym_7579.coeff j = M' j - ∑ i, C (c i) * h_step_16530 i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (aux_sym_7990 * aux_sym_7579.coeff j).natDegree = aux_sym_7990.natDegree + (aux_sym_7579.coeff j).natDegree :=
        natDegree_mul h_step_45533 h0
      have h2 : (aux_sym_7990 * aux_sym_7579.coeff j).natDegree ≤ d + aux_sym_7990.natDegree + aux_sym_1559 := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact h_step_53112.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, h_step_47264]
    obtain ⟨v, h_step_46596⟩ : ∃ v : ((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (aux_sym_7579.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < aux_sym_9090 + 1 →
        ∑ k : Fin (aux_sym_9090 + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (aux_sym_9090 + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have h_step_54861 : ∀ j, aux_sym_8306 v j = M' j := by
      intro j
      simp only [aux_sym_8306, M', h_step_46596, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (aux_sym_7579.coeff j) (h_step_33843 j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h_step_17800 := (aux_sym_5181 v).mpr fun j m hm => by rw [h_step_54861]; exact h_step_14504 j m hm
    have h_step_48408 := h_step_50776 v h_step_17800
    have h_step_5731 : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, h_step_37854, eval₂_eq_sum aux_sym_1930 h_step_8784]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (h_step_33843 j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (aux_sym_7579.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [h_step_46596, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_step_46596, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (aux_sym_9090 + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L h_step_48408
    rw [← h_step_5731]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem aux_lem_14928 : auxDef_10028 := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM h_step_1237 h_step_38128 h_step_31056 _ hι hw hinf hf h_step_26873 d
  obtain ⟨s, hs, aux_sym_4595, aux_sym_2720⟩ := aux_lem_8945 hM h_step_1237 h_step_38128 h_step_31056 hι hw hinf hf h_step_26873 d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => aux_sym_6339 _) h_step_31056
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le h_step_38128.1
  obtain ⟨h1, h2, h3⟩ := aux_le_lem_5544 hGG'.1 (d := d) hg
  have aux_sym_9153 : G^[6] (g + d) ≤ G' (g + d) :=
    (aux_lem_192 hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans aux_sym_9153), fun b hb => ⟨(aux_sym_4595 b hb).1, aux_lem_21971 (aux_sym_4595 b hb).2
    (h2.trans aux_sym_9153) ?_⟩, aux_sym_2720⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h_step_54981 := h3.trans aux_sym_9153
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast h_step_54981
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end AuxNs3019.AuxNs6255
