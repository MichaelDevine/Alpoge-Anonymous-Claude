module
public import Proofs.ArtinGalois.OrderSpanSumMemSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.Order
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (E : ArtinGaloisNs758) {G : ℕ → ℕ}

def matrixLinearDef_590 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem sum_eq_lem_1854 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * matrixLinearDef_590 E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [matrixLinearDef_590, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem submodule_mem_lem_218 {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ matrixLinearDef_1596 E.y)
    (hw : w ∈ Submodule.span (matrixLinearDef_1596 E.y) (Set.range j)) : e * w ∈ Submodule.span (matrixLinearDef_1596 E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : matrixLinearDef_1596 E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem matrix_linear_prop_of_submodule_card_lem_2 (hG : CoreArithmeticNs3170 G) (hS : ConvexMeasureNs2232 G) (hK : IsMvpolyPolySumExistsPred2 G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (matrixLinearDef_1596 E.y) (Set.range z)) (core_arithmetic_exists_lem_828 : d ≠ 0)
    (matrix_eq_zero_lem_168 : ∀ x, x ∈ J ↔ x ∈ Submodule.span (matrixLinearDef_1596 E.y) (Set.range j)) (h_le_hyp_3272 : d ∈ J) (h_mem_hyp_1868 : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, AlgOfSize s E.y (z k))
    (hjs : ∀ i, AlgOfSize s E.y (j i)) (hds : AlgOfSize s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, AlgOfSize (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (matrixLinearDef_1596 E.y) (Set.range z') : Set E.K) = convexMeasureDef_76 J := by
  classical
  have h_mem_hyp_2498 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.core_arithmetic_le_lem_2330 hik le_rfl
  have h_mem_hyp_4320 : ∀ i, AlgOfSize (G s) E.y (E.y i) := (h_mem_hyp_2498 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, AlgOfSize (G^[n] s) E.y (E.y i) := fun n hn i =>
    artin_galois_prop_lem_3028 (h_mem_hyp_4320 i) (hle 1 n hn)
  have hfv : E.ConvexMeasureNs1988 (G^[3] s) (matrixLinearDef_590 E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.tensor_liouville_le_lem_8 (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.log_le_lem_14 (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.tensor_liouville_le_lem_8 h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact artin_galois_prop_lem_3028 (h_mem_hyp_2498 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [matrixLinearDef_590, Sum.elim_inr]
        split_ifs
        · have hnd : AlgOfSize (G s) E.y (-d) := (h_mem_hyp_2498 E s _ _ hds hds).2.2.1
          have h := (h_mem_hyp_2498 E (G s) _ _ hnd (artin_galois_prop_lem_3028 (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact artin_galois_prop_lem_3028 h (hle 2 3 (by norm_num))
        · simpa using artin_galois_prop_lem_3028 ((h_mem_hyp_2498 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.tensor_liouville_le_lem_8 (i := 0) hms hms
    exact (hG.log_le_lem_14 (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.ConvexMeasureNs1988 (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, h_exists_hyp_20, core_arithmetic_eq_lem_7230⟩ := sum_mem_of_mvpoly_poly_lem_58 hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := h_exists_hyp_20 r i
    rw [sum_eq_lem_1854] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_828, one_mul]
  have hz' : ∀ r, AlgOfSize (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, AlgOfSize (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      artin_galois_prop_of_mvpoly_poly_lem_342 hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := card_sum_mem_lem_58 hR E (g := G^[6] s) (fun k =>
      (h_mem_hyp_2498 E (G^[5] s) _ _ (hβ (Sum.inl k)) (artin_galois_prop_lem_3028 (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have h_dvd_hyp_98 : AlgOfSize (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine artin_galois_prop_lem_3028 hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.log_le_lem_14 le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (h_mem_hyp_2498 E (G^[8] s) _ _ (artin_galois_prop_lem_3028 hds (hle 0 8 (by norm_num))) h_dvd_hyp_98).2.2.2.1
    exact (h_mem_hyp_2498 E (G^[9] s) _ _ hinv (artin_galois_prop_lem_3028 h_dvd_hyp_98 (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, convexMeasureDef_76, Set.mem_ofPred_eq]
  rw [sum_mem_of_submodule_lem_8]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (sum_mem_of_submodule_lem_8 E j).mp ((matrix_eq_zero_lem_168 x).mp hx)
    rw [matrix_eq_zero_lem_168, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine submodule_mem_lem_218 E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine submodule_mem_lem_218 E (hc i) ?_
    rw [hrel]
    exact (sum_mem_of_submodule_lem_8 E j).mpr ⟨_, fun n => artin_galois_mem_of_mvpoly_poly_lem_2 _, rfl⟩
  · intro core_arithmetic_eq_lem_15176
    obtain ⟨a, ha, hva⟩ := (sum_mem_of_submodule_lem_12 hO).mp (h_mem_hyp_1868 _ (core_arithmetic_eq_lem_15176 d h_le_hyp_3272))
    have h_mem_hyp_632 : ∀ i, j i ∈ J := fun i => (matrix_eq_zero_lem_168 _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he h_eq_hyp_7886 using fun i => (sum_mem_of_submodule_lem_8 E j).mp ((matrix_eq_zero_lem_168 _).mp (core_arithmetic_eq_lem_15176 (j i) (h_mem_hyp_632 i)))
    obtain ⟨f, hf, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := core_arithmetic_eq_lem_7230 (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [sum_eq_lem_1854]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← h_eq_hyp_7886 i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := polynomial_rings_eq_of_mvpoly_poly_lem_1140 (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact sum_eq_lem_1416 E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end Arithmetic2.ArtinGaloisNs1256.Order
