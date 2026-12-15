module
public import Proofs.ArtinGalois.OrderToGeneralPosition
public import Proofs.PolynomialRings.OrderPolynomialRingsLt

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.Order
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (E : ArtinGaloisNs758)

theorem sum_mem_of_submodule_lem_8 {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (matrixLinearDef_1596 E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ matrixLinearDef_1596 E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem artin_galois_exists_of_mvpoly_poly_lem_68 (hTR : IsMvpolyPolyDerivIffPred6) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (matrixLinearDef_1596 E.y) (Set.range z))
    (h_mem_hyp_3538 : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (matrixLinearDef_1596 E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ matrixLinearDef_1596 E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ matrixLinearDef_1596 E.y,
        (∑ k, a k * artinGaloisDef_1578 E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (sum_mem_of_submodule_lem_12 hO).mpr ⟨a, ha, rfl⟩
  have h_mem_hyp_2126 : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, submodule_mem_lem_128 (ha k)⟩ : gen E.y)) (h_mem_hyp_3538 k)
  have matrix_linear_mem_lem_1702 : ∀ l, artinGaloisDef_1578 E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * artinGaloisDef_1578 E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact sum_eq_lem_1320 E θ a _ (fun k => submodule_mem_lem_128 (ha k)) fun k => mul_mem (h_mem_hyp_3538 k) (h_mem_hyp_3538 l)
  rw [artin_galois_exists_of_mvpoly_poly_lem E hTR hθ hO h_mem_hyp_3538 hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (h_mem_hyp_2126 l) i
    exact ⟨c, hc, by rw [← matrix_linear_mem_lem_1702]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (sum_mem_of_submodule_lem_12 hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : artinGaloisDef_1578 E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * artinGaloisDef_1578 E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact sum_eq_lem_1320 E θ b _ (fun l => submodule_mem_lem_128 (hb l)) fun l => mul_mem hxL (h_mem_hyp_3538 l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [matrix_linear_mem_lem_1702, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def artinGaloisDef_928 {g : ℕ} (t : Fin g → Fin g → E.K) (mvpoly_poly_det_exists_lem_2 : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * mvpoly_poly_det_exists_lem_2 q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem sum_eq_lem_656 {g : ℕ} (t : Fin g → Fin g → E.K) (mvpoly_poly_det_exists_lem_2 : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * artinGaloisDef_928 E t mvpoly_poly_det_exists_lem_2 d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * mvpoly_poly_det_exists_lem_2 i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [artinGaloisDef_928, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem sum_eq_lem_1416 {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem artin_galois_iff_of_mvpoly_poly_lem_42 (hTR : IsMvpolyPolyDerivIffPred6) (hG : CoreArithmeticNs3170 G) (hS : ConvexMeasureNs2232 G) (hK : IsMvpolyPolySumExistsPred2 G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.ConvexMeasureNs1988 g z) (hD : Bounded2 g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (matrixLinearDef_1596 E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (matrixLinearDef_1596 E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, AlgOfSize (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (matrixLinearDef_1596 E.y) (Set.range j) := by
  classical
  have h_mem_hyp_2498 := hS.1.1
  have hR := hS.1.2.1
  have h_eq_hyp_8170 := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (sum_mem_of_submodule_lem_12 hO).mp O.one_mem
      simp at h1
    · exact h
  have h_step_hyp_21172 := hz.2.2 ⟨0, hg⟩
  have h_mem_hyp_4320 : ∀ i, AlgOfSize (G g) E.y (E.y i) := (h_mem_hyp_2498 E g _ _ h_step_hyp_21172 h_step_hyp_21172).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.core_arithmetic_le_lem_2330 hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, AlgOfSize (G^[n] g) E.y (E.y i) := fun n hn i =>
    artin_galois_prop_lem_3028 (h_mem_hyp_4320 i) (hle 1 n hn)
  have hzs : ∀ n l, AlgOfSize (G^[n] g) E.y (z l) := fun n l => artin_galois_prop_lem_3028 (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, h_step_hyp_55702, hθs, h_step_hyp_15390, h_step_hyp_40730, h_step_hyp_28414⟩ := h_eq_hyp_8170 E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), h_mem_hyp_4320⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => artin_galois_prop_lem_1890 E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := h_step_hyp_15390.isIntegral
  have h_mem_hyp_2384 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) h_step_hyp_55702
  have h_mem_hyp_2788 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (matrixLinearDef_1596 E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (h_mem_hyp_2384 x hx) hxi
  have abs_exists_of_submodule_lem_2 : ∀ k l, AlgOfSize (G^[7] g) E.y (artinGaloisDef_1578 E θ (z k * z l)) := fun k l => by
    have h := artin_galois_prop_of_card_nat_deg_lem E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs h_step_hyp_40730 (mul_mem (h_step_hyp_28414 k) (h_step_hyp_28414 l))
      (artin_galois_prop_lem_3028 (h_mem_hyp_2498 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.log_le_lem_14 (i := 0) le_rfl le_rfl
  have h_diff_on_diff_hyp_6 : ∀ i, AlgOfSize (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    artin_galois_prop_of_mvpoly_poly_lem_342 hR E h_mem_hyp_4320 (witt_subspace_prop_of_mvpoly_poly_lem_190 (deriv_prop_of_mvpoly_poly_lem_30 hD i) h2g)
  have hd : AlgOfSize (G^[2] g) E.y (aeval E.y D) :=
    artin_galois_prop_of_mvpoly_poly_lem_342 hR E h_mem_hyp_4320 (witt_subspace_prop_of_mvpoly_poly_lem_190 hD (hle 0 1 (by norm_num)))
  have h_step_hyp_37776 : AlgOfSize (G^[7] g) E.y (aeval E.y D) := artin_galois_prop_lem_3028 hd (hle 2 7 (by norm_num))
  have h_dvd_hyp_98 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_card_hyp_100 : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.tensor_liouville_le_lem_8 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.log_le_lem_14 (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have h_step_hyp_8424 : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.tensor_liouville_le_lem_8 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.log_le_lem_14 (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.tensor_liouville_le_lem_8 h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.ConvexMeasureNs1988 (G^[8] g) (artinGaloisDef_928 E (fun k l => artinGaloisDef_1578 E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), h_step_hyp_8424, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← h_dvd_hyp_98]
      exact (h_mem_hyp_2498 E (G^[7] g) _ _ (abs_exists_of_submodule_lem_2 k l) (artin_galois_prop_lem_3028 (h_diff_on_diff_hyp_6 i) (hle 2 7 (by norm_num)))).2.1
    · simp only [artinGaloisDef_928, Sum.elim_inr]
      rw [← h_dvd_hyp_98]
      split_ifs
      · exact (h_mem_hyp_2498 E (G^[7] g) _ _ h_step_hyp_37776 h_step_hyp_37776).2.2.1
      · simpa using (h_mem_hyp_2498 E (G^[7] g) _ _ h_step_hyp_37776 h_step_hyp_37776).2.2.2.2.2 0 (by simp)
  have hfy : E.ConvexMeasureNs1988 (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, h_exists_hyp_20, core_arithmetic_eq_lem_7230⟩ := sum_mem_of_mvpoly_poly_lem_58 hK E E.y _ hfy hfv h_card_hyp_100
  have hβ : ∀ r q, AlgOfSize (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := artin_galois_prop_of_mvpoly_poly_lem_342 hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, AlgOfSize (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := card_sum_mem_lem_58 hR E (g := G^[11] g) (fun k => by
      have h' := (h_mem_hyp_2498 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine artin_galois_prop_lem_3028 h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.log_le_lem_14 le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [sum_mem_of_submodule_lem_8]
  constructor
  · rintro ⟨h_eq_hyp_5250, h_integral_hyp_2⟩
    obtain ⟨a, ha, rfl⟩ := (sum_mem_of_submodule_lem_12 hO).mp h_eq_hyp_5250
    choose c hc hce using (artin_galois_exists_of_mvpoly_poly_lem_68 E hTR hθ hO h_step_hyp_28414 hD0 h_mem_hyp_2788 a ha).mp h_integral_hyp_2
    obtain ⟨e, he, hae⟩ := core_arithmetic_eq_lem_7230 (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [sum_eq_lem_656]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← sum_eq_lem_1416]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← sum_eq_lem_1416]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ matrixLinearDef_1596 E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (artin_galois_mem_of_mvpoly_poly_lem_2 _)
    refine ⟨(sum_mem_of_submodule_lem_12 hO).mpr ⟨_, ha, rfl⟩, (artin_galois_exists_of_mvpoly_poly_lem_68 E hTR hθ hO h_step_hyp_28414 hD0 h_mem_hyp_2788 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (artin_galois_mem_of_mvpoly_poly_lem_2 _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * artinGaloisDef_1578 E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := h_exists_hyp_20 r (l, i)
      rw [sum_eq_lem_656] at h
      linear_combination h
    rw [sum_eq_lem_1416, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end Arithmetic2.ArtinGaloisNs1256.Order
