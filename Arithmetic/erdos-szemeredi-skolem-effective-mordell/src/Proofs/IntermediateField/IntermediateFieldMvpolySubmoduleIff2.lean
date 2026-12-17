module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq31
public import Proofs.MvPolynomial.MvpolyAlgHomSubringLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.Order
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (E : AuxNs1828)

theorem submodule_sum_iff_lem_2 {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (subalgebraDef_35 E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ subalgebraDef_35 E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem mvpoly_aeval_iff_of_intermediate_field_lem_2 (hTR : mvpolyTraceLocalizationDef) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (subalgebraDef_35 E.y) (Set.range z))
    (h_step_45742 : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (subalgebraDef_35 E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ subalgebraDef_35 E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ subalgebraDef_35 E.y,
        (∑ k, a k * intermediateFieldTraceDef E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (sum_iff_of_submodule_lem hO).mpr ⟨a, ha, rfl⟩
  have h_step_27609 : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, aux_mem_lem_795 (ha k)⟩ : gen E.y)) (h_step_45742 k)
  have aux_sym_6778 : ∀ l, intermediateFieldTraceDef E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * intermediateFieldTraceDef E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact sum_eq_of_intermediate_field_lem E θ a _ (fun k => aux_mem_lem_795 (ha k)) fun k => mul_mem (h_step_45742 k) (h_step_45742 l)
  rw [mvpoly_aeval_iff_of_intermediate_field_lem E hTR hθ hO h_step_45742 hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (h_step_27609 l) i
    exact ⟨c, hc, by rw [← aux_sym_6778]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (sum_iff_of_submodule_lem hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : intermediateFieldTraceDef E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * intermediateFieldTraceDef E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact sum_eq_of_intermediate_field_lem E θ b _ (fun l => aux_mem_lem_795 (hb l)) fun l => mul_mem hxL (h_step_45742 l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_sym_6778, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def auxDef_7850 {g : ℕ} (t : Fin g → Fin g → E.K) (aux_sym_4684 : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * aux_sym_4684 q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem sum_eq_lem_222 {g : ℕ} (t : Fin g → Fin g → E.K) (aux_sym_4684 : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * auxDef_7850 E t aux_sym_4684 d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * aux_sym_4684 i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [auxDef_7850, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem sum_eq_lem_486 {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem submodule_aeval_iff_of_mvpoly_lem (hTR : mvpolyTraceLocalizationDef) (hG : aux_sym_8606 G) (hS : AuxNs6858 G) (hK : auxDef_277 G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.AuxStruct302 g z) (hD : aux_sym_388 g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (subalgebraDef_35 E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (subalgebraDef_35 E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, aux_sym_9536 (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (subalgebraDef_35 E.y) (Set.range j) := by
  classical
  have h_step_32240 := hS.1.1
  have hR := hS.1.2.1
  have h_step_46825 := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (sum_iff_of_submodule_lem hO).mp O.one_mem
      simp at h1
    · exact h
  have h_step_18726 := hz.2.2 ⟨0, hg⟩
  have h_step_55440 : ∀ i, aux_sym_9536 (G g) E.y (E.y i) := (h_step_32240 E g _ _ h_step_18726 h_step_18726).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.aux_sym_3857 hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, aux_sym_9536 (G^[n] g) E.y (E.y i) := fun n hn i =>
    aux_sym_10705 (h_step_55440 i) (hle 1 n hn)
  have hzs : ∀ n l, aux_sym_9536 (G^[n] g) E.y (z l) := fun n l => aux_sym_10705 (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, h_step_49323, hθs, h_step_13592, h_step_35984, h_step_25123⟩ := h_step_46825 E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), h_step_55440⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => aux_sym_6781 E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := h_step_13592.isIntegral
  have h_step_30852 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) h_step_49323
  have h_step_36190 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (subalgebraDef_35 E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (h_step_30852 x hx) hxi
  have aux_sym_3163 : ∀ k l, aux_sym_9536 (G^[7] g) E.y (intermediateFieldTraceDef E θ (z k * z l)) := fun k l => by
    have h := of_intermediate_field_poly_lem_2 E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs h_step_35984 (mul_mem (h_step_25123 k) (h_step_25123 l))
      (aux_sym_10705 (h_step_32240 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.aux_sym_266 (i := 0) le_rfl le_rfl
  have h_step_12493 : ∀ i, aux_sym_9536 (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    aeval_of_mvpoly_lem_77 hR E h_step_55440 (aux_sym_6714 (mvpoly_lem_307 hD i) h2g)
  have hd : aux_sym_9536 (G^[2] g) E.y (aeval E.y D) :=
    aeval_of_mvpoly_lem_77 hR E h_step_55440 (aux_sym_6714 hD (hle 0 1 (by norm_num)))
  have h_step_33361 : aux_sym_9536 (G^[7] g) E.y (aeval E.y D) := aux_sym_10705 hd (hle 2 7 (by norm_num))
  have h_step_21241 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have h_step_32069 : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.aux_sym_351 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.aux_sym_266 (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have h_step_7409 : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.aux_sym_351 (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.aux_sym_266 (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.aux_sym_351 h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.AuxStruct302 (G^[8] g) (auxDef_7850 E (fun k l => intermediateFieldTraceDef E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), h_step_7409, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← h_step_21241]
      exact (h_step_32240 E (G^[7] g) _ _ (aux_sym_3163 k l) (aux_sym_10705 (h_step_12493 i) (hle 2 7 (by norm_num)))).2.1
    · simp only [auxDef_7850, Sum.elim_inr]
      rw [← h_step_21241]
      split_ifs
      · exact (h_step_32240 E (G^[7] g) _ _ h_step_33361 h_step_33361).2.2.1
      · simpa using (h_step_32240 E (G^[7] g) _ _ h_step_33361 h_step_33361).2.2.2.2.2 0 (by simp)
  have hfy : E.AuxStruct302 (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, h_step_2799, aux_sym_3246⟩ := mvpoly_aeval_eq_zero_of_card_lem hK E E.y _ hfy hfv h_step_32069
  have hβ : ∀ r q, aux_sym_9536 (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := aeval_of_mvpoly_lem_77 hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, aux_sym_9536 (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := sum_lem_166 hR E (g := G^[11] g) (fun k => by
      have h' := (h_step_32240 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine aux_sym_10705 h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.aux_sym_266 le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [submodule_sum_iff_lem_2]
  constructor
  · rintro ⟨h_step_30374, h_step_3470⟩
    obtain ⟨a, ha, rfl⟩ := (sum_iff_of_submodule_lem hO).mp h_step_30374
    choose c hc hce using (mvpoly_aeval_iff_of_intermediate_field_lem_2 E hTR hθ hO h_step_25123 hD0 h_step_36190 a ha).mp h_step_3470
    obtain ⟨e, he, hae⟩ := aux_sym_3246 (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [sum_eq_lem_222]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← sum_eq_lem_486]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← sum_eq_lem_486]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ subalgebraDef_35 E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (aeval_mem_of_mvpoly_lem_3 _)
    refine ⟨(sum_iff_of_submodule_lem hO).mpr ⟨_, ha, rfl⟩, (mvpoly_aeval_iff_of_intermediate_field_lem_2 E hTR hθ hO h_step_25123 hD0 h_step_36190 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (aeval_mem_of_mvpoly_lem_3 _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * intermediateFieldTraceDef E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := h_step_2799 r (l, i)
      rw [sum_eq_lem_222] at h
      linear_combination h
    rw [sum_eq_lem_486, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end aux_sym_5167.AuxNs2876.Order
