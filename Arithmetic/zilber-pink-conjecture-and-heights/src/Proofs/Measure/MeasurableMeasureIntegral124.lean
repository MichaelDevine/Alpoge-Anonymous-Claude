module
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasureIntegralZmod17
public import Proofs.Measure.MeasurableMeasureIntegrable158

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

theorem aux_sym_460 (ha : AuxNs5949 n a) : AuxStruct273 (zmodPrimeNnrealDef_6 S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.aux_lem_5543 hE).2 _ (aux_lem_22933 S ha)).1⟩
  rw [finset_eq_lem_57, finset_eq_lem_57, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun m hm => (S.aux_sym_10068 (aux_lem_1938 ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem aux_sym_6999 (ha : AuxNs5949 n a) : Cone (S.aux_sym_1281 n E) (zmodPrimeNnrealDef_6 S n a E) := by
  exact aux_lem_22933 S ha

theorem aux_eq_lem_14879 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hE : AuxNs2909 E) :
    zmodPrimeNnrealDef_6 S n (a + b) E = zmodPrimeNnrealDef_6 S n a E ⊞₂ zmodPrimeNnrealDef_6 S n b E := by
  have hK := (S.aux_lem_5543 hE).1
  rw [finset_eq_lem_57, finset_eq_lem_57, finset_eq_lem_57, ← hK.aux_sym_8544 (fun m hm => aux_lem_30353 S ha (Finset.mem_range.1 hm))
    (fun m hm => aux_lem_30353 S hb (Finset.mem_range.1 hm))]
  refine aux_eq_lem_11186 fun m hm => ?_
  rw [aux_eq_lem_3872 ha hb m]
  exact S.aux_eq_lem_12250 (aux_lem_1938 ha m) (aux_lem_1938 hb m) (Finset.mem_range.1 hm) hE

theorem aux_lem_17964 (ha : AuxNs5949 n a) (t : ℝ≥0) (hE : AuxNs2909 E) : zmodPrimeNnrealDef_6 S n (t • a) E = t • zmodPrimeNnrealDef_6 S n a E := by
  rw [finset_eq_lem_57, finset_eq_lem_57, aux_sym_670]
  refine aux_eq_lem_11186 fun m hm => ?_
  rw [eq_of_nnreal_lem_112 t m]
  exact S.aux_eq_lem_8545 (aux_lem_1938 ha m) t (Finset.mem_range.1 hm) hE

theorem aux_eq_zero_lem_1251 (hE : AuxNs2909 E) : zmodPrimeNnrealDef_6 S n 0 E = 0 := by
  rw [finset_eq_lem_57]
  refine aux_eq_zero_lem_1626 fun m hm => ?_
  have : aux_sym_8429 (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [aux_sym_8429, aux_sym_9833.aux_sym_23]
  rw [this]
  exact aux_eq_zero_lem_1205 S _ (Finset.mem_range.1 hm) hE

theorem aux_eq_lem_13245 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hE : AuxNs2909 E) :
    aux_sym_6129 (zmodPrimeNnrealDef_6 S n a E) (zmodPrimeNnrealDef_6 S n b E) = aux_decl_156 p n a b := by
  have hK := (S.aux_lem_5543 hE).1
  have eL : aux_sym_6129 (zmodPrimeNnrealDef_6 S n a E) (zmodPrimeNnrealDef_6 S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * integralPrimeNnrealDef p (aux_sym_8429 b p m') (aux_sym_8429 a p m)) := by
    rw [show zmodPrimeNnrealDef_6 S n b E = aux_sym_4518 (Finset.range n) (fun m => S.G (aux_sym_8429 b p m) n (m + 1) E) from rfl,
      hK.sum_lem_175 (aux_lem_22933 S ha) (fun m hm => aux_lem_30353 S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [aux_sym_876, finset_eq_lem_57, hK.sum_lem_175 (aux_lem_30353 S hb (Finset.mem_range.1 hm'))
      (fun m hm => aux_lem_30353 S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (aux_lem_1938 hb m') (aux_lem_1938 ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [integralPrimeNnrealDef, aux_decl_156]
  rw [← integral_finset_sum _ (fun i _ => aux_lem_509 (aux_lem_1847 ha i).1 (aux_lem_1847 hb i).1)]
  have aux_sym_8859 : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((aux_sym_8429 b p m' μ : ℝ) * aux_sym_8429 a p m μ) ∂measureEnnrealDef p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((aux_sym_8429 b p m' μ : ℝ) * aux_sym_8429 a p m μ)) ∂measureEnnrealDef p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [aux_sym_8859]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (aux_lem_509 (aux_lem_1938 hb m').1 (aux_lem_1938 ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (aux_lem_509 (aux_lem_1938 hb m').1 (aux_lem_1938 ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_eq_lem_13006 ha, aux_eq_lem_13006 hb]
  have h := finset_sum_mem_lem_59 (fun i => (aux_sym_9833.aux_sym_23 p (b i) μ : ℝ)) (fun i => (aux_sym_9833.aux_sym_23 p (a i) μ : ℝ)) n
  simp only [aux_eq_zero_lem_789 ha, aux_eq_zero_lem_789 hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem dist_eq_lem_91 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hE : AuxNs2909 E) :
    dist (zmodPrimeNnrealDef_6 S n a E) (zmodPrimeNnrealDef_6 S n b E) ^ 2 = aux_sym_6029 p n a b := by
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, aux_eq_lem_13245 S ha ha hE, aux_eq_lem_13245 S hb hb hE, aux_eq_lem_13245 S ha hb hE]
  simp only [aux_decl_156, aux_sym_6029]
  rw [Finset.sum_congr rfl fun i _ => aux_eq_lem_16321 (aux_lem_1847 ha i).1 (aux_lem_1847 hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem aux_eq_lem_10408 (ha : AuxNs5949 n a) (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) (zmodPrimeNnrealDef_6 S n a E) = aux_sym_127 p n a := by
  have hK := (S.aux_lem_5543 hE).1
  have hF : aux_sym_9505 W E ∈ aux_decl_872 S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [finset_eq_lem_57, hK.sum_lem_175 hF (fun m hm => aux_lem_30353 S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.aux_sym_3703 (aux_lem_1938 ha m) (Finset.mem_range.1 hm) hE]
  simp only [integralPrimeNnrealDef_3, aux_sym_127]
  rw [← integral_finset_sum _ (fun i _ => aux_lem_23691 (aux_lem_1847 ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (aux_lem_23691 (aux_lem_1938 ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [aux_eq_lem_13006 ha]
  have h := finset_sum_eq_lem_167 (fun i => (aux_sym_9833.aux_sym_23 p (a i) μ : ℝ)) n
  simp only [aux_eq_zero_lem_789 ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem aux_eq_lem_3433 {Δ : Type} {Z : aux_sym_1797 → Δ} (ha : AuxNs5949 n a) (hE : AuxNs2909 E) (aux_sym_5944 : Indep E Z) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_352 E Z)) (zmodPrimeNnrealDef_6 S n a E) = aux_sym_127 p n a := by
  have hx := (S.aux_lem_5543 hE).2 _ (aux_lem_22933 S ha)
  have hF : Cone (S.aux_sym_1281 n E) (aux_sym_9505 W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.aux_lem_5543 hE).2 _ (Cone.box (aux_lem_22933 S ha) hF)
  have h := (dist_eq_lem_155 aux_sym_5944 hx.1 (aux_lem_13361 hE.1) hxF.1 hx.2 (aux_sym_9660 hE.1) ((aux_lem_5172 Z).1.zero)
    (aux_sym_9660 aux_sym_5944.2.1)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_1076, add_zero, ← (aux_sym_9780 aux_sym_5944).1] at h
  rw [aux_sym_876, h, aux_sym_876, aux_eq_lem_10408 S ha hE]

theorem eq_of_zmod_lem_334 (ha : AuxNs5949 n a) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    zmodPrimeNnrealDef_6 S n a (fun ω => β * E ω) = zmodPrimeNnrealDef_6 S n a E := by
  rw [finset_eq_lem_57, finset_eq_lem_57]
  exact aux_eq_lem_11186 fun m hm => S.aux_sym_2542 (j := m + 1) (aux_lem_1938 ha m) (Finset.mem_range.1 hm) β hE

theorem aux_eq_lem_3254 (ha : AuxNs5949 n a) (hE : AuxNs2909 E) : zmodPrimeNnrealDef_6 S n a (fun ω => -E ω) = zmodPrimeNnrealDef_6 S n a E := by
  have h := eq_of_zmod_lem_334 S ha (-1) hE
  simpa using h

theorem aux_eq_lem_12799 {j : ℕ} (ha : AuxNs5949 j a) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_34 (aux_sym_27 p j ∘ E) (zmodPrimeNnrealDef_6 S n a E) ∧ zmodPrimeNnrealDef_6 S n a E = zmodPrimeNnrealDef_6 S j a (aux_sym_27 p j ∘ E) := by
  have h_step_42058 : AuxNs2909 (aux_sym_27 p j ∘ E) := AuxNs4037.aux_lem_6633 hj hE
  have e : zmodPrimeNnrealDef_6 S n a E = zmodPrimeNnrealDef_6 S j a (aux_sym_27 p j ∘ E) := by
    rw [finset_eq_lem_57, aux_sym_4366.finset_eq_lem_12 (S.aux_lem_5543 hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, aux_lem_1938 ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine aux_eq_lem_11186 fun m hm => ?_
      rw [← S.aux_eq_lem_2411 (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : aux_sym_8429 a p m = 0 := by
        funext μ
        simp [aux_sym_8429, aux_sym_9833.aux_sym_23, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact aux_eq_zero_lem_1205 S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.aux_lem_5543 h_step_42058).2 _ (aux_lem_22933 S ha)).2

theorem eq_of_measurable_nnreal_lem_4 {γ : ℝ → ℝ≥0} {j : ℕ} (h_step_23577 : Measurable γ) (h_step_19181 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : AuxNs2909 E) :
    zmodPrimeNnrealDef_6 S n (auxDef_5939 j γ) E = S.G (aux_sym_9833.aux_sym_23 p γ) n j E := by
  have hst := aux_lem_15404 (n := n) h_step_23577 h_step_19181 hj
  obtain ⟨B, hB⟩ := h_step_19181
  have hpf : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p γ) := of_measurable_nnreal_lem_3 h_step_23577 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.aux_sym_478 hpf hE, finset_eq_lem_57]
    refine aux_eq_zero_lem_1626 fun m hm => ?_
    have : aux_sym_8429 (auxDef_5939 0 γ) p m = 0 := by funext μ; simp [aux_sym_8429, aux_sym_9833.aux_sym_23, auxDef_5939]
    rw [this]
    exact aux_eq_zero_lem_1205 S _ (Finset.mem_range.1 hm) hE
  · rw [finset_eq_lem_57, (S.aux_lem_5543 hE).1.aux_eq_lem_3505 (Finset.mem_range.2 hj) (aux_lem_30353 S hst hj)]
    · rw [eq_of_nnreal_lem_502, if_pos rfl]
    · intro m hm aux_sym_1068
      rw [eq_of_nnreal_lem_502, if_neg aux_sym_1068]
      exact aux_eq_zero_lem_1205 S _ (Finset.mem_range.1 hm) hE

theorem aux_eq_lem_832 (ha : AuxNs5949 n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : AuxNs2909 E) :
    zmodPrimeNnrealDef_6 S n a E = D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (a 0)) (aux_sym_1611 p 0 ∘ E) := by
  have h_step_42058 : AuxNs2909 (aux_sym_27 p 1 ∘ E) := AuxNs4037.aux_lem_6633 hn hE
  have hpf := aux_lem_1847 (p := p) ha 0
  have hd : ∀ m, aux_sym_8429 a p m = if m = 0 then aux_sym_9833.aux_sym_23 p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [aux_sym_8429, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [aux_sym_8429, aux_sym_9833.aux_sym_23, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [finset_eq_lem_57, (S.aux_lem_5543 hE).1.aux_eq_lem_3505 (Finset.mem_range.2 hn) (aux_lem_30353 S ha hn)]
  · rw [hd, if_pos rfl]
    have h_step_42453 := S.aux_sym_3679 (aux_sym_9833.aux_sym_23 p (a 0)) 1 (aux_sym_27 p 1 ∘ E) hpf h_step_42058
    have hX : aux_sym_6141 W 1 (aux_sym_27 p 1 ∘ E) = 0 := by
      simp only [aux_sym_6141, Finset.range_one, aux_eq_lem_1467]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show aux_sym_27 p 0 ∘ (aux_sym_27 p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact aux_eq_zero_lem_579 _
    rw [hX, aux_iff_lem_620] at h_step_42453
    change S.Z (aux_sym_9833.aux_sym_23 p (a 0)) 1 (aux_sym_27 p 1 ∘ E) = _
    rw [h_step_42453]
    simp only [nnreal_aux_3, Finset.range_one, aux_eq_lem_1467]
    congr 1
    funext ω
    simp only [Function.comp, aux_sym_1611, aux_sym_27, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact aux_eq_zero_lem_1205 S _ (Finset.mem_range.1 hm) hE

theorem aux_lem_7330 (hW : auxDef_5356) {j : ℕ} (hj : j ≤ n) (hE : AuxNs2909 E) :
    zmodPrimeNnrealDef_6 S n (auxDef_5939 j 1) E = aux_sym_9505 W (aux_sym_27 p j ∘ E) := by
  rw [eq_of_measurable_nnreal_lem_4 S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have h_step_42058 : AuxNs2909 (aux_sym_27 p j ∘ E) := AuxNs4037.aux_lem_6633 hj hE
  rw [show aux_sym_9833.aux_sym_23 p 1 = nnrealIndicatorDef_3 p from rfl, ← S.aux_eq_lem_2411 le_rfl hj]
  change S.G (nnrealIndicatorDef_3 p) j j (aux_sym_27 p j ∘ E) = aux_sym_9505 W (aux_sym_27 p j ∘ E)
  have hpf := aux_lem_31020 (p := p)
  have aux_sym_6094 : integralPrimeNnrealDef p (nnrealIndicatorDef_3 p) (nnrealIndicatorDef_3 p) = integralPrimeNnrealDef_3 p (nnrealIndicatorDef_3 p) := by
    simp only [integralPrimeNnrealDef, integralPrimeNnrealDef_3]
    congr 1
    funext μ
    simp only [nnrealIndicatorDef_3, Set.indicator]
    split_ifs <;> simp
  have aux_sym_5417 : integralPrimeNnrealDef_3 p (nnrealIndicatorDef_3 p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂measureEnnrealDef p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 AuxStruct177.aux_eq_zero_lem_885
    have h2 := AuxStruct177.aux_lem_521 (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂measureEnnrealDef p, (nnrealIndicatorDef_3 p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have h_step_33305 : μ ∈ aux_decl_165 p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [nnrealIndicatorDef_3, Set.indicator_of_mem h_step_33305]
    simp only [integralPrimeNnrealDef_3]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.aux_sym_3515 (by have := S.aux_sym_9678; omega)]
    exact D.log_eq_zero_lem_7.2.2
  have hd : dist (S.G (nnrealIndicatorDef_3 p) j j (aux_sym_27 p j ∘ E)) (aux_sym_9505 W (aux_sym_27 p j ∘ E)) ^ 2 = 0 := by
    rw [dist_lem, ← aux_sym_2604,
      show aux_sym_6129 (S.G (nnrealIndicatorDef_3 p) j j (aux_sym_27 p j ∘ E)) (S.G (nnrealIndicatorDef_3 p) j j (aux_sym_27 p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl h_step_42058,
      aux_sym_876 (S.G (nnrealIndicatorDef_3 p) j j (aux_sym_27 p j ∘ E)) (aux_sym_9505 W (aux_sym_27 p j ∘ E)), S.aux_sym_3703 hpf le_rfl h_step_42058,
      aux_eq_lem_12804 h_step_42058.1, h_step_42058.H, ZMod.card, Nat.cast_pow, Real.log_pow, aux_sym_6094, aux_sym_5417, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem aux_lem_3482 (ha : AuxNs5949 n a) (hE : AuxNs2909 E) {u : W.M.F} (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n a E) u := by
  rw [aux_sym_876]
  refine le_trans ?_ (sum_lem_175 u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [aux_sym_876]
  have hj := Finset.mem_range.1 hm
  exact aux_le_lem_4315 (S.aux_sym_10068 (aux_lem_1938 ha m) hj) (S.aux_sym_5971 (aux_lem_1938 ha m) (aux_lem_1938 ha m) le_rfl le_rfl hj) hE hu

end aux_sym_9833.Cone
