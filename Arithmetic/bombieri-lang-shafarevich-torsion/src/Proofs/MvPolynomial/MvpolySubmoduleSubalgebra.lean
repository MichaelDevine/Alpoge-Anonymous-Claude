module
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleIff2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.Order
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (E : AuxNs1828) {G : ℕ → ℕ}

def auxDef_5181 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem sum_lem_189 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * auxDef_5181 E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [auxDef_5181, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem aux_mem_lem_1253 {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ subalgebraDef_35 E.y)
    (hw : w ∈ Submodule.span (subalgebraDef_35 E.y) (Set.range j)) : e * w ∈ Submodule.span (subalgebraDef_35 E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : subalgebraDef_35 E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem submodule_eq_of_subring_card_lem (hG : aux_sym_8606 G) (hS : AuxNs6858 G) (hK : auxDef_277 G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (subalgebraDef_35 E.y) (Set.range z)) (aux_sym_6653 : d ≠ 0)
    (aux_sym_5952 : ∀ x, x ∈ J ↔ x ∈ Submodule.span (subalgebraDef_35 E.y) (Set.range j)) (h_step_11957 : d ∈ J) (h_step_23508 : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, aux_sym_9536 s E.y (z k))
    (hjs : ∀ i, aux_sym_9536 s E.y (j i)) (hds : aux_sym_9536 s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, aux_sym_9536 (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (subalgebraDef_35 E.y) (Set.range z') : Set E.K) = aux_decl_480 J := by
  classical
  have h_step_32240 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.aux_sym_3857 hik le_rfl
  have h_step_55440 : ∀ i, aux_sym_9536 (G s) E.y (E.y i) := (h_step_32240 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, aux_sym_9536 (G^[n] s) E.y (E.y i) := fun n hn i =>
    aux_sym_10705 (h_step_55440 i) (hle 1 n hn)
  have hfv : E.AuxStruct302 (G^[3] s) (auxDef_5181 E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.aux_sym_351 (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.aux_sym_266 (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.aux_sym_351 h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact aux_sym_10705 (h_step_32240 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [auxDef_5181, Sum.elim_inr]
        split_ifs
        · have hnd : aux_sym_9536 (G s) E.y (-d) := (h_step_32240 E s _ _ hds hds).2.2.1
          have h := (h_step_32240 E (G s) _ _ hnd (aux_sym_10705 (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact aux_sym_10705 h (hle 2 3 (by norm_num))
        · simpa using aux_sym_10705 ((h_step_32240 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.aux_sym_351 (i := 0) hms hms
    exact (hG.aux_sym_266 (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.AuxStruct302 (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, h_step_2799, aux_sym_3246⟩ := mvpoly_aeval_eq_zero_of_card_lem hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := h_step_2799 r i
    rw [sum_lem_189] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ aux_sym_6653, one_mul]
  have hz' : ∀ r, aux_sym_9536 (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, aux_sym_9536 (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      aeval_of_mvpoly_lem_77 hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := sum_lem_166 hR E (g := G^[6] s) (fun k =>
      (h_step_32240 E (G^[5] s) _ _ (hβ (Sum.inl k)) (aux_sym_10705 (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have h_step_21241 : aux_sym_9536 (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine aux_sym_10705 hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.aux_sym_266 le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (h_step_32240 E (G^[8] s) _ _ (aux_sym_10705 hds (hle 0 8 (by norm_num))) h_step_21241).2.2.2.1
    exact (h_step_32240 E (G^[9] s) _ _ hinv (aux_sym_10705 h_step_21241 (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, aux_decl_480, Set.mem_ofPred_eq]
  rw [submodule_sum_iff_lem_2]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (submodule_sum_iff_lem_2 E j).mp ((aux_sym_5952 x).mp hx)
    rw [aux_sym_5952, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine aux_mem_lem_1253 E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine aux_mem_lem_1253 E (hc i) ?_
    rw [hrel]
    exact (submodule_sum_iff_lem_2 E j).mpr ⟨_, fun n => aeval_mem_of_mvpoly_lem_3 _, rfl⟩
  · intro aux_sym_6589
    obtain ⟨a, ha, hva⟩ := (sum_iff_of_submodule_lem hO).mp (h_step_23508 _ (aux_sym_6589 d h_step_11957))
    have h_step_7750 : ∀ i, j i ∈ J := fun i => (aux_sym_5952 _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he h_step_45439 using fun i => (submodule_sum_iff_lem_2 E j).mp ((aux_sym_5952 _).mp (aux_sym_6589 (j i) (h_step_7750 i)))
    obtain ⟨f, hf, aux_sym_9274⟩ := aux_sym_3246 (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [sum_lem_189]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← h_step_45439 i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := aux_sym_9274 (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact sum_eq_lem_486 E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end aux_sym_5167.AuxNs2876.Order
