import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Galois.GaloisIntermediateFieldValuationEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField aux_sym_5167.AuxNs6291 GaloisIntermediateFieldNs18
open scoped NNReal Classical

theorem aux_lem_20055 : auxDef_722 := by
  intro hL hA aux_sym_7152 hG h_step_5210 h_step_4057 hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j h_step_13865 hj
  refine ⟨nnrealDef_216 C σ j, fun n hn r e hli hR hinv =>
    ⟨aux_sym_3749 C σ j hA aux_sym_7152 hB hg h_step_13865 hj hn e hli hR hinv, aux_iff_lem_91 C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU h_step_50081
  have h_step_28045 := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have h_step_52573 : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have h_step_34530 : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨h_step_52573 h.1, h_step_52573 (submodule_mem_of_alg_hom_lem_5 σ j hj e h.2)⟩
  have h_step_39840 := aux_sym_3749 C σ j hA aux_sym_7152 hB hg h_step_13865 hj le_rfl e hli hR hinv
  have h_step_47536 := h_step_28045.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_step_39840).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        finrankSubmoduleNnrealDef_4 (aux_sym_1470 C.N σ j.toAddEquiv (C.hat m) (nnrealDef_216 C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f aux_sym_6075 hs h_step_42635
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have h_step_50592 : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (aux_iff_lem_2084 C σ j hj f hs p).mpr (h_step_34530 p hp)
      have h_step_16102 := aux_sym_3749 C σ j hA aux_sym_7152 hB hg h_step_13865 hj le_rfl f aux_sym_6075 h_step_50592 h_step_42635
      refine ⟨hUf, (h_step_5210 L Ω t hB (F × F') _ U h_step_47536).2.1 _ a
        (h_step_28045.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f h_step_16102).1 hUf) (fun b v aux_sym_6589 => ?_) h_step_50081⟩
      have hv' : v ∈ Submodule.span Ω (aux_decl_353 C.N σ j.toAddEquiv (C.hat 2) (nnrealDef_216 C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_step_39840 b).1]
        exact hU aux_sym_6589
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (subset_of_submodule_lin_indep_lem C σ j hB hj e f hR hinv aux_sym_6075 hs h_step_42635 b) v hv'
    | succ n ih =>
      intro m hm s f'' h_step_10552 hs'' h_step_8011
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, aux_sym_6075, h_step_42635, -, -⟩ := (aux_sym_7152 L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f aux_sym_6075 hs h_step_42635
      have h_step_50592 : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_step_35538 : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_step_16102 := aux_sym_3749 C σ j hA aux_sym_7152 hB hg h_step_13865 hj hm0 f aux_sym_6075 h_step_50592 h_step_42635
      have h_step_45804 := aux_sym_3749 C σ j hA aux_sym_7152 hB hg h_step_13865 hj (by omega) f'' h_step_10552 h_step_35538 h_step_8011
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, aux_sym_9368⟩ := (aux_iff_lem_2084 C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨aux_sym_2778, y2⟩ := h_step_34530 p' hp'
        refine (aux_iff_lem_2084 C σ j hj f'' hs'' _).mpr ⟨aux_lem_500 hL C.X x1 aux_sym_2778, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact aux_lem_500 hL C.X aux_sym_9368 y2
      refine ⟨hle, ?_⟩
      have h_step_55582 : AuxNs1126 (aux_sym_1470 C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (nnrealDef_216 C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact h_step_28045.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' h_step_45804).1 hle
      have h := h_step_28045.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (h_step_28045.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_step_16102).1 ih1) h_step_47536 h_step_55582
        (fun b v aux_sym_6589 v' hv' => ?_) ih2 h_step_50081
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have aux_sym_3543 : v ∈ Submodule.span Ω
            (aux_decl_353 C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (nnrealDef_216 C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_step_16102 b).1]
          exact ih1 aux_sym_6589
        have h_step_10963 : v' ∈ Submodule.span Ω (aux_decl_353 C.N σ j.toAddEquiv (C.hat 2) (nnrealDef_216 C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_step_39840 b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => mem_of_submodule_lin_indep_lem C σ j hL aux_sym_7152 hB hg hj hm0 le_rfl f e f'' h_step_50592 hR h_step_42635 hinv
            h_step_10552 hs'' h_step_8011 b hw hw') v aux_sym_3543 v' h_step_10963
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, aux_sym_6075, h_step_42635, -, -⟩ := (aux_sym_7152 L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f aux_sym_6075 hs h_step_42635
  exact ⟨s, f, aux_sym_6075, hs, h_step_42635, h1, h2⟩

end aux_sym_5167.AuxNs6291.Pair
