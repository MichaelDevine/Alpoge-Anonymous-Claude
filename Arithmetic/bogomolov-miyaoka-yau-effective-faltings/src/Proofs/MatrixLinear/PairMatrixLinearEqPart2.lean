import Proofs.ArtinGalois.PairBirational
import Proofs.ArtinGalois.ArtinGaloisAgreeNsAgreeArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField Arithmetic2.CoreArithmeticNs3662 ArtinGaloisAgreeNs
open scoped NNReal Classical

theorem matrix_linear_eq_lem_8524 : IsArtinGaloisEqPred72 := by
  intro hL hA matrixLinearDef_1052 hG h_step_hyp_5954 h_step_hyp_4626 hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j h_exists_hyp_124 hj
  refine ⟨IsArtinGaloisLePred180 C σ j, fun n hn r e hli hR hinv =>
    ⟨core_arithmetic_eq_lem_8462 C σ j hA matrixLinearDef_1052 hB hg h_exists_hyp_124 hj hn e hli hR hinv, submodule_iff_of_lin_indep_lem C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU h_step_hyp_56582
  have h_step_hyp_31798 := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have h_submodule_hyp_66 : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have h_mem_hyp_2680 : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨h_submodule_hyp_66 h.1, h_submodule_hyp_66 (submodule_mem_lem_402 σ j hj e h.2)⟩
  have h_step_hyp_45116 := core_arithmetic_eq_lem_8462 C σ j hA matrixLinearDef_1052 hB hg h_exists_hyp_124 hj le_rfl e hli hR hinv
  have h_eq_hyp_8278 := h_step_hyp_31798.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_step_hyp_45116).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        IsFinrankSubmoduleLePred8 (matrixLinearDef_206 C.N σ j.toAddEquiv (C.hat m) (IsArtinGaloisLePred180 C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f artin_galois_eq_lem_5610 hs h_step_hyp_48188
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have h_poly_hyp_88 : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (core_arithmetic_iff_lem_1056 C σ j hj f hs p).mpr (h_mem_hyp_2680 p hp)
      have h_supp_finite_hyp_2 := core_arithmetic_eq_lem_8462 C σ j hA matrixLinearDef_1052 hB hg h_exists_hyp_124 hj le_rfl f artin_galois_eq_lem_5610 h_poly_hyp_88 h_step_hyp_48188
      refine ⟨hUf, (h_step_hyp_5954 L Ω t hB (F × F') _ U h_eq_hyp_8278).2.1 _ a
        (h_step_hyp_31798.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f h_supp_finite_hyp_2).1 hUf) (fun b v core_arithmetic_eq_lem_15176 => ?_) h_step_hyp_56582⟩
      have hv' : v ∈ Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat 2) (IsArtinGaloisLePred180 C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_step_hyp_45116 b).1]
        exact hU core_arithmetic_eq_lem_15176
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (artin_galois_subset_of_lin_indep_submodule_lem C σ j hB hj e f hR hinv artin_galois_eq_lem_5610 hs h_step_hyp_48188 b) v hv'
    | succ n ih =>
      intro m hm s f'' h_step_hyp_11980 hs'' h_step_hyp_9116
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, artin_galois_eq_lem_5610, h_step_hyp_48188, -, -⟩ := (matrixLinearDef_1052 L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f artin_galois_eq_lem_5610 hs h_step_hyp_48188
      have h_poly_hyp_88 : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_mem_hyp_2740 : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have h_supp_finite_hyp_2 := core_arithmetic_eq_lem_8462 C σ j hA matrixLinearDef_1052 hB hg h_exists_hyp_124 hj hm0 f artin_galois_eq_lem_5610 h_poly_hyp_88 h_step_hyp_48188
      have h_eq_hyp_7970 := core_arithmetic_eq_lem_8462 C σ j hA matrixLinearDef_1052 hB hg h_exists_hyp_124 hj (by omega) f'' h_step_hyp_11980 h_mem_hyp_2740 h_step_hyp_9116
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := (core_arithmetic_iff_lem_1056 C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := h_mem_hyp_2680 p' hp'
        refine (core_arithmetic_iff_lem_1056 C σ j hj f'' hs'' _).mpr ⟨artin_galois_mem_lem_16 hL C.X x1 core_arithmetic_le_lem_1694, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact artin_galois_mem_lem_16 hL C.X core_arithmetic_le_lem_5742 y2
      refine ⟨hle, ?_⟩
      have h_step_hyp_62792 : MatrixLinearLocalNs (matrixLinearDef_206 C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (IsArtinGaloisLePred180 C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact h_step_hyp_31798.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' h_eq_hyp_7970).1 hle
      have h := h_step_hyp_31798.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (h_step_hyp_31798.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_supp_finite_hyp_2).1 ih1) h_eq_hyp_8278 h_step_hyp_62792
        (fun b v core_arithmetic_eq_lem_15176 v' hv' => ?_) ih2 h_step_hyp_56582
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have matrix_linear_eq_lem_4296 : v ∈ Submodule.span Ω
            (core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (IsArtinGaloisLePred180 C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f h_supp_finite_hyp_2 b).1]
          exact ih1 core_arithmetic_eq_lem_15176
        have h_submodule_mem_hyp_16 : v' ∈ Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat 2) (IsArtinGaloisLePred180 C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e h_step_hyp_45116 b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => artin_galois_prop_of_lin_indep_submodule_lem C σ j hL matrixLinearDef_1052 hB hg hj hm0 le_rfl f e f'' h_poly_hyp_88 hR h_step_hyp_48188 hinv
            h_step_hyp_11980 hs'' h_step_hyp_9116 b hw hw') v matrix_linear_eq_lem_4296 v' h_submodule_mem_hyp_16
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, artin_galois_eq_lem_5610, h_step_hyp_48188, -, -⟩ := (matrixLinearDef_1052 L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f artin_galois_eq_lem_5610 hs h_step_hyp_48188
  exact ⟨s, f, artin_galois_eq_lem_5610, hs, h_step_hyp_48188, h1, h2⟩

end Arithmetic2.CoreArithmeticNs3662.Pair
