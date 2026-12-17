module
public import Proofs.Matrix.MatrixDetSubmoduleMem2
public import Proofs.Derivation.DerivationMvpolyMatrixEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private def complexFinsetDef_18 (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (auxDef_11426 M ^ ·)

private theorem aux_mem_lem_1533 (M n : ℕ) : auxDef_11426 M ^ n ∈ complexFinsetDef_18 M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [auxDef_11426]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (auxDef_11426 M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [auxDef_11426]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem aux_mem_lem_534 {M : ℕ} (n : ℕ) {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) :
    auxDef_11426 M ^ n • F ∈ aux_sym_7552 g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (alg_hom_complex_mem_lem_3 M) n) hF

private theorem finset_eq_lem_134 {M : ℕ} {F : aux_sym_765 g} (T : Finset (aux_sym_765 g))
    (hT : ∀ G ∈ T, G ∈ aux_sym_7552 g M)
    (h : ∀ Γ : AuxStruct158 g M, ∃ G ∈ T, ∃ n : ℕ, F = auxDef_11426 M ^ n • Γ.aux_decl_258 G) :
    ∃ S : Finset (aux_sym_765 g), (∀ G ∈ S, G ∈ aux_sym_7552 g M) ∧
      ∀ Γ : AuxStruct158 g M, ∃ G ∈ S, Γ.aux_decl_258 G = F := by
  classical
  refine ⟨(complexFinsetDef_18 M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact aux_mem_lem_534 k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨auxDef_11426 M ^ n • G, Finset.mem_image.2 ⟨(auxDef_11426 M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨aux_mem_lem_1533 M n, hG⟩

private theorem prod_eq_of_complex_lem_17 (c : optionDef_95 g → ℂ) (F : optionDef_95 g → aux_sym_765 g) :
    cardDef_99 (fun s => c s • F s) = (∏ s, c s) • cardDef_99 F := by
  have h : AuxNs6910.aux_sym_343 (fun s => c s • F s) =
      algebraMap ℂ (aux_sym_765 g) (∏ s, c s) * AuxNs6910.aux_sym_343 F := by
    unfold AuxNs6910.aux_sym_343
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold cardDef_99
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem finset_eq_lem_46 {M : ℕ} {F G : aux_sym_765 g} (op : aux_sym_765 g → aux_sym_765 g → aux_sym_765 g)
    (aux_sym_9255 : ∀ A B, A ∈ aux_sym_7552 g M → B ∈ aux_sym_7552 g M → op A B ∈ aux_sym_7552 g M)
    (hΓ : ∀ (Γ : AuxStruct158 g M) A B, Γ.aux_decl_258 (op A B) = op (Γ.aux_decl_258 A) (Γ.aux_decl_258 B))
    (hF : ∃ S : Finset (aux_sym_765 g), (∀ G ∈ S, G ∈ aux_sym_7552 g M) ∧
      ∀ Γ : AuxStruct158 g M, ∃ G ∈ S, Γ.aux_decl_258 G = F)
    (hG : ∃ S : Finset (aux_sym_765 g), (∀ H ∈ S, H ∈ aux_sym_7552 g M) ∧
      ∀ Γ : AuxStruct158 g M, ∃ H ∈ S, Γ.aux_decl_258 H = G) :
    ∃ S : Finset (aux_sym_765 g), (∀ H ∈ S, H ∈ aux_sym_7552 g M) ∧
      ∀ Γ : AuxStruct158 g M, ∃ H ∈ S, Γ.aux_decl_258 H = op F G := by
  classical
  obtain ⟨aux_sym_4033, h_step_2522, hF⟩ := hF
  obtain ⟨aux_sym_7646, h_step_50900, hG⟩ := hG
  refine ⟨(aux_sym_4033 ×ˢ aux_sym_7646).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact aux_sym_9255 A B (h_step_2522 A hA) (h_step_50900 B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, h_step_27561⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, h_step_27561]
theorem finset_eq_lem_170 {M : ℕ} {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) :
    ∃ S : Finset (aux_sym_765 g), (∀ G ∈ S, G ∈ aux_sym_7552 g M) ∧
      ∀ Γ : AuxStruct158 g M, ∃ G ∈ S, Γ.aux_decl_258 G = F := by
  classical
  refine mem_of_alg_hom_complex_lem_4 (p := fun F => ∃ S : Finset (aux_sym_765 g), (∀ G ∈ S, G ∈ aux_sym_7552 g M) ∧
      ∀ Γ : AuxStruct158 g M, ∃ G ∈ S, Γ.aux_decl_258 G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.aux_decl_258.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact alg_hom_complex_mem_lem_3 M
  · intro q
    refine ⟨{algebraMap ℚ (aux_sym_765 g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.aux_decl_258.toRingHom.comp (algebraMap ℚ (aux_sym_765 g)))
        (algebraMap ℚ (aux_sym_765 g))) q
  · intro c
    refine finset_eq_lem_134 (Finset.univ.image (aux_sym_3115 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact aux_sym_4061 M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.aux_eq_lem_5671 c⟩
  · intro E
    refine finset_eq_lem_134 (Finset.univ.image (matrixDetDef_33 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact aux_mem_lem_2077 M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.sum_lem_82 E⟩
  · intro F G hF hG h_step_38071 h_step_7780
    exact finset_eq_lem_46 (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.aux_decl_258) h_step_38071 h_step_7780
  · intro F G hF hG h_step_38071 h_step_7780
    exact finset_eq_lem_46 (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.aux_decl_258) h_step_38071 h_step_7780
  · intro F hF h_step_38071 f i
    obtain ⟨aux_sym_4033, h_step_2522, h_step_49295⟩ := h_step_38071
    refine finset_eq_lem_134 ((Finset.univ ×ˢ aux_sym_4033).image fun p : Frame g M × aux_sym_765 g =>
      cardDef_99 (Function.update (fun s => aux_sym_3115 M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact aux_mem_lem_673 (h_step_2522 G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, h_step_52251⟩ := h_step_49295 Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.fld_377, ?_⟩
      have aux_sym_10077 : Function.update (fun s => aux_sym_3115 M (f s)) i F = fun s =>
          auxDef_11426 M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.aux_decl_258 (Function.update (fun s => aux_sym_3115 M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [h_step_52251]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.aux_eq_lem_5671 (f s)
      rw [aux_sym_10077, prod_eq_of_complex_lem_17, Γ.aux_lem_18164, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end aux_sym_5167.aux_sym_6953
