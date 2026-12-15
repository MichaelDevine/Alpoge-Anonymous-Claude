import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.AbelianHeightsNs516DetExists36

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

theorem matrix_linear_eq_lem_7814 : CoreArithmeticStruct302 → IsTensorLiouvilleExistsPred8 → IsSubmoduleIffPred12 := by
  intro k tensorLiouvilleDef_126 s N n d a b L _ _ O F h_eq_hyp_6910 hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := tensorLiouvilleDef_126 s N n d a b L _ h_eq_hyp_6910
  obtain ⟨⟨e, -, he⟩, h_step_hyp_32818⟩ := k.mvpoly_poly_log_height_le_lem_8 s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : IsSuppSubsetPred d F := by
    have h := h_eq_hyp_6910.matrix_linear_eq_zero_lem_420
    unfold IsSuppSubsetPred at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have mvpoly_poly_coeff_eq_lem_106 : ∀ β, map O.subtype (mvpoly_poly_log_height_le_lem_8 d F β) = mvpoly_poly_log_height_le_lem_8 d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (h_step_hyp_32818 O F hmul).1 β⟩
      rw [mvpoly_poly_coeff_eq_lem_106]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have h_eq_hyp_7670 : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, core_arithmetic_eq_lem_23628, -⟩ := k.idealMatrixDetDef s N d L G h_eq_hyp_7670
    have coeff_ne_zero_of_val_lem : idealMatrixDetDef G ≠ 0 := hFG ▸ h_eq_hyp_6910.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := core_arithmetic_eq_lem_23628 (Matrix.updateRow 1 j u)
      have h2 := core_arithmetic_eq_lem_23628 (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, AbelianHeightsNs516.matrix_det_eq_lem_216, AbelianHeightsNs516.matrix_det_eq_lem_216] at h1
      exact (C_injective _ _ (mul_right_cancel₀ coeff_ne_zero_of_val_lem h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (AbelianHeightsNs516.mvpoly_poly_supp_ne_zero_lem (idealMatrixDetDef G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, core_arithmetic_prop_lem_2620, matrix_linear_eq_lem_5150⟩ := AbelianHeightsNs516.mvpoly_poly_submodule_exists_lem_28 O G hli hfin
    have hd' : ∀ l, (complexAnalyticDef_134 O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (core_arithmetic_prop_lem_2620 l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, artin_galois_eq_lem_10278, -, -, matrix_linear_eq_lem_266, -⟩ := k.idealMatrixDetDef s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, artin_galois_eq_lem_4184, -⟩ := k.idealMatrixDetDef s N d L _ hd'
    obtain ⟨γ₀, h_step_hyp_46566⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * idealMatrixDetDef G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, matrix_linear_eq_lem_266, ← coeff_map O.subtype F γ₀, hFG, h_step_hyp_46566, ← artin_galois_eq_lem_4184]
      congr 1
      funext j
      exact matrix_linear_eq_lem_5150 _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have mvpoly_poly_supp_mem_lem_114 : ∀ x ∈ Submodule.span O (Set.range (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G₀))),
        u • x ∈ Submodule.span O (Set.range (mvpoly_poly_log_height_le_lem_8 d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (mvpoly_poly_log_height_le_lem_8 d F)) := fun l => by
      have h := mvpoly_poly_supp_mem_lem_114 _ (artin_galois_eq_lem_10278 γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, core_arithmetic_eq_lem_15176, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (matrix_linear_eq_lem_5150 _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end ProjectiveVarieties
