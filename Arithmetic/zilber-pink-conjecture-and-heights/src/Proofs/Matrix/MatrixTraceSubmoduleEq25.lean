import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixFinrankSubmoduleEq10
import Proofs.Matrix.MatrixTraceNormLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs1202
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.R
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9137 matrixDef_73 aux_sym_2941 aux_lem_18853 aux_lem_15994)
open aux_sym_3620 (E Le)
open W (aux_sym_4831 aux_sym_1372)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_sym_4059)
variable {g R : ℕ}

theorem aux_decl_76 {σ : aux_sym_3628 g} (h : σ ∈ aux_sym_5808 g) (aux_sym_4960 : (aux_sym_9137 σ)ᵀ = aux_sym_9137 σ) {W : AuxNs196 g ℝ} (s : aux_sym_2941 W) :
    (aux_sym_9137 σ)⁻¹ * Wᵀ * aux_sym_9137 σ = aux_sym_822 σ * W * aux_sym_822 σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← aux_sym_9078.aux_sym_7320.T.aux_decl_76 aux_lem_18853 h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, aux_sym_4960, mul_assoc]
theorem aux_sym_4440 (aux_sym_9858 : aux_sym_9078.auxDef_3717) (aux_sym_4813 : aux_sym_9078.matrixTraceSubmoduleDef_2) (b : aux_sym_3620.aux_sym_6058 R) (aux_sym_3555 : auxDef_6406 g R) (aux_sym_533 : g ≤ R) : ∀ σ ∈ aux_sym_5808 g, ∃ δ : aux_sym_9078.aux_sym_5458 g,
    ∀ (ι : Type) (A : ι → AuxNs196 g ℤ) (ν : ℝ), 0 < ν → (∀ u, aux_sym_2941 (matrixDef_73 (A u)) ∧ aux_sym_225 (aux_sym_822 σ) (matrixDef_73 (A u)) ≤ ν ∧
      aux_sym_822 σ * matrixDef_73 (A u) * aux_sym_822 σ ∈ Submodule.span ℝ (Set.range fun u => matrixDef_73 (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, aux_sym_3555⟩ := aux_sym_3555
  obtain ⟨a, a1, a0, aux_sym_9858⟩ := aux_sym_9858 g c c0 R b aux_sym_533 c1
  obtain ⟨C, C1, aux_sym_4813⟩ := aux_sym_4813 (aux_sym_6975 g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact aux_sym_3620.aux_sym_302 b (Le.add (.aux_decl_256 (aux_sym_3620.aux_sym_8093 1 aux_sym_533)) (.aux_decl_256 (aux_sym_3620.aux_sym_8093 1 aux_sym_533)))) a1
  rw [aux_sym_3620.aux_eq_lem_9873] at C1
  obtain ⟨δ, r⟩ := aux_sym_3555 σ hσ
  refine ⟨δ, fun ι A ν h_step_5294 h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 h_step_5294.le)⟩
  have w := (aux_sym_9858 _ r).1
  have t : ∀ u, matrixDef_73 (δ.1 * A u * δ⁻¹.1) = matrixDef_73 δ.1 * matrixDef_73 (A u) * matrixDef_73 δ⁻¹.1 := fun u => by rw [aux_eq_lem_13430, aux_eq_lem_13430]
  have k : ∀ u, (aux_sym_9137 (aux_sym_9078.aux_sym_47 δ.1 σ))⁻¹ * (matrixDef_73 (δ.1 * A u * δ⁻¹.1))ᵀ * aux_sym_9137 (aux_sym_9078.aux_sym_47 δ.1 σ) =
      matrixDef_73 δ.1 * (aux_sym_822 σ * matrixDef_73 (A u) * aux_sym_822 σ) * matrixDef_73 δ⁻¹.1 := fun u => by
    rw [t, aux_decl_76 r.1 w.1 (aux_sym_9078.aux_sym_7320.T.aux_lem_25237 δ (h u).1), aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 δ hσ]
    simp only [mul_assoc, ← mul_assoc (matrixDef_73 δ⁻¹.1) (matrixDef_73 δ.1), aux_eq_lem_446, one_mul]
  refine aux_sym_4813 _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w h_step_5294 ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((matrixDef_73 (δ.1 * A u * δ⁻¹.1))ᵀ * _ * matrixDef_73 (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (matrixDef_73 δ⁻¹.1), aux_sym_225]
    simp only [mul_assoc, ← mul_assoc (matrixDef_73 δ⁻¹.1) (matrixDef_73 δ.1), aux_eq_lem_446, one_mul]
  · show _ * (matrixDef_73 (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (matrixDef_73 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem aux_lem_173 {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_sym_204 H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero aux_sym_7635.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le aux_sym_4725), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem aux_sym_1814 {D : AuxStruct54} {B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {y : aux_sym_3583 D.n ℝ}
    (h : aux_sym_8690 D l r τ B q) (fx : ∀ v, aux_sym_1372 l *ᵥ v = v) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (v : aux_sym_3583 D.n ℝ) :
    aux_sym_822 (τ y) * aux_sym_3178 r v * aux_sym_822 (τ y) = aux_sym_3178 r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← aux_eq_lem_3631 h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact aux_lem_2973 ((aux_lem_18853 g).1 _ (aux_sym_178 h hy)).1 (aux_eq_lem_3631 h hy (fx v))

end aux_sym_4729.B.AuxNs1202
