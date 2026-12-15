module
public import Proofs.ArtinGalois.TensorLiouvilleNs90Conj
public import Proofs.PolynomialRings.MatrixLinearNs1844Bij

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem SumSumStruct {E L : Type} [Field E] [Field L] [Algebra E L] {g p : ℕ}
    (lam : Fin p → Fin g → E) (x : Fin g → L) (hx : ∀ b, ∑ a, lam b a • x a = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (y : ι → Fin g → E), (∀ j b, ∑ a, lam b a * y j a = 0) ∧
      x = ∑ j, c j • fun a => algebraMap E L (y j a) := by
  classical
  let B := Module.Basis.ofVectorSpace E L
  let s := Finset.univ.biUnion fun a => (B.repr (x a)).support
  refine ⟨s, inferInstance, fun j => B j, fun j a => B.repr (x a) j, fun j b => ?_, ?_⟩
  · have h := congrArg (fun u => B.repr u j) (hx b)
    simpa [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] using h
  · funext a
    have hs : (B.repr (x a)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun a => (B.repr (x a)).support) (Finset.mem_univ a)
    conv_lhs => rw [← B.linearCombination_repr (x a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs (fun i c => c • B i) (fun i _ => zero_smul E (B i))]
    rw [Finset.sum_apply, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def, mul_comm]

theorem matrix_linear_prop_of_sum_lem_78 (h_step_hyp_57458 : ArtinGaloisNs2518) (S : MatrixLinearNs708) {Ω₁ : Type} [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {n p : ℕ} (hn : 0 < n)
    (lam : Fin p → Fin S.ω.g → S.E) (ArtinGaloisNs1088 : Fin n → S.G.CoreArithmeticNs62 Ω₁)
    (hframe : ∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, lam b a * v a = 0) ↔
      ∃ D : Derivation S.E Ω₁ Ω₁, S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ⟨0, hn⟩) = fun a => algebraMap S.E Ω₁ (v a))
    {q : ℕ} (e : Fin q → Fin n × Fin p → Ω₁) (h_step_hyp_18852 : Fin q → Fin n × Fin p)
    (h_mem_hyp_2844 : ∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a))
    (h_mem_hyp_2074 : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a), v = ∑ t, v (h_step_hyp_18852 t) • e t)
    (z : Ω₁) (hz : ∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, lam b a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ⟨0, hn⟩) a = 0) → D z = 0) :
    IsAlgebraic (gen fun h_step_hyp_49510 : Fin q × (Fin n × Fin p) => e h_step_hyp_49510.1 h_step_hyp_49510.2) z := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin n × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [TensorLiouvilleNs90.artin_galois_eq_lem_9202, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [TensorLiouvilleNs90.artin_galois_eq_lem_9604, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hW : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
      ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a), ∃ D, W D = v := by
    intro v core_arithmetic_eq_lem_15176
    change v ∈ Submodule.span Ω₁ (Set.range W) at core_arithmetic_eq_lem_15176
    rw [← LinearMap.coe_range, Submodule.span_eq] at core_arithmetic_eq_lem_15176
    exact core_arithmetic_eq_lem_15176
  obtain ⟨Y, h_le_hyp_11368, h_mem_hyp_2592⟩ := h_step_hyp_57458 S Ω₁ n p ArtinGaloisNs1088 lam
  have h_step_hyp_19808 : ∀ y ∈ Y, IsAlgebraic (gen fun h_step_hyp_49510 : Fin q × (Fin n × Fin p) => e h_step_hyp_49510.1 h_step_hyp_49510.2) y := by
    intro y hy
    refine polynomial_rings_prop_lem_1008 _ y fun s hs => h_le_hyp_11368 s (fun D => ?_) y hy
    have hsum := h_mem_hyp_2074 (W D) (Submodule.subset_span ⟨D, rfl⟩)
    obtain ⟨D', hD'⟩ := hW (∑ t, s (W D (h_step_hyp_18852 t)) • e t)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_mem_hyp_2844 t))
    refine ⟨D', ?_⟩
    funext i
    change s (W D i) = W D' i
    rw [hD']
    conv_lhs => rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hs (t, i)]
  have h_step_hyp_9594 : ∀ (D : Derivation S.E Ω₁ Ω₁) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i0) a = algebraMap S.E Ω₁ (v b)) → ∀ b, v b = 0 := by
    intro D v core_arithmetic_eq_lem_15176 b
    obtain ⟨u', hu'⟩ := TensorLiouvilleNs90.sum_eq_lem_2022 lam v (S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i0)) core_arithmetic_eq_lem_15176
    have hk : ∀ b, ∑ a, lam b a • (S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i0) a - algebraMap S.E Ω₁ (u' a)) = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E Ω₁ (u' a) = algebraMap S.E Ω₁ (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, core_arithmetic_eq_lem_15176 b, h1, sub_self]
    obtain ⟨ι, _, c, y, hy, hxy⟩ :=
      SumSumStruct lam (fun a => S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i0) a - algebraMap S.E Ω₁ (u' a)) hk
    choose MatrixLinearNs1910 h_norm_hyp_46 using fun j => (hframe (y j)).1 (hy j)
    have hconst : S.artinGaloisDef_1510 (D - ∑ j, c j • MatrixLinearNs1910 j) (ArtinGaloisNs1088 i0) = fun a => algebraMap S.E Ω₁ (u' a) := by
      change TensorLiouvilleNs90.artinGaloisDef_1266 S (ArtinGaloisNs1088 i0) (D - ∑ j, c j • MatrixLinearNs1910 j) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i0) - ∑ j, c j • S.artinGaloisDef_1510 (MatrixLinearNs1910 j) (ArtinGaloisNs1088 i0) = _
      simp only [h_norm_hyp_46]
      funext a
      have h := congrFun hxy a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h ⊢
      linear_combination h
    rw [← hu' b]
    exact (hframe u').2 ⟨_, hconst⟩ b
  have hμ : ∀ b, ∀ v : Fin n × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E Ω₁ (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h_step_hyp_9594 D (fun b' => v (i0, b')) (fun b' => congrFun hD (i0, b')) b
  choose N tb yb halg hrep using fun b => h_mem_hyp_2592 _ (hμ b)
  set coreArithmeticDef_378 := fun h_step_hyp_49510 : Fin q × (Fin n × Fin p) => e h_step_hyp_49510.1 h_step_hyp_49510.2
  have : CharZero (gen coreArithmeticDef_378) := charZero_of_injective_algebraMap (algebraMap ℚ (gen coreArithmeticDef_378)).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine MatrixLinearNs1930.matrix_linear_prop_lem_2136 fun D => ?_
  have hE : ∀ c : S.E, D (algebraMap S.E Ω₁ c) = 0 := fun c =>
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D
      (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := Ω₁)).tower_top (gen coreArithmeticDef_378))
  let D' : Derivation S.E Ω₁ Ω₁ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hE, smul_zero, add_zero,
          smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have h_mem_hyp_2608 : ∀ y ∈ (Y : Set Ω₁), D' y = 0 := fun y hy => MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D (h_step_hyp_19808 y hy)
  have hy0 : ∀ b j, D' (yb b j) = 0 := fun b j =>
    MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D' h_mem_hyp_2608 (halg b j).2
  refine hz D' fun b => ?_
  have h := hrep b D'
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  simp [hy0]

end Corollaries.LogCotangent.MatrixLinearNs1844
