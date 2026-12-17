module
public import Proofs.Galois.GaloisIntermediateFieldDerivationEq3
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly103

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem alg_hom_sum_eq_zero_lem_2 {E L : Type} [Field E] [Field L] [Algebra E L] {g p : ℕ}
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

theorem of_derivation_submodule_lem_2 (h_step_50854 : AuxNs5537) (S : AuxNs1802) {Ω₁ : Type} [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {n p : ℕ} (hn : 0 < n)
    (lam : Fin p → Fin S.ω.g → S.E) (aux_sym_3628 : Fin n → S.G.AuxStruct13 Ω₁)
    (hframe : ∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, lam b a * v a = 0) ↔
      ∃ D : Derivation S.E Ω₁ Ω₁, S.derivationDef_128 D (aux_sym_3628 ⟨0, hn⟩) = fun a => algebraMap S.E Ω₁ (v a))
    {q : ℕ} (e : Fin q → Fin n × Fin p → Ω₁) (h_step_16659 : Fin q → Fin n × Fin p)
    (h_step_36868 : ∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a))
    (h_step_26873 : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a), v = ∑ t, v (h_step_16659 t) • e t)
    (z : Ω₁) (hz : ∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, lam b a • S.derivationDef_128 D (aux_sym_3628 ⟨0, hn⟩) a = 0) → D z = 0) :
    IsAlgebraic (gen fun h_step_43831 : Fin q × (Fin n × Fin p) => e h_step_43831.1 h_step_43831.2) z := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin n × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [AuxNs2606.eq_of_derivation_lem_697, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [AuxNs2606.eq_of_derivation_lem_734, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have hW : ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
      ∑ a, lam ib.2 a • S.derivationDef_128 D (aux_sym_3628 ib.1) a), ∃ D, W D = v := by
    intro v aux_sym_6589
    change v ∈ Submodule.span Ω₁ (Set.range W) at aux_sym_6589
    rw [← LinearMap.coe_range, Submodule.span_eq] at aux_sym_6589
    exact aux_sym_6589
  obtain ⟨Y, h_step_40752, h_step_33477⟩ := h_step_50854 S Ω₁ n p aux_sym_3628 lam
  have h_step_17531 : ∀ y ∈ Y, IsAlgebraic (gen fun h_step_43831 : Fin q × (Fin n × Fin p) => e h_step_43831.1 h_step_43831.2) y := by
    intro y hy
    refine of_ring_hom_lem_114 _ y fun s hs => h_step_40752 s (fun D => ?_) y hy
    have hsum := h_step_26873 (W D) (Submodule.subset_span ⟨D, rfl⟩)
    obtain ⟨D', hD'⟩ := hW (∑ t, s (W D (h_step_16659 t)) • e t)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_step_36868 t))
    refine ⟨D', ?_⟩
    funext i
    change s (W D i) = W D' i
    rw [hD']
    conv_lhs => rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hs (t, i)]
  have h_step_8435 : ∀ (D : Derivation S.E Ω₁ Ω₁) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.derivationDef_128 D (aux_sym_3628 i0) a = algebraMap S.E Ω₁ (v b)) → ∀ b, v b = 0 := by
    intro D v aux_sym_6589 b
    obtain ⟨u', hu'⟩ := AuxNs2606.sum_eq_of_alg_hom_lem_5 lam v (S.derivationDef_128 D (aux_sym_3628 i0)) aux_sym_6589
    have hk : ∀ b, ∑ a, lam b a • (S.derivationDef_128 D (aux_sym_3628 i0) a - algebraMap S.E Ω₁ (u' a)) = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E Ω₁ (u' a) = algebraMap S.E Ω₁ (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, aux_sym_6589 b, h1, sub_self]
    obtain ⟨ι, _, c, y, hy, hxy⟩ :=
      alg_hom_sum_eq_zero_lem_2 lam (fun a => S.derivationDef_128 D (aux_sym_3628 i0) a - algebraMap S.E Ω₁ (u' a)) hk
    choose aux_sym_7535 h_step_17915 using fun j => (hframe (y j)).1 (hy j)
    have hconst : S.derivationDef_128 (D - ∑ j, c j • aux_sym_7535 j) (aux_sym_3628 i0) = fun a => algebraMap S.E Ω₁ (u' a) := by
      change AuxNs2606.derivationLinearMapDef_9 S (aux_sym_3628 i0) (D - ∑ j, c j • aux_sym_7535 j) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.derivationDef_128 D (aux_sym_3628 i0) - ∑ j, c j • S.derivationDef_128 (aux_sym_7535 j) (aux_sym_3628 i0) = _
      simp only [h_step_17915]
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
    exact h_step_8435 D (fun b' => v (i0, b')) (fun b' => congrFun hD (i0, b')) b
  choose N tb yb halg hrep using fun b => h_step_33477 _ (hμ b)
  set aux_sym_1443 := fun h_step_43831 : Fin q × (Fin n × Fin p) => e h_step_43831.1 h_step_43831.2
  have : CharZero (gen aux_sym_1443) := charZero_of_injective_algebraMap (algebraMap ℚ (gen aux_sym_1443)).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine IntermediateFieldDerivationNs38.of_derivation_lem_247 fun D => ?_
  have hE : ∀ c : S.E, D (algebraMap S.E Ω₁ c) = 0 := fun c =>
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D
      (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap (A := Ω₁)).tower_top (gen aux_sym_1443))
  let D' : Derivation S.E Ω₁ Ω₁ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hE, smul_zero, add_zero,
          smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have h_step_33655 : ∀ y ∈ (Y : Set Ω₁), D' y = 0 := fun y hy => IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D (h_step_17531 y hy)
  have hy0 : ∀ b j, D' (yb b j) = 0 := fun b j =>
    IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D' h_step_33655 (halg b j).2
  refine hz D' fun b => ?_
  have h := hrep b D'
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  simp [hy0]

end AuxNs3019.AuxNs3294.AuxNs4625
