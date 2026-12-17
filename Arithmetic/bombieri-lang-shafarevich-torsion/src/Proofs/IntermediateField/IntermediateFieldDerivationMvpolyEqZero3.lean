import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq3
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_4033.AuxNs6644

namespace aux_sym_7646

namespace AuxNs5713

theorem aux_lem_23551 {n p : ℕ} {σ k L J : Type} [Field k] [Field L] [Algebra k L] [Finite J] (τ : Fin p → L)
    (F : MvPolynomial σ L) (h : J → GL (Fin n) L) : ∃ (E : IntermediateField k L) (τ₀ : Fin p → E)
      (F₀ : MvPolynomial σ E) (h₀ : J → GL (Fin n) E), (∀ a, algebraMap E L (τ₀ a) = τ a) ∧
      map (algebraMap E L) F₀ = F ∧ (∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val) ∧
      (⊤ : IntermediateField k E).FG ∧ ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → (∀ α, D (F.coeff α) = 0) →
        (∀ j i i', D ((h j).val i i') = 0) → ∀ y : E, D (algebraMap E L y) = 0 := by
  classical
  let S : Set L := (Set.range τ ∪ (fun α => F.coeff α) '' F.support) ∪
    Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2
  have hS : S.Finite := ((Set.finite_range _).union (F.support.finite_toSet.image _)).union (Set.finite_range _)
  have sub := IntermediateField.subset_adjoin k S
  have m1 : ∀ α, F.coeff α ∈ IntermediateField.adjoin k S := fun α => by
    by_cases hα : α ∈ F.support
    · exact sub (Or.inl (Or.inr ⟨α, hα, rfl⟩))
    · rw [notMem_support_iff.1 hα]
      exact zero_mem _
  let M : J → Matrix (Fin n) (Fin n) (IntermediateField.adjoin k S) := fun j =>
    Matrix.of fun i i' => ⟨(h j).val i i', sub (Or.inr ⟨(j, i, i'), rfl⟩)⟩
  have hM : ∀ j, (M j).map (algebraMap _ L) = (h j).val := fun j => by
    ext i i'
    rfl
  have aux_sym_6395 : ∀ j, (M j).det ≠ 0 := fun j h0 => by
    have := RingHom.map_det (algebraMap _ L) (M j)
    rw [h0, map_zero, RingHom.mapMatrix_apply, hM] at this
    exact (Matrix.isUnits_det_units (h j)).ne_zero this.symm
  refine ⟨IntermediateField.adjoin k S, fun a => ⟨τ a, sub (Or.inl (Or.inl ⟨a, rfl⟩))⟩,
    ∑ α ∈ F.support, monomial α ⟨F.coeff α, m1 α⟩, fun j => Matrix.GeneralLinearGroup.mkOfDetNeZero (M j) (aux_sym_6395 j),
    fun _ => rfl, ?_, hM, ?_, fun D h1 h2 h3 y => eq_zero_of_intermediate_field_derivation_lem_7 S D ?_ y y.2⟩
  · rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_monomial]
    rfl
  · exact IntermediateField.fg_top_iff.2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite hS))
  · rintro s ((⟨a, rfl⟩ | ⟨α, _, rfl⟩) | ⟨x, rfl⟩)
    · exact h1 a
    · exact h2 α
    · exact h3 _ _ _

theorem aux_decl_21 (aux_sym_2758 : auxDef_9113) (aux_sym_6682 : derivationMvpolyMatrixDef_5) (aux_sym_572 : intermediateFieldDerivationAlgHomDef_6) (co : Core) (r n n' d a₀ b₀ : ℕ) (c : ℝ)
    (θ : aux_sym_318 n (AuxStruct7 r n d)) (𝒞 : aux_sym_371 r n n' d a₀ b₀ θ) (im : ComplexNormStruct3 n' d a₀ b₀ c θ) (p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : aux_sym_6570 r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : aux_sym_6570 r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hp : 0 < p) (aux_sym_5436 : AlgebraicIndependent k τ)
    (aux_sym_10448 : 𝒞.P L F)
    (aux_sym_6944 : ∀ (D : Derivation k L L) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * aux_sym_62 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, AuxNs6688 (n - (n' + 1)) d O (aux_sym_6299 (h j).val F) → ∃ (α : Fin p → aux_sym_384 r n →₀ ℕ) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * aux_sym_62 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((aux_sym_6299 (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨e⟩ := aux_sym_2758 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (aux_sym_572 k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have h_step_40874 : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := aux_lem_9074 h_step_40874 fun y => ((aux_sym_572 k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (aux_sym_572 k E).2.1 p τ₀ h_step_40874
  have h_step_49966 : 𝒞.P E F₀ := (𝒞.field E L (algebraMap E L) F₀).1 (by rwa [hF])
  have ho := (𝒞.basic L F aux_sym_10448).1
  have h_step_48948 := (𝒞.basic E F₀ h_step_49966).1
  have mp := fun P : aux_sym_6570 r n E => (aux_sym_6682 r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : aux_sym_6570 r n E), auxDef_4469 d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (mvpolyRingHomCoeffDef (map (algebraMap E L) P) (e.φ l)) = 1) → AuxNs6688 (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_eq_of_ring_hom_lem_4 O _ _ hl
  have h_step_41309 : ∀ (D : Derivation k E E) Y, derivationCoeffSumDef D F₀ = mvpolyMatrixSumDef_6 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derivationCoeffSumDef D' F = map (algebraMap E L) (derivationCoeffSumDef D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((aux_sym_6682 r n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((aux_sym_6682 r n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, aux_sym_6944 D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co r n n' d a₀ b₀ c θ 𝒞 im p k E J τ₀ δ F₀ h₀ hp fg tb hδ h_step_49966 h_step_41309
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have h_step_26703 : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ h_step_26703 i
  have e1 : algebraMap E L (s * aux_sym_62 τ₀ i) = algebraMap E L s * aux_sym_62 τ i := by
    rw [map_mul, aux_eq_lem_5156, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact aux_lem_27406 O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (aux_sym_6299 (h₀ j).val F₀) = aux_sym_6299 (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((aux_sym_6682 r n L F).2.2.2.1 d ho).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ (((aux_sym_6682 r n E F₀).2.2.2.1 d h_step_48948).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((aux_sym_6299 (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact aux_lem_27406 O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end AuxNs5713

theorem aux_lem_31274 : AuxStruct206 → auxDef_9113 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → Core → derivationMatrixDetDef_9 := by
  intro aux_sym_6199 aux_sym_2758 aux_sym_572 co r n n' d a₀ b₀ c θ 𝒞 im p k L J _ _ _ _ _ τ F h hp aux_sym_5436 aux_sym_10448 aux_sym_6944 gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := AuxNs5713.aux_lem_23551 (k := k) τ F h
  refine AuxNs5713.aux_decl_21 aux_sym_2758 aux_sym_6199.aux_sym_6299 aux_sym_572 co r n n' d a₀ b₀ c θ 𝒞 im p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hp aux_sym_5436 aux_sym_10448 aux_sym_6944 fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((aux_sym_6199.aux_sym_6299 r n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end aux_sym_7646
