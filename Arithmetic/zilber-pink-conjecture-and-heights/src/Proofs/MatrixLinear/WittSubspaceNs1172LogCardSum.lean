import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.LinearRecurrence.KCoreArithmeticNs90
import Proofs.MatrixLinear.LTPrime224

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K Module
open PolynomialRingsNs606 (CoreArithmeticNs2466 matrix_linear_prop_lem_2132)

section
open LieAlgebra LieModule LieAlgebra.IsKilling
variable {K 𝔤 : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
  (H : LieSubalgebra K 𝔤) [H.IsCartanSubalgebra]
theorem log_card_sum_le_lem (α β : Weight K H 𝔤) (h : α.IsNonZero) : chainLength α β ≤ finrank K 𝔤 := by
  classical
  obtain ⟨t, ht : α t ≠ 0⟩ := Function.ne_iff.1 h
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → H → K := fun k => (k : ℤ) • (α : H → K) + β
  have i : Function.Injective f := fun a b e => Subtype.ext (smul_left_injective ℤ ht (congrFun (add_right_cancel e) t))
  have d : iSupIndep fun k => (genWeightSpace 𝔤 (f k)).toSubmodule :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace K H 𝔤)).comp i
  have z : ∀ k, (genWeightSpace 𝔤 (f k)).toSubmodule ≠ ⊥ := fun k => by
    have := (rootSpace_zsmul_add_ne_bot_iff α β h k).2 ⟨(Finset.mem_Icc.1 k.2).2, neg_le.1 (Finset.mem_Icc.1 k.2).1⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have k := d.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv z), Fintype.card_coe, Int.card_Icc] at k
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega
theorem InjMvpolyPolyStruct : ∃ (m : ℕ) (z : Fin m → 𝔤) (α : Fin m → H →ₗ[K] K) (matrix_linear_eq_lem_8260 : Fin m → Fin m) (A : Fin m → Fin m → ℤ) (c : Fin m → H),
    Function.Injective α ∧ (∀ W : Submodule K 𝔤, H.toSubmodule ≤ W → (∀ i, z i ∈ W) → ∀ y, y ∈ W) ∧ ∀ i,
      (∀ s : H, ⁅s.1, z i⁆ = α i s • z i) ∧ α (matrix_linear_eq_lem_8260 i) = -α i ∧ ⁅z i, z (matrix_linear_eq_lem_8260 i)⁆ = c i ∧ A i i = 2 ∧
        ∀ j, α j (c i) = A i j ∧ |A i j| ≤ finrank K 𝔤 := by
  choose x x1 core_arithmetic_le_lem_5742 using fun α : Weight K H 𝔤 => α.exists_ne_zero
  have l : ∀ α : Weight K H 𝔤, α.IsNonZero → ∀ y ∈ rootSpace H α, ∃ t : K, t • x α = y := fun α h y m =>
    ((finrank_eq_one_iff_of_nonzero' (⟨x α, x1 α⟩ : rootSpace H α) fun e => core_arithmetic_le_lem_5742 α (congrArg Subtype.val e)).1
      (finrank_rootSpace_eq_one α h) ⟨y, m⟩).imp fun t e => congrArg Subtype.val e
  choose! t ht using fun (α : Weight K H 𝔤) (h : α.IsNonZero) => show ∃ t : K, t • ⁅x α, x (-α)⁆ = coroot α by
    obtain ⟨_, e, f, s, p, q⟩ := exists_isSl2Triple_of_weight_isNonZero h
    obtain rfl := s.h_eq_coroot h p q
    obtain ⟨a, rfl⟩ := l α h e p
    obtain ⟨b, rfl⟩ := l (-α) h.neg f q
    exact ⟨a * b, by rw [← s.lie_e_f, smul_lie, lie_smul, mul_smul]⟩
  have c0 : ∀ α : Weight K H 𝔤, α.IsNonZero → t α • ⁅x α, x (-α)⁆ ≠ 0 := fun α h e =>
    h (coroot_eq_zero_iff.1 (Subtype.ext ((ht α h).symm.trans e)))
  have mkPlacedTensor : ∀ α : Weight K H 𝔤, α.IsNonZero → t (-α) = t α := fun α h => smul_left_injective K (right_ne_zero_of_smul (c0 α h)) (by
    have := ht _ h.neg
    rw [neg_neg, ← lie_skew, smul_neg, coroot_neg, NegMemClass.coe_neg, neg_inj] at this
    exact this.trans (ht α h).symm)
  choose r hr using IsAlgClosed.exists_eq_mul_self (k := K)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {α : Weight K H 𝔤 // α.IsNonZero}
  refine ⟨m, fun i => r (t (e.symm i)) • x (e.symm i), fun i => (e.symm i).1.toLinear, fun i => e ⟨-e.symm i, (e.symm i).2.neg⟩,
    fun i j => chainLength (e.symm i).1 (e.symm j).1 - 2 * chainTopCoeff (e.symm i).1 (e.symm j).1, fun i => coroot (e.symm i).1,
    fun i j k => e.symm.injective (Subtype.ext (Weight.ext fun s => LinearMap.congr_fun k s)), fun W p q y => ?_, fun i => ?_⟩
  · have : y ∈ (⨆ α : Weight K H 𝔤, genWeightSpace 𝔤 α).toSubmodule := (iSup_genWeightSpace_eq_top' K H 𝔤).symm ▸ trivial
    rw [LieSubmodule.iSup_toSubmodule] at this
    refine iSup_le (a := W) (fun α y k => ?_) this
    by_cases h : α.IsZero
    · exact p ((rootSpace_zero_eq K 𝔤 H).le (h.eq ▸ k :))
    · obtain ⟨a, rfl⟩ := l α h y k
      have := q (e ⟨α, h⟩)
      simp only [e.symm_apply_apply] at this
      exact W.smul_mem a ((W.smul_mem_iff fun z => left_ne_zero_of_smul (c0 α h) (by rw [hr (t α), z, mul_zero])).1 this)
  simp only [e.symm_apply_apply]
  obtain ⟨α, h⟩ := e.symm i
  dsimp only
  refine ⟨fun s => lie_eq_smul_of_mem_rootSpace (Submodule.smul_mem _ _ (x1 α)) s, rfl, by
    rw [smul_lie, lie_smul, mkPlacedTensor α h, smul_smul, ← hr, ht α h], Int.cast_injective (α := K)
      ((apply_coroot_eq_cast' α α).symm.trans ((root_apply_coroot h).trans Int.cast_two.symm)),
    fun j => ⟨apply_coroot_eq_cast' α _, ?_⟩⟩
  have := log_card_sum_le_lem H α (e.symm j).1 h
  have := chainTopCoeff_le_chainLength α (e.symm j).1
  rw [abs_le]; constructor <;> omega
omit H
theorem matrix_linear_prop_lem_218 (a : 𝔤) (d : ∀ x : 𝔤, ⁅a, ⁅a, x⁆⁆ = 0 → ⁅a, x⁆ = 0) : ∃ T : Submodule K 𝔤, (∀ s ∈ T, ⁅a, s⁆ = 0 ∧ ∀ t ∈ T, ⁅s, t⁆ = 0) ∧
    ∀ x : 𝔤, (∀ t ∈ T, ⁅x, t⁆ ∈ T) → x ∈ T := by
  let Z : LieSubalgebra K 𝔤 := ⟨LinearMap.ker (LieAlgebra.ad K 𝔤 a), fun {x y} (p : ⁅a, x⁆ = 0) (q : ⁅a, y⁆ = 0) =>
    show ⁅a, ⁅x, y⁆⁆ = 0 by rw [leibniz_lie, p, q, zero_lie, lie_zero, add_zero]⟩
  obtain ⟨H, h⟩ : ∃ H : LieSubalgebra K Z, H.IsCartanSubalgebra := (exists_isCartanSubalgebra_engel K Z).elim fun _ h => ⟨_, h⟩
  have m : ∀ x : Z, x.1 ∈ (Z.incl.comp H.incl).range ↔ x ∈ H := fun x =>
    ⟨fun ⟨y, e⟩ => (Subtype.ext e : y.1 = x) ▸ y.2, fun k => ⟨⟨x, k⟩, rfl⟩⟩
  have z : ∀ s ∈ (Z.incl.comp H.incl).range, ⁅a, s⁆ = 0 := fun s ⟨y, e⟩ => e ▸ y.1.2
  have k : ∀ x : Z, (∀ t ∈ (Z.incl.comp H.incl).range, ⁅x.1, t⁆ ∈ (Z.incl.comp H.incl).range) → x.1 ∈ (Z.incl.comp H.incl).range :=
    fun x p => (m x).2 (h.self_normalizing.le ((H.mem_normalizer_iff x).2 fun y q => (m _).1 (p _ ((m y).2 q))))
  replace k : ∀ x : 𝔤, (∀ t ∈ (Z.incl.comp H.incl).range, ⁅x, t⁆ ∈ (Z.incl.comp H.incl).range) → x ∈ (Z.incl.comp H.incl).range :=
    fun x p => k ⟨x, d x (by
      rw [← lie_skew a x, lie_neg, z _ (p a (k ⟨a, lie_self a⟩ fun t q => (z t q).symm ▸ zero_mem _)), neg_zero])⟩ p
  have : (Z.incl.comp H.incl).range.IsCartanSubalgebra := ⟨LieHom.isNilpotent_range _, le_antisymm
    (fun x p => k x ((LieSubalgebra.mem_normalizer_iff _ x).1 p)) (LieSubalgebra.le_normalizer _)⟩
  exact ⟨(Z.incl.comp H.incl).range.toSubmodule, fun s p => ⟨z s p, fun t q => congrArg Subtype.val
    (trivial_lie_zero _ (Z.incl.comp H.incl).range (⟨s, p⟩ : (Z.incl.comp H.incl).range) ⟨t, q⟩)⟩, k⟩
end

theorem artin_galois_exists_of_prod_lem {n : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {a : IsPolynomialRingsEqPred490 n ℂ} (d : PolynomialRingsNs64 (ad L ℂ a)) : ∃ T : CoreArithmeticNs2466 n ℂ,
    (∀ s ∈ T, ad L ℂ a *ᵥ s = 0 ∧ ∀ t ∈ T, ad L ℂ s *ᵥ t = 0) ∧ matrix_linear_prop_lem_2132 L T ≤ T := by
  letI := primeDef_224 L ℂ; letI := la L ℂ
  have := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  obtain ⟨M, -, k⟩ := d.core_arithmetic_eq_lem_90 0
  simp only [zero_smul, sub_zero] at k
  exact (matrix_linear_prop_lem_218 (K := ℂ) a fun x e => (k x).symm.trans ((congrArg (M *ᵥ ·) e).trans (mulVec_zero M))).imp
    fun T p => ⟨p.1, fun x q => p.2 x (submodule_iff_lem_76.1 q)⟩
theorem inj_exists_lem_44 : IsArtinGaloisEqZeroPred := by
  intro n L K _ _ _ T ⟨J, matrix_eq_zero_lem_168⟩ matrixLinearDef_184 linear_recurrence_exists_of_matrix_lem_4
  obtain ⟨m, z, α, matrix_linear_eq_lem_8260, A, c, h1, h2, h3⟩ : ∃ (m : ℕ) (z : Fin m → IsPolynomialRingsEqPred490 n K) (α : Fin m → T →ₗ[K] K) (matrix_linear_eq_lem_8260 : Fin m → Fin m)
      (A : Fin m → Fin m → ℤ) (c : Fin m → T), Function.Injective α ∧ (∀ W, T ≤ W → (∀ i, z i ∈ W) → ∀ y, y ∈ W) ∧ ∀ i,
      (∀ s : T, ad L K s *ᵥ z i = α i s • z i) ∧ α (matrix_linear_eq_lem_8260 i) = -α i ∧ ad L K (z i) *ᵥ z (matrix_linear_eq_lem_8260 i) = c i ∧ A i i = 2 ∧
        ∀ j, α j (c i) = A i j ∧ |A i j| ≤ finrank K (IsPolynomialRingsEqPred490 n K) := by
    letI := primeDef_224 L K; letI := la L K
    have := matrix_linear_eq_lem_12496 L K matrix_eq_zero_lem_168
    let H : LieSubalgebra K (IsPolynomialRingsEqPred490 n K) := ⟨T, fun {x y} p q => Set.mem_of_eq_of_mem (matrixLinearDef_184 x p y q) T.zero_mem⟩
    have : IsLieAbelian H := ⟨fun x y => Subtype.ext (matrixLinearDef_184 x x.2 y y.2)⟩
    have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun x m => linear_recurrence_exists_of_matrix_lem_4 (submodule_iff_lem_76.2 ((H.mem_normalizer_iff x).1 m)))
      H.le_normalizer⟩
    exact InjMvpolyPolyStruct H
  rw [finrank_fin_fun] at h3
  choose e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 using h3
  choose β hβ using fun i => (α i).exists_extend
  replace hβ : ∀ i (s : T), β i s = α i s := fun i => LinearMap.congr_fun (hβ i)
  have two : ∀ i, α i (c i) ≠ 0 := fun i => by rw [(matrix_linear_eq_lem_8308 i i).1, matrix_linear_eq_lem_662, Int.cast_two]; exact two_ne_zero
  have matrix_linear_le_lem_2040 : ∀ i, ∀ s ∈ T, absSumDef_12 L (z i) s = 0 := fun i s p => mul_left_cancel₀ (two i) (by
    rw [← smul_eq_mul, ← LinearMap.map_smul₂, ← e1, matrix_linear_eq_lem_1504, matrixLinearDef_184 _ (c i).2 s p, map_zero, neg_zero, mul_zero])
  have polynomial_rings_le_lem_1078 : ∀ i j, i ≠ j → absSumDef_12 L (z (matrix_linear_eq_lem_8260 i)) (z j) = 0 := fun i j k => by_contra fun q => k (h1 (LinearMap.ext fun s =>
    mul_right_cancel₀ q (by
      have := matrix_linear_eq_lem_1504 (L := L) s (z (matrix_linear_eq_lem_8260 i)) (z j)
      rwa [e1, e1, e2, LinearMap.map_smul₂, map_smul, LinearMap.neg_apply, neg_smul, neg_inj] at this)))
  have core_arithmetic_le_lem_1400 : ∀ i, absSumDef_12 L (z (matrix_linear_eq_lem_8260 i)) (z i) ≠ 0 := fun i q => two i (by
    rw [show c i = 0 from Subtype.ext ((matrix_linear_eq_lem_9940 i).symm.trans (by
      rw [linear_recurrence_eq_zero_lem_42 matrix_eq_zero_lem_168 (h2 (LinearMap.ker (absSumDef_12 L (z (matrix_linear_eq_lem_8260 i)))) (matrix_linear_le_lem_2040 _) fun j => (eq_or_ne i j).elim (fun e => e ▸ q) (polynomial_rings_le_lem_1078 i j)),
        mulVec_zero]; rfl)), map_zero])
  obtain ⟨π, hπ⟩ : ∃ π : Fin m → CoreArithmeticNs1920 n K, ∀ i y, π i *ᵥ y = absSumDef_12 L (z (matrix_linear_eq_lem_8260 i)) y • (absSumDef_12 L (z (matrix_linear_eq_lem_8260 i)) (z i))⁻¹ • z i :=
    ⟨fun i => LinearMap.toMatrix' ((absSumDef_12 L (z (matrix_linear_eq_lem_8260 i))).smulRight _), fun i y => LinearMap.toMatrix'_mulVec _ y⟩
  have p1 : ∀ i, π i *ᵥ z i = z i := fun i => by rw [hπ, smul_inv_smul₀ (core_arithmetic_le_lem_1400 i)]
  have p2 : ∀ i j, j ≠ i → π j *ᵥ z i = 0 := fun i j k => by rw [hπ, polynomial_rings_le_lem_1078 j i k, zero_smul]
  have core_arithmetic_ne_zero_lem_70 : ∀ i, ∀ s ∈ T, π i *ᵥ s = 0 := fun i s p => by rw [hπ, matrix_linear_le_lem_2040 _ s p, zero_smul]
  have q : ∀ y, y ∈ T.comap (1 - ∑ i, π i).mulVecLin ↔ y - ∑ i, π i *ᵥ y ∈ T := fun y => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec, sum_mulVec]
  exact ⟨⟨m, z, π, β, matrix_linear_eq_lem_8260, A, fun y => ⟨(q y).1 (h2 _ (fun s p => (q s).2 (by simpa [core_arithmetic_ne_zero_lem_70 _ s p] using p)) (fun i => (q _).2 (by
    rw [Fintype.sum_eq_single i (p2 i), p1, sub_self]; exact zero_mem _)) y), fun i => Submodule.mem_span_singleton.2
      ⟨_, (mul_smul _ _ _).trans (hπ i y).symm⟩⟩, fun i => ⟨fun e => core_arithmetic_le_lem_1400 i (by rw [e, map_zero]), p1 i, p2 i, core_arithmetic_ne_zero_lem_70 i⟩,
    fun s p => ⟨matrixLinearDef_184 s p, fun i => ⟨hβ i ⟨s, p⟩ ▸ e1 i ⟨s, p⟩, by rw [hβ _ ⟨s, p⟩, hβ _ ⟨s, p⟩, e2]; rfl⟩⟩,
    fun i j k => h1 (LinearMap.ext fun s => by rw [← hβ, ← hβ, k s s.2]),
    fun i => (matrix_linear_eq_lem_9940 i).symm ▸ ⟨(c i).2, matrix_linear_eq_lem_662 i, fun j => (hβ j _).symm ▸ matrix_linear_eq_lem_8308 i j⟩⟩⟩

end PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
