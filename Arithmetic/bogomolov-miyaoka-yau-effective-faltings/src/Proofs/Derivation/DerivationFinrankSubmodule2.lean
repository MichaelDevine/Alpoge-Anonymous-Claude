import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical TensorProduct

namespace DerivationFinrankNs

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def aux_decl_492
    (h : ∀ P : aux_sym_9762 k F, ∃! P' : aux_sym_9762 k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : aux_sym_9762 k F) : aux_sym_9762 k' F' :=
  (h P).exists.choose

variable (h : ∀ P : aux_sym_9762 k F, ∃! P' : aux_sym_9762 k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem alg_hom_comap_eq_lem_4 (P : aux_sym_9762 k F) :
    (aux_decl_492 h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem eq_of_alg_hom_comap_lem_5 {P : aux_sym_9762 k F} {P' : aux_sym_9762 k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = aux_decl_492 h P :=
  (h P).unique hP (alg_hom_comap_eq_lem_4 h P)

private theorem aux_injective_lem_146 [AuxNs699 k F] : Function.Injective (aux_decl_492 h) := by
  intro P Q hPQ
  apply aux_sym_9762.aux_eq_lem_15170
  rw [← alg_hom_comap_eq_lem_4 h P, ← alg_hom_comap_eq_lem_4 h Q, hPQ]

private noncomputable def auxDef_12094 (E : AuxNs84 k F) : AuxNs84 k' F' :=
  E.mapDomain (aux_decl_492 h)

private theorem aux_eq_lem_13652 [AuxNs699 k F] (E : AuxNs84 k F) (P : aux_sym_9762 k F) :
    auxDef_12094 h E (aux_decl_492 h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (aux_injective_lem_146 h) E P

private theorem eq_zero_of_alg_hom_comap_lem (E : AuxNs84 k F) {P' : aux_sym_9762 k' F'}
    (hP' : ∀ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') ≠ P.R) : auxDef_12094 h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (alg_hom_comap_eq_lem_4 h P)

private theorem eq_of_alg_hom_comap_lem_2 [AuxNs699 k F] (E : AuxNs84 k F) (E' : AuxNs84 k' F')
    (h1 : ∀ (P : aux_sym_9762 k F) (P' : aux_sym_9762 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : aux_sym_9762 k' F', (∀ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = auxDef_12094 h E := by
  ext P'
  by_cases hex : ∃ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, eq_of_alg_hom_comap_lem_5 h hP, aux_eq_lem_13652]
  · simp only [not_exists] at hex
    rw [h2 P' hex, eq_zero_of_alg_hom_comap_lem h E hex]

private theorem aux_eq_lem_11401 (E : AuxNs84 k F) : (auxDef_12094 h E).aux_sym_377 = E.aux_sym_377 := by
  unfold auxDef_12094 AuxNs84.aux_sym_377
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem finsupp_eq_lem_140 (E : AuxNs84 k F) (P : aux_sym_9762 k F) (n : ℤ) :
    auxDef_12094 h (E + Finsupp.single P n) = auxDef_12094 h E + Finsupp.single (aux_decl_492 h P) n := by
  unfold auxDef_12094
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) (n : ℤ) :
    AuxNs84.aux_sym_377 (Finsupp.single P n : AuxNs84 k F) = n := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

private theorem aux_le_lem_931 {D : AuxNs84 k F} (hD : 0 ≤ D) : 0 ≤ D.aux_sym_377 :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [AuxNs699 k F] [AuxNs699 k' F']

private theorem alg_hom_lem_187 (hPl : algHomComapDef_5) (hR : auxDef_6227) (hc : intermediateFieldAlgHomDef_14 k F k' F')
    {P : aux_sym_9762 k F} {P' : aux_sym_9762 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.aux_sym_61 (algebraMap F F' f) = P.aux_sym_61 f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, h_step_26621⟩ | hreg
  · have hQP : Q = P := aux_sym_9762.aux_eq_lem_15170 (hQ.symm.trans hP)
    subst hQP
    exact h_step_26621 f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem alg_hom_iff_of_comap_lem (hPl : algHomComapDef_5) (hR : auxDef_6227) (hc : intermediateFieldAlgHomDef_14 k F k' F')
    {P : aux_sym_9762 k F} {P' : aux_sym_9762 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.aux_decl_218 n (algebraMap F F' f) ↔ P.aux_decl_218 n f := by
  unfold aux_sym_9762.aux_decl_218
  rw [alg_hom_lem_187 hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem alg_hom_of_comap_lem (hPl : algHomComapDef_5) (hc : intermediateFieldAlgHomDef_14 k F k' F')
    {P' : aux_sym_9762 k' F'} (hP' : ∀ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.aux_decl_218 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem alg_hom_iff_lem_66 (hPl : algHomComapDef_5) (hR : auxDef_6227) (hc : intermediateFieldAlgHomDef_14 k F k' F')
    (hI : auxDef_4706) (E : AuxNs84 k F) (f : F) :
    algebraMap F F' f ∈ aux_sym_2217 k' (auxDef_12094 h E) ↔ f ∈ aux_sym_2217 k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (aux_decl_492 h P)
    rwa [aux_eq_lem_13652, alg_hom_iff_of_comap_lem hPl hR hc (alg_hom_comap_eq_lem_4 h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [eq_of_alg_hom_comap_lem_5 h hP, aux_eq_lem_13652,
        alg_hom_iff_of_comap_lem hPl hR hc (alg_hom_comap_eq_lem_4 h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [eq_zero_of_alg_hom_comap_lem h E hex, neg_zero]
      exact alg_hom_of_comap_lem hPl hc hex f


private theorem finrank_le_lem_14 (hPl : algHomComapDef_5) (hR : auxDef_6227) (hc : intermediateFieldAlgHomDef_14 k F k' F')
    (hI : auxDef_4706) (aux_sym_7634 : auxDef_3804) (E : AuxNs84 k F) :
    Module.finrank k (aux_sym_2217 k E) ≤ Module.finrank k' (aux_sym_2217 k' (auxDef_12094 h E)) := by
  have := aux_sym_7634 k F E
  have := aux_sym_7634 k' F' (auxDef_12094 h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] aux_sym_2217 k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (aux_sym_2217 k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ aux_sym_2217 k' (auxDef_12094 h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ aux_sym_2217 k' (auxDef_12094 h E) :=
        (alg_hom_iff_lem_66 h hPl hR hc hI E b).2 b.2
      have hab := (aux_sym_2217 k' (auxDef_12094 h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (aux_sym_2217 k' (auxDef_12094 h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem finrank_finsupp_le_lem_2 (hPl : algHomComapDef_5) (hR : auxDef_6227)
    (hc : intermediateFieldAlgHomDef_14 k F k' F') (hI : auxDef_4706) (aux_sym_7634 : auxDef_3804) (hS : finrankDef_33) (E : AuxNs84 k F)
    (P : aux_sym_9762 k F) :
    (Module.finrank k (aux_sym_2217 k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (aux_sym_2217 k E) ≤
      (Module.finrank k' (aux_sym_2217 k' (auxDef_12094 h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (aux_sym_2217 k' (auxDef_12094 h E)) := by
  have := aux_sym_7634 k F (E + Finsupp.single P 1)
  have := aux_sym_7634 k' F' (auxDef_12094 h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : auxDef_12094 h E ≤ auxDef_12094 h (E + Finsupp.single P 1) := by
    rw [finsupp_eq_lem_140]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have aux_sym_5024 := hS k F E _ hle
  rw [add_sub_cancel_left, finsupp_eq_lem_38] at aux_sym_5024
  have h_step_26193 := Submodule.finrank_mono (aux_le_lem_9854 hI hle')
  by_cases hlt : aux_sym_2217 k E < aux_sym_2217 k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : aux_sym_2217 k' (auxDef_12094 h E) < aux_sym_2217 k' (auxDef_12094 h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨aux_le_lem_9854 hI hle', algebraMap F F' f,
        (alg_hom_iff_lem_66 h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((alg_hom_iff_lem_66 h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : aux_sym_2217 k E = aux_sym_2217 k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (aux_le_lem_9854 hI hle) hlt
    rw [← heq]
    omega

private theorem aux_le_lem_6016 (hPl : algHomComapDef_5) (hR : auxDef_6227) (hc : intermediateFieldAlgHomDef_14 k F k' F')
    (hD : derivationAlgHomDef_36) (hK : auxDef_10702) (hO : derivationDef_38) (hM : auxDef_6758) (hC : algHomDef_173)
    (hP : auxDef_7035)
    (hE : auxDef_7911) (hX : derivationAlgHomFinsetDef) (aux_sym_8921 : auxDef_6064) :
    aux_sym_2928 k F ≤ aux_sym_2928 k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹AuxNs699 k F›).aux_sym_1031
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, h_step_14152⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, h_step_14152⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', h_step_14152, map_one]⟩
  have hK1 : ∀ P : aux_sym_9762 k F, Φ'.K (aux_decl_492 h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (aux_decl_492 h P).aux_sym_61 (algebraMap F F' z) = 1 := by
      rw [alg_hom_lem_187 hPl hR hc (alg_hom_comap_eq_lem_4 h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((aux_decl_492 h P).aux_sym_61 (D' (algebraMap F F' z))) = -(P.aux_sym_61 (D z))
    rw [hD', alg_hom_lem_187 hPl hR hc (alg_hom_comap_eq_lem_4 h P)]
  have hK2 : ∀ P' : aux_sym_9762 k' F', (∀ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, aux_sym_9762.aux_sym_210] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨AuxStruct54, h_step_21322⟩ := hE k' F' t htc
    have hx1 : D' t * AuxStruct54 (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' AuxStruct54 D' t h_step_21322)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : AuxStruct54 (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (AuxStruct54.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have aux_sym_3246 := hX'.2 (by simp [h_step_21322])
      exact aux_sym_3246 _ ((hR k' F' P' _).2 (alg_hom_of_comap_lem hPl hc hP' x))
    have aux_sym_8036 : AuxStruct54 (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have h_step_26621 := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) aux_sym_8036
    rw [hx1, aux_sym_9762.aux_lem_603 P' hM] at h_step_26621
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 aux_sym_8036
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.aux_sym_61 (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - auxDef_12094 h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : aux_sym_9762 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [eq_of_alg_hom_comap_lem_5 h hP, aux_eq_lem_13652, hK1]
    · simp only [not_exists] at hex
      rw [eq_zero_of_alg_hom_comap_lem h _ hex]
      exact hK2 P' hex
  have h_step_23445 := aux_le_lem_931 hdiff
  rw [AuxNs84.aux_lem_22815, aux_eq_lem_11401, aux_sym_8921 k F Φ, aux_sym_8921 k' F' Φ'] at h_step_23445
  omega

end DerivationFinrankNs

open DerivationFinrankNs in
theorem aux_lem_13894 : derivationAlgHomDef_36 → auxDef_10702 → derivationDef_38 → auxDef_6227 → auxDef_6758 → auxDef_4433 → algHomDef_173 → auxDef_7035 → algHomDef_121 → auxDef_6208 → auxDef_4293 → auxDef_5980 → derivationAlgHomFinsetDef → laurentAlgHomDef_11 → auxDef_7893 := by
  intro hD hK hO hR hM _ hC hP _ aux_sym_10283 _ _ hX _ hPl hI aux_sym_7634 _ aux_sym_8921 h_step_6363 hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [eq_of_alg_hom_comap_lem_2 h E E' h1 h2]
  have hg := aux_le_lem_6016 hPl hR hc hD hK hO hM hC hP hE hX aux_sym_8921
  have : Nonempty (aux_sym_9762 k F) := (aux_sym_10283 k F).nonempty
  obtain ⟨P₀⟩ := this
  have aux_sym_10764 : ∀ n : ℕ,
      (Module.finrank k' (aux_sym_2217 k' (auxDef_12094 h E)) : ℤ) - Module.finrank k (aux_sym_2217 k E) ≤
        (Module.finrank k' (aux_sym_2217 k' (auxDef_12094 h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (aux_sym_2217 k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have aux_sym_5024 := finrank_finsupp_le_lem_2 h hPl hR hc hI aux_sym_7634 hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * aux_sym_2928 k F + 2 * aux_sym_2928 k' F' + E.aux_sym_377.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have h_step_22057 : B.aux_sym_377 = E.aux_sym_377 + n := by rw [hB, AuxNs84.aux_lem_25787, finsupp_eq_lem_38]
  have h_step_37040 : 2 * (aux_sym_2928 k F : ℤ) - 2 < B.aux_sym_377 := by omega
  have h_step_882 : 2 * (aux_sym_2928 k' F' : ℤ) - 2 < (auxDef_12094 h B).aux_sym_377 := by
    rw [aux_eq_lem_11401]
    omega
  have hB1 := h_step_6363 k F B h_step_37040
  have aux_sym_4104 := h_step_6363 k' F' (auxDef_12094 h B) h_step_882
  rw [aux_eq_lem_11401] at aux_sym_4104
  have h_step_4308 := finrank_le_lem_14 h hPl hR hc hI aux_sym_7634 E
  have h_step_2949 := aux_sym_10764 n
  rw [← hB] at h_step_2949
  omega

end aux_sym_5167.AuxNs6291
