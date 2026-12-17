module
public import Proofs.Weierstrass.WeierstrassMatrixDetNeZero
public import Proofs.General.AuxLemmas1013
public import Proofs.General.AuxLemmas1237
public import Proofs.Weierstrass.WeierstrassRingHomAlgHomEqZero
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep6
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
public import Proofs.Polynomial.PolyRingHomAlgHomMem3
public import Proofs.NumberField.NumberFieldRingHomAlgHom11
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq13
public import Proofs.General.AuxLemmas1052
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.General.AuxLemmas1060

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix NumberField Module IntermediateField Polynomial Topology
open scoped MatrixGroups Classical

namespace AuxNs3512.C
variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem aux_decl_229 (h : ¬(p : ℤ) ∣ discr F) {ζ ξ : AlgebraicClosure F} (z : IsPrimitiveRoot ζ p) (x : IsPrimitiveRoot ξ p) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ξ := by
  have pp : p.Prime := Fact.out
  have i : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have := adjoin.finiteDimensional i
  have : NumberField F⟮ζ⟯ := .of_module_finite F _
  have z' : IsPrimitiveRoot (AdjoinSimple.gen F ζ) p := z.of_map_of_injective (f := algebraMap F⟮ζ⟯ _) Subtype.val_injective
  have := z'.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {p} ℚ ℚ⟮AdjoinSimple.gen F ζ⟯
  let e := (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).equivFieldRange
  have d := (linearDisjoint_of_isGalois_isCoprime_discr F⟮ζ⟯ ℚ⟮AdjoinSimple.gen F ζ⟯
    (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).fieldRange (by
      rw [IsCyclotomicExtension.Rat.discr_prime p, ← discr_eq_discr_of_algEquiv F e]
      exact (isCoprime_one_left.neg_left.pow_left).mul_left
        (((Nat.prime_iff_prime_int.1 pp).irreducible.coprime_iff_not_dvd.2 h).pow_left))).finrank_sup
  have le := d ▸ (ℚ⟮AdjoinSimple.gen F ζ⟯ ⊔ (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).fieldRange).toSubmodule.finrank_le
  rw [IsCyclotomicExtension.Rat.finrank p, ← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank ℚ F F⟮ζ⟯, mul_comm,
    adjoin.finrank i] at le
  have r : ∀ {ξ : AlgebraicClosure F}, IsPrimitiveRoot ξ p → aeval ξ (cyclotomic p F) = 0 := fun x => by
    rw [aeval_def, ← eval_map, map_cyclotomic]; exact x.isRoot_cyclotomic pp.pos
  refine minpoly.exists_algEquiv_of_root' i.isAlgebraic ?_
  rw [← eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (cyclotomic.monic p F) (minpoly.dvd F ζ (r z))
    (by rw [natDegree_cyclotomic]; exact le_of_mul_le_mul_left le finrank_pos)]
  exact r x

theorem aux_sym_21 (hΔ : W.Δ ≠ 0) (b : GaloisImagesInternal.aux_sym_6058 W p) (h : ¬(p : ℤ) ∣ discr F) : GaloisImagesInternal.aux_sym_142 W p := by
  obtain ⟨e, i, a, b⟩ := b
  refine ⟨e, i, a, fun g => ?_⟩
  obtain ⟨r, hr⟩ := aux_lem_28867 F W p e ⟨i, a⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) p
  obtain ⟨σ, s⟩ := aux_decl_229 h z (z.pow_of_coprime _ (ZMod.val_coe_unit_coprime (GeneralLinearGroup.det g)))
  have d : (r σ).1.det = g.1.det := ZMod.val_injective p (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((aux_lem_21631 (aux_lem_29161 aux_sym_6140) aux_lem_4624 F W p hΔ e ⟨i, a⟩ ζ z σ _ (hr σ)).symm.trans s))
  obtain ⟨σ', s'⟩ := b ⟨g.1 * (r σ)⁻¹.1, by rw [det_mul, ← d, ← det_mul]; simp⟩
  refine ⟨σ' * σ, fun v => ?_⟩
  have m : ∀ T, GaloisImagesInternal.aux_sym_47 W (σ' * σ) T = GaloisImagesInternal.aux_sym_47 W σ' (aux_sym_5431 W σ T) := fun T => by cases T <;> rfl
  rw [m, hr, s', mulVec_mulVec]
  simp

theorem aux_sym_5096 {σ : ℂ ≃+* ℂ} {τ : ℍ} {M φ : matrixZmodDef_42 p} {t : ZMod p} (c : auxDef_3070 τ) (j : σ (aux_sym_10519 τ) = aux_sym_10519 τ)
    (u : IsUnit M.det) (h : ∀ a ≠ 0, σ (zmodComplexDef_17 0 p a τ) = zmodComplexDef_17 0 p (M *ᵥ a) τ) (k : M * φ = t • (φ * M)) :
    AuxNs5938 σ τ φ := by
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (complexDef_55 τ) (n := 6) (by omega)
  obtain ⟨P, rfl⟩ : ∃ P : aux_sym_2504, P.τ = τ := ⟨⟨τ, w, e⟩, rfl⟩
  obtain ⟨P', t', h₄, h₆⟩ := aux_eq_lem_15619 j
  refine ⟨P, P', M, t, rfl, t', ⟨h₄, h₆, u, fun a a0 => ?_⟩, k⟩
  have := h a a0
  rw [eq_of_zmod_lem_187, ← t', eq_of_zmod_lem_187, ← h₄, ← h₆] at this
  simpa [(aux_sym_5045 c).1, (aux_sym_5045 c).2] using this

theorem aux_sym_296 (hΔ : W.Δ ≠ 0) (c : GaloisImagesInternal.auxDef_3070 W) : ∃ (f : AlgebraicClosure F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (r : _ →* GL (Fin 2) (ZMod p)), weierstrassZmodDef_3 W p e ∧
    (∀ g v, aux_sym_5431 W g (e v) = e ((r g).1 *ᵥ v)) ∧ ∀ (K : IntermediateField F (AlgebraicClosure F)) φ, φ ≠ 0 →
      φ.trace = 0 → (∀ g ∈ K.fixingSubgroup, ∃ t : ZMod p, (r g).1 * φ = t • (φ * (r g).1)) →
      AuxNs3011 (f.comp (algebraMap K _)) τ φ := by
  obtain ⟨ι⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨f, rfl⟩ := aux_lem_477 ι
  have D : (W.map (f.comp (algebraMap F _))).Δ ≠ 0 := by rw [W.map_Δ]; exact (_root_.map_ne_zero _).2 hΔ
  obtain ⟨Λ, aux_sym_4538, hΛ, im, i, a, x⟩ := weierstrass_zmod_ne_zero_of_prime_lem_3 aux_lem_12242 (aux_lem_29161 aux_sym_6140) _ D p
  obtain ⟨e, he, b⟩ := zmod_eq_zero_of_weierstrass_ring_hom_lem W f p aux_sym_4538 i a fun x y h k =>
    (aux_lem_7691 aux_lem_12242 aux_sym_6140 W _ hΔ (NeZero.pos p) h k).imp
      (aux_lem_1235 f) (aux_lem_1235 f)
  obtain ⟨r, hr⟩ := aux_lem_28867 F W p e b
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, im⟩
  have n : auxDef_3070 τ := fun X h => by
    obtain ⟨β, -, m⟩ := aux_ne_zero_lem_323 h
    obtain ⟨k, rfl⟩ := eq_of_weierstrass_complex_lem_6 (c _) Λ hΛ τ rfl β m.aux_sym_208
    exact ⟨k, Matrix.ext_iff_mulVec.2 fun w => aux_eq_lem_15367 (τ := τ) (by rw [← m]; simp [aux_sym_283]; ring)⟩
  refine ⟨f, τ, e, r, b, hr, fun K φ aux_sym_5027 tr h => ⟨n, aux_sym_5027, tr, fun σ s => ?_⟩⟩
  have sF : ∀ y, σ (f (algebraMap F _ y)) = f (algebraMap F _ y) := fun y => s (algebraMap F K y)
  obtain ⟨g, hg⟩ := alg_hom_eq_of_number_field_ring_hom_lem _ f rfl σ (RingHom.ext sF)
  obtain ⟨t, k⟩ := h g fun y => f.injective ((hg y).trans (s y))
  have u := (r g).isUnit.map detMonoidHom
  have g₂ : σ Λ.g₂ = Λ.g₂ := by simp [hΛ.1, sF, map_ofNat]
  have g₃ : σ Λ.g₃ = Λ.g₃ := by simp [hΛ.2, sF, map_ofNat]
  refine aux_sym_5096 n (by simp [eq_of_complex_lem_93 aux_lem_3644.2.2.2.1 Λ τ rfl, g₂, g₃, map_ofNat]) u (fun v v0 => ?_) k
  have m : ∀ T : auxDef_4766 W, (aux_sym_5431 W g T).xRep 0 = g (T.xRep 0) := fun T => by
    cases T
    · exact (map_one g).symm
    · rfl
  have w : σ (Λ.weierstrassP (zmodComplexDef_19 p Λ v)) = Λ.weierstrassP (zmodComplexDef_19 p Λ ((r g).1 *ᵥ v)) := by
    have := hg ((e v).xRep 0)
    rw [← m, hr, he, he, x v v0, x _ (ne_zero_of_det_lem_2 u v0)] at this
    simpa [sF, map_ofNat] using this.symm
  simp [(weierstrass_eq_of_zmod_complex_lem p Λ τ rfl _).1, g₂, g₃, w, map_ofNat]

omit [NumberField F] in
theorem change {e e₀ : (Fin 2 → ZMod p) →+ auxDef_4766 W} (he : Function.Injective e)
    (he₀ : weierstrassZmodDef_3 W p e₀) : ∃ Q : matrixZmodDef_42 p, IsUnit Q.det ∧ ∀ v, e v = e₀ (Q *ᵥ v) := by
  choose B hB using fun v => he₀.2 (e v) (by rw [← map_nsmul, show p • v = 0 by ext; simp, map_zero])
  let B' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := .mk' B fun v w => he₀.1 (by rw [hB, map_add, map_add, hB, hB])
  have hQ : ∀ v, e v = e₀ (LinearMap.toMatrix' (B'.toZModLinearMap p) *ᵥ v) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; exact (hB v).symm
  exact ⟨_, (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w h => he (by rw [hQ, hQ, h])), hQ⟩

omit [NumberField F] in
theorem aux_lem_33421 (T : auxDef_4766 W) : ∀ᶠ g in 𝓝 1, aux_sym_5431 W g T = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact .of_forall fun _ => rfl
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds (one_mem _),
    (stabilizer_isOpen_of_isIntegral (K := F) y).mem_nhds (one_mem _)] with g a b
  rw [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some]
  congr 1

theorem aux_sym_215 {ψ : matrixZmodDef_42 p} (d : ψ.det = 0) {w : Fin 2 → ZMod p} (h : ψ *ᵥ w ≠ 0) (v : Fin 2 → ZMod p) :
    ∃ t : ZMod p, ψ *ᵥ v = t • ψ *ᵥ w := by
  have k : (ψ *ᵥ v) 0 * (ψ *ᵥ w) 1 = (ψ *ᵥ v) 1 * (ψ *ᵥ w) 0 := by
    rw [det_fin_two] at d
    simp [mulVec, dotProduct]
    linear_combination (v 0 * w 1 - v 1 * w 0) * d
  generalize ψ *ᵥ v = a, ψ *ᵥ w = b at *
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨a i / b i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> simp [k]

theorem aux_decl_134 : auxDef_10779 := fun F _ _ W _ p _ _ c => ⟨aux_sym_21 W.isUnit_Δ.ne_zero, fun h => by
  obtain ⟨f, τ, e, r, b, hr, S⟩ := aux_sym_296 (p := p) W.isUnit_Δ.ne_zero c
  suffices ∃ (K : IntermediateField F (AlgebraicClosure F)) (φ : matrixZmodDef_42 p), 0 < finrank F K ∧ finrank F K ≤ 60 ∧
      φ ≠ 0 ∧ φ.trace = 0 ∧ (∀ g ∈ K.fixingSubgroup, ∃ t : ZMod p, (r g).1 * φ = t • (φ * (r g).1)) ∧
      (φ.det = 0 → GaloisImagesInternal.weierstrassDef W p ∧ ¬GaloisImagesInternal.aux_sym_66 W p) by
    obtain ⟨K, φ, d0, d, aux_sym_5027, tr, k, l⟩ := this
    have := FiniteDimensional.of_finrank_pos d0
    exact ⟨K, inferInstance, .of_module_finite F K, _, τ, φ,
      by rw [← finrank_mul_finrank ℚ F K, mul_comm]; gcongr, S K φ aux_sym_5027 tr k, l⟩
  by_cases aux_sym_741 : GaloisImagesInternal.aux_sym_66 W p
  · obtain ⟨e', φ, i, tr, d, k⟩ := aux_sym_741
    obtain ⟨Q, u, hQ⟩ := change i b
    have d' : (Q * φ * Q⁻¹).det ≠ 0 := by rwa [det_conj ((isUnit_iff_isUnit_det Q).2 u)]
    refine ⟨⊥, Q * φ * Q⁻¹, by simp, by simp, fun z => d' (by simp [z]),
      by rw [trace_mul_cycle, nonsing_inv_mul Q u, Matrix.one_mul, tr], fun g _ => ?_, fun z => absurd z d'⟩
    obtain ⟨M, m, k⟩ := k g
    have q : (r g).1 * Q = Q * M := Matrix.ext_iff_mulVec.2 fun v => b.1 (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hr, ← hQ, ← hQ]; exact m v)
    have q' : Q⁻¹ * (r g).1 = M * Q⁻¹ := by
      rw [← mul_nonsing_inv_cancel_right Q (Q⁻¹ * (r g).1) u, Matrix.mul_assoc _ _ Q, q, nonsing_inv_mul_cancel_left _ _ u]
    rw [Matrix.mul_assoc _ Q⁻¹, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, Matrix.mul_assoc Q M]
    rcases k with k | k <;> rw [k]
    · exact ⟨1, by simp [Matrix.mul_assoc]⟩
    · exact ⟨-1, by simp [Matrix.mul_assoc]⟩
  rcases aux_sym_3441 p r.range with k | ⟨-, k⟩ | ⟨ψ, aux_sym_2052, tr, k⟩
  · refine absurd ⟨e, b.1, b.2, fun g => ?_⟩ (h.resolve_right aux_sym_741)
    obtain ⟨σ, s⟩ := k g
    exact ⟨σ, fun v => (hr σ v).trans (by rw [s]; rfl)⟩
  · let H := (Subgroup.center _).comap r
    have o := H.isOpen_of_mem_nhds (g := 1) (by
      filter_upwards [Filter.eventually_all.2 fun v => aux_lem_33421 (e v)] with g a
      have : r g = 1 := Units.ext (Matrix.ext_iff_mulVec.2 fun v => b.1 (by rw [← hr, a]; simp))
      simp [H, this])
    have x : (fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
    have d : finrank F (fixedField H) = (Subgroup.center _).relIndex r.range := by
      rw [finrank_eq_fixingSubgroup_index, x, Subgroup.index_comap]
    let φ : GL (Fin 2) (ZMod p) := .mkOfDetNeZero !![0, 1; 1, 0] (by simp)
    refine ⟨fixedField H, φ, d ▸ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, d ▸ k, φ.ne_zero,
      by simp [φ], fun g hg => ⟨1, ?_⟩, fun z => absurd z φ.det_ne_zero⟩
    rw [x] at hg
    simpa using congrArg Units.val (Subgroup.mem_center_iff.1 hg φ).symm
  · refine ⟨⊥, ψ, by simp, by simp, aux_sym_2052, tr, fun g _ => k _ ⟨g, rfl⟩, fun d => ⟨?_, aux_sym_741⟩⟩
    obtain ⟨w, hw⟩ : ∃ w, ψ *ᵥ w ≠ 0 := by simpa [Matrix.ext_iff_mulVec] using aux_sym_2052
    refine ⟨e (ψ *ᵥ w), addOrderOf_eq_prime (by rw [← map_nsmul, show p • ψ *ᵥ w = 0 by ext; simp, map_zero])
      ((map_ne_zero_iff e b.1).2 hw), fun g => ?_⟩
    obtain ⟨t, k⟩ := k _ ⟨g, rfl⟩
    obtain ⟨s, l⟩ := aux_sym_215 d hw ((r g).1 *ᵥ w)
    refine ⟨(t * s).val, Eq.trans ?_ (hr g _).symm⟩
    rw [mulVec_mulVec, k, smul_mulVec, ← mulVec_mulVec, l, smul_smul]
    simp only [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]⟩

end AuxNs3512.C
