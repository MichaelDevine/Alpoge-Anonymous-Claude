module
public import Proofs.Weierstrass.WeierstrassNumberFieldPowerSeries2

@[expose] public section

namespace AuxNs3019.AuxNs4930

open aux_sym_4157 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem eq_of_weierstrass_alg_hom_lem_12 (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    aux_sym_5431 W (σ * τ) P = aux_sym_5431 W σ (aux_sym_5431 W τ P) := by
  change Affine.Point.map _ P = Affine.Point.map _ (Affine.Point.map _ P)
  rw [Affine.Point.map_map]
  rfl

omit [NumberField F] in
theorem eq_of_weierstrass_alg_hom_lem_15 (W : WeierstrassCurve F) (p : ℕ)
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, aux_sym_5431 W τ (e v) = e (g.1 *ᵥ v)) (v : Fin 2 → ZMod p) :
    aux_sym_5431 W (τ ^ 3) (e v) = e ((g ^ 3).1 *ᵥ v) := by
  simp only [pow_succ, pow_zero, one_mul, eq_of_weierstrass_alg_hom_lem_12, hg, Units.val_mul, ← mulVec_mulVec]

theorem eq_of_matrix_lem_885 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 0 1 = g 0 1 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem eq_of_matrix_lem_144 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 1 0 = g 1 0 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem ne_zero_of_matrix_lem {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (g : Matrix (Fin 2) (Fin 2) K) (aux_sym_3145 : (g ^ 3) 0 1 = 0) (h_step_42554 : (g ^ 3) 1 0 = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∃ c : K, g *ᵥ v = c • v := by
  rw [eq_of_matrix_lem_885] at aux_sym_3145
  rw [eq_of_matrix_lem_144] at h_step_42554
  by_cases hq : g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0 = 0
  · set c := (g 0 0 + g 1 1) * (1 + ω)
    have aux_sym_6395 : (g - c • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      rw [det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, sub_zero, c]
      linear_combination (-1 : K) * hq + (g 0 0 + g 1 1) ^ 2 * hω
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    refine ⟨v, aux_sym_6589, c, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at aux_sym_10642
    exact aux_sym_10642
  · have hb : g 0 1 = 0 := by
      rcases mul_eq_zero.mp aux_sym_3145 with h | h
      · exact h
      · exact absurd h hq
    have hc : g 1 0 = 0 := by
      rcases mul_eq_zero.mp h_step_42554 with h | h
      · exact h
      · exact absurd h hq
    refine ⟨![1, 0], by simp, g 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb, hc]

theorem aux_lem_32002 (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨(u : ZMod p), ?_⟩
  have h1 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have aux_sym_8036 : (u : ZMod p) ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have hmul : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) aux_sym_8036
  · exact h

omit [NumberField F] in
theorem eq_zero_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e)
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, aux_sym_5431 W τ (e v) = e (g.1 *ᵥ v))
    (hx : ∀ R : auxDef_4766 W, p • R = 0 → (aux_sym_5431 W (τ ^ 3) R).xRep = R.xRep) :
    (g.1 ^ 3) 0 1 = 0 ∧ (g.1 ^ 3) 1 0 = 0 := by
  have key : ∀ v, (g ^ 3).1 *ᵥ v = v ∨ (g ^ 3).1 *ᵥ v = -v := by
    intro v
    have h_step_40064 : p • e v = 0 := by
      have aux_sym_6589 : p • v = 0 := by
        ext i
        simp
      rw [← map_nsmul, aux_sym_6589, map_zero]
    have hxv := hx (e v) h_step_40064
    rw [eq_of_weierstrass_alg_hom_lem_15 W p e τ g hg v, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hxv
    rcases hxv with h | h
    · exact Or.inl (he.1 h)
    · exact Or.inr (he.1 h)
  have h1 := key ![0, 1]
  have h2 := key ![1, 0]
  rw [Units.val_pow_eq_pow_val] at h1 h2
  constructor
  · rcases h1 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · rcases h2 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

def matrixZmodDef_15 {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Fin 2 → ZMod p) :=
  {v | v ≠ 0 ∧ ∃ c : ZMod p, A *ᵥ v = c • v}

theorem eq_of_matrix_zmod_lem_18 {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (μ : ZMod p) (hμ : μ ≠ 0) : matrixZmodDef_15 (A * scalar (Fin 2) μ) = matrixZmodDef_15 A := by
  have hA : ∀ v, (A * scalar (Fin 2) μ) *ᵥ v = μ • (A *ᵥ v) := by
    intro v
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, scalar_apply, mul_apply,
      diagonal_apply] <;> ring
  ext v
  simp only [matrixZmodDef_15, Set.mem_ofPred_eq, hA]
  constructor
  · rintro ⟨aux_sym_6589, c, h⟩
    refine ⟨aux_sym_6589, μ⁻¹ * c, ?_⟩
    calc A *ᵥ v = μ⁻¹ • (μ • (A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ⁻¹ * c) • v := by rw [h, smul_smul]
  · rintro ⟨aux_sym_6589, c, h⟩
    exact ⟨aux_sym_6589, μ * c, by rw [h, smul_smul]⟩

noncomputable def matrixZmodDef_14 {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Fin 2 → ZMod p :=
  if h : (matrixZmodDef_15 A).Nonempty then h.some else 0

theorem mem_of_matrix_zmod_lem {p : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : (matrixZmodDef_15 A).Nonempty) : matrixZmodDef_14 A ∈ matrixZmodDef_15 A := by
  simp only [matrixZmodDef_14, h, ↓reduceDIte]
  exact h.some_mem

omit [NumberField F] in
theorem mem_of_weierstrass_alg_hom_lem_3 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, aux_sym_5431 W τ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (c : ZMod p) (aux_sym_6589 : g.1 *ᵥ v = c • v) :
    aux_sym_5431 W τ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  rw [hg, aux_sym_6589]
  have hc : c • v = c.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hc, map_nsmul]
  exact (AddSubgroup.zmultiples (e v)).nsmul_mem (AddSubgroup.mem_zmultiples _) _

omit [NumberField F] in
theorem eq_of_weierstrass_zmod_lem_9 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e) (v : Fin 2 → ZMod p)
    (aux_sym_6589 : v ≠ 0) : addOrderOf (e v) = p := by
  refine addOrderOf_eq_prime ?_ ?_
  · have h_step_40064 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, h_step_40064, map_zero]
  · intro h
    apply aux_sym_6589
    apply he.1
    rw [h, map_zero]

omit [NumberField F] in
theorem alg_hom_finset_eq_zero_of_weierstrass_lem (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (h_step_5951 : 5 ≤ p)
    (hp3 : p % 3 = 1) (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, aux_sym_5431 W σ (e v) = e (g.1 *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ)) :
    ∃ s : Finset (auxDef_4766 W), s.card ≤ 59 ∧ (∀ T ∈ s, addOrderOf T = p) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : auxDef_4766 W, p • R = 0 → (aux_sym_5431 W (τ ^ 3) R).xRep = R.xRep) →
        (∃ R : auxDef_4766 W, p • R = 0 ∧ (aux_sym_5431 W τ R).xRep ≠ R.xRep) →
          ∃ T ∈ s, aux_sym_5431 W τ T ∈ AddSubgroup.zmultiples T := by
  classical
  obtain ⟨ω, hω⟩ := aux_lem_32002 p hp3
  set K := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G with hK
  let : Fintype (↥G ⧸ K) := Fintype.ofFinite _
  have hcard : Fintype.card (↥G ⧸ K) ≤ 60 := by
    rw [← Nat.card_eq_fintype_card]
    have hrel : Nat.card (↥G ⧸ K) = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G := rfl
    rw [hrel]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    omega
  set s0 : Finset (auxDef_4766 W) :=
    ((Finset.univ.erase (1 : ↥G ⧸ K)).filter
      (fun q => (matrixZmodDef_15 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty)).image
      (fun q => e (matrixZmodDef_14 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1)) with hs0
  have h_step_6317 : ∀ T ∈ s0, ∃ v ∈ matrixZmodDef_15 (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) , T = e v := by
    intro T hT
    rw [hs0, Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    rw [Finset.mem_filter] at hq
    have hm := mem_of_matrix_zmod_lem hq.2
    exact ⟨_, ⟨hm.1, 1, by simp⟩, rfl⟩
  set s : Finset (auxDef_4766 W) := if s0.Nonempty then s0 else {e ![1, 0]} with hs
  have aux_sym_7598 : ∀ T ∈ s, ∃ v ∈ matrixZmodDef_15 (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), T = e v := by
    intro T hT
    rw [hs] at hT
    split_ifs at hT with h
    · exact h_step_6317 T hT
    · rw [Finset.mem_singleton] at hT
      exact ⟨![1, 0], ⟨by simp, 1, by simp⟩, hT⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    split_ifs
    · calc s0.card ≤ _ := Finset.card_image_le
        _ ≤ (Finset.univ.erase (1 : ↥G ⧸ K)).card := Finset.card_filter_le _ _
        _ = Fintype.card (↥G ⧸ K) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ ≤ 59 := by omega
    · simp
  · intro T hT
    obtain ⟨v, aux_sym_6589, rfl⟩ := aux_sym_7598 T hT
    exact eq_of_weierstrass_zmod_lem_9 W p e he v aux_sym_6589.1
  · intro τ hx _
    obtain ⟨g, h_step_47354, hg⟩ := hG τ
    obtain ⟨aux_sym_3145, h_step_42554⟩ := eq_zero_of_weierstrass_alg_hom_lem W p e he τ g hg hx
    obtain ⟨v, aux_sym_10642, c, hvc⟩ := ne_zero_of_matrix_lem ω hω g.1 aux_sym_3145 h_step_42554
    by_cases hz : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
      have aux_sym_3246 : ∀ w, g.1 *ᵥ w = μ • w := by
        intro w
        rw [← hμ]
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]
      have aux_sym_8036 : s.Nonempty := by
        rw [hs]
        split_ifs with h
        · exact h
        · exact Finset.singleton_nonempty _
      obtain ⟨T, hT⟩ := aux_sym_8036
      obtain ⟨w, -, rfl⟩ := aux_sym_7598 T hT
      exact ⟨e w, hT, mem_of_weierstrass_alg_hom_lem_3 W p e τ g hg w μ (aux_sym_3246 w)⟩
    · set g' : ↥G := ⟨g, h_step_47354⟩
      set q : ↥G ⧸ K := (g' : ↥G ⧸ K)
      have aux_sym_1386 : q ≠ 1 := by
        intro h
        apply hz
        have hmem : g' ∈ K := (QuotientGroup.eq_one_iff g').mp h
        rw [hK, Subgroup.mem_subgroupOf] at hmem
        exact hmem
      obtain ⟨z, h_step_50983⟩ := QuotientGroup.mk_out_eq_mul K g'
      have aux_sym_1439 : ((z : ↥G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
        exact Subgroup.mem_subgroupOf.mp z.2
      obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp aux_sym_1439
      have hμ0 : μ ≠ 0 := by
        intro h0
        apply Units.ne_zero ((z : ↥G) : GL (Fin 2) (ZMod p))
        rw [← hμ, h0, map_zero]
      have h_step_1233 : matrixZmodDef_15 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1 = matrixZmodDef_15 g.1 := by
        rw [h_step_50983, Subgroup.coe_mul, Units.val_mul, ← hμ]
        exact eq_of_matrix_zmod_lem_18 g.1 μ hμ0
      have aux_sym_8036 : (matrixZmodDef_15 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty := by
        rw [h_step_1233]
        exact ⟨v, aux_sym_10642, c, hvc⟩
      have h_step_55783 : e (matrixZmodDef_14 ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1) ∈ s0 := by
        rw [hs0, Finset.mem_image]
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨aux_sym_1386, Finset.mem_univ _⟩, aux_sym_8036⟩, rfl⟩
      have hsn : s = s0 := by
        simp only [hs, show s0.Nonempty from ⟨_, h_step_55783⟩, ↓reduceIte]
      have hm := mem_of_matrix_zmod_lem aux_sym_8036
      rw [h_step_1233] at hm
      obtain ⟨-, c', hc'⟩ := hm
      refine ⟨_, hsn ▸ h_step_55783, ?_⟩
      exact mem_of_weierstrass_alg_hom_lem_3 W p e τ g hg _ c' hc'

end AuxNs3019.AuxNs4930
