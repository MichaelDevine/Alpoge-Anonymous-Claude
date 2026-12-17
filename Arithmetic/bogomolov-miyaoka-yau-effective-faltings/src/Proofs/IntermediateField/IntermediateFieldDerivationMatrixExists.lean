import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.IntermediateFieldDerivationNs43

open aux_sym_5167.AuxNs6291 aux_sym_5167.AuxNs6291.AuxNs4657 Module IntermediateField
open scoped Classical

theorem derivation_exists_of_ring_hom_lem (hA : derivationLinIndepRingHomDef) (hC : derivationRingHomDef_10) {Ω F Ω' F' : Type} [Field Ω] [Field F] [Algebra Ω F]
    [AuxNs699 Ω F] [Field Ω'] [Field F'] [Algebra Ω' F'] [IsAlgClosed Ω'] (ι : Ω →+* Ω')
    (j : F →+* F') (h : AuxNs5990 ι j) (d : Derivation ℤ Ω' Ω') (hd : ∀ c, d (ι c) = 0) :
    ∃ a : Derivation ℤ F' F', AuxNs1031 d a ∧ ∀ P : aux_sym_9762 Ω' F', P.aux_decl_218 0 (a P.aux_sym_350) := by
  have h0 : AuxNs1031 (0 : Derivation ℤ Ω Ω) (0 : Derivation ℤ F F) := fun c => by simp
  obtain ⟨a, ha, haj⟩ := (hA Ω F Ω' F' ι j h).2.2.2.2.2.2.2 0 0 d h0 (fun c => by simp [hd])
  exact ⟨a, ha, ((hC Ω F Ω' F' ι j h 0 0 d a h0 ha (fun f => by simp [haj])).1).1
    fun P => Or.inl (by simp)⟩

def intermediateFieldDef_47 {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω')
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0) :
    IntermediateField ℂ Ω where
  carrier := {μ | δ (e μ) = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz] at *
    simp [ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    simp [ha, hb]
  algebraMap_mem' c := by simp [hc]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, map_inv₀, Derivation.leibniz_inv] at *
    simp [ha]

theorem eq_zero_of_derivation_alg_hom_lem_4 (hD : auxDef_10453) {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω]
    [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω') {s : Set Ω} (ht : IsTranscendenceBasis ℂ ((↑) : s → Ω))
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0)
    (hs : ∀ l : s, δ (e l) = 0) (μ : Ω) : δ (e μ) = 0 := by
  have hle : adjoin ℂ (Set.range ((↑) : s → Ω)) ≤ intermediateFieldDef_47 e δ hc :=
    adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact hs l)
  set L := adjoin ℂ (Set.range ((↑) : s → Ω))
  let _ : Algebra L Ω' := (e.toRingHom.comp (algebraMap L Ω)).toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hμ : IsAlgebraic L μ := ht.isAlgebraic_field.isAlgebraic μ
  let f : Ω →ₐ[L] Ω' := { e.toRingHom with commutes' := fun _ => rfl }
  exact ((hD L Ω').2 (e μ)).mp (hμ.algHom f) δ (fun c => hle c.2)

theorem eq_zero_of_matrix_ring_hom_lem_3 {ι κ K K' : Type} [Fintype ι] [Fintype κ] [Field K] [Field K'] (σ : K →+* K')
    (A : Matrix ι κ K) (hA : ∀ c : ι → K, (∀ m, ∑ k, c k * A k m = 0) → c = 0) (c' : ι → K')
    (hc : ∀ m, ∑ k, c' k * σ (A k m) = 0) : c' = 0 := by
  have hinj : LinearMap.ker (Matrix.toLin' A.transpose) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc0
    apply hA c
    intro m
    have := congrFun hc0 m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  obtain ⟨g, hg⟩ := (Matrix.toLin' A.transpose).exists_leftInverse_of_injective hinj
  have hB : LinearMap.toMatrix' g * A.transpose = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A.transpose, ← LinearMap.toMatrix'_comp, hg,
      LinearMap.toMatrix'_id]
  have hz : (A.transpose.map σ).mulVec c' = 0 := by
    funext m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc m
  calc c' = ((LinearMap.toMatrix' g * A.transpose).map σ).mulVec c' := by
        rw [hB, Matrix.map_one _ σ.map_zero σ.map_one, Matrix.one_mulVec]
    _ = 0 := by
        rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

theorem eq_zero_of_derivation_ring_hom_lem_9 (hL : AuxNs2638) (hP : auxDef_126) (hD : auxDef_10453) (hE : auxDef_7923)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F] (n : ℕ)
    (aux_sym_6778 : Algebra.trdeg ℂ Ω = n) (aux_sym_10493 : ∀ d : Derivation ℤ Ω Ω, aux_sym_9993 d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : AuxNs5990 i.toRingHom j)
    (he : AuxNs5990 e.toRingHom j') (d' : Derivation ℤ Ω' Ω') (hd' : ∀ c, d' (i c) = 0)
    (μ : Ω) : d' (e μ) = 0 := by
  have : CharZero Ω := AuxNs699.fld_2218 (k := Ω) (F := F)
  obtain ⟨hA, hB, hC, -⟩ := hE
  obtain ⟨x, hx, -⟩ := AuxNs699.aux_sym_1031 (k := Ω) (F := F)
  obtain ⟨aux_sym_2727, h_step_14152⟩ := hL.aux_sym_4124 Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  let X : Frame Ω F := ⟨x, aux_sym_2727, h_step_14152⟩
  have hA' := hA Ω F Ω' F' e.toRingHom j' he
  have : AuxNs699 Ω' F' := hA'.1
  obtain ⟨X', h_step_30824, -, h_step_25769⟩ := hB Ω F Ω' F' e.toRingHom j' he X
  obtain ⟨hlift, θ, h_step_2325, h_step_8447, -⟩ := hP Ω F X
  obtain ⟨-, θ', h_step_29831, h_step_25826, -⟩ := hP Ω' F' X'
  obtain ⟨s, ht⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite s := by
    rw [← Cardinal.lt_aleph0_iff_finite, ht.cardinalMk_eq_trdeg, aux_sym_6778]
    exact Cardinal.natCast_lt_aleph0
  have : Fintype s := Fintype.ofFinite s
  have aux_sym_11019 : ∀ k : s, ∃ p : Derivation ℤ Ω Ω, (∀ c : ℂ, p (algebraMap ℂ Ω c) = 0) ∧
      ∀ l : s, p l = if l = k then 1 else 0 := fun k => by
    obtain ⟨p, hp0, hp1⟩ := ((hD ℂ Ω).1 s (↑) ht 0 fun l => if l = k then 1 else 0).exists
    exact ⟨p, fun c => by simpa using hp0 c, hp1⟩
  choose p hp0 hp1 using aux_sym_11019
  choose a ha using fun k => (hlift (p k) 0).exists
  have h_step_49203 : ∀ k, ∃ p' : Derivation ℤ Ω' Ω', ∀ c, p' (e c) = e (p k c) := fun k => by
    let _ : Algebra Ω Ω' := e.toRingHom.toAlgebra
    obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' Ω Ω'
    obtain ⟨q, hq, -⟩ := ((hD Ω Ω').1 κ y hy ((Algebra.linearMap Ω Ω').compDer (p k)) 0).exists
    exact ⟨q, fun c => hq c⟩
  choose p' hp' using h_step_49203
  choose b hb hbj using fun k => hA'.2.2.2.2.2.2.2 (p k) (a k) (p' k) (ha k).1 (hp' k)
  have aux_sym_1427 : ∀ k, ∀ q ∈ X.R 2 0, aux_sym_1211 X' (b k) (j' q) = e (aux_sym_1211 X (a k) q) := fun k q hq =>
    (hC Ω F Ω' F' e.toRingHom j' he (p k) (a k) (p' k) (b k) (ha k).1 (hb k) (hbj k)).2 X X'
      h_step_30824 q hq
  have hmem : ∀ q ∈ X.R 2 0, j' q ∈ X'.R 2 0 := fun q hq => by
    rw [h_step_25769]; exact Submodule.subset_span ⟨q, hq, rfl⟩
  have hci : ∀ z : ℂ, d' (algebraMap ℂ Ω' z) = 0 := fun z => by
    rw [← i.commutes z]; exact hd' _
  have hcp : ∀ k (z : ℂ), p' k (algebraMap ℂ Ω' z) = 0 := fun k z => by
    rw [← e.commutes z, hp', hp0, map_zero]
  set c : s → Ω' := fun k => d' (e k)
  have hsum : ∀ w, (∑ k, c k • p' k) w = ∑ k, c k * p' k w := fun w => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
    simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply]
  have h_step_12352 : ∀ ν, (d' - ∑ k, c k • p' k) (e ν) = 0 := by
    refine eq_zero_of_derivation_alg_hom_lem_4 hD e ht _ (fun z => ?_) (fun l => ?_)
    · simp [hsum, hci, hcp]
    · simp only [Derivation.coe_sub, Pi.sub_apply, hsum, hp', hp1]
      simp [c]
  have h_step_37396 : θ' d' = 0 := (h_step_25826 d').mpr (derivation_exists_of_ring_hom_lem hA hC i.toRingHom j hi d' hd')
  have h_step_14488 : θ' (d' - ∑ k, c k • p' k) = 0 :=
    (h_step_25826 _).mpr (derivation_exists_of_ring_hom_lem hA hC e.toRingHom j' he _ h_step_12352)
  have h_step_17435 : θ' (∑ k, c k • p' k) = 0 := by
    have := congrArg₂ (· - ·) h_step_37396 h_step_14488
    simpa [map_sub] using this
  have : FiniteDimensional Ω (X.R 2 0) := hL.fld_1753 Ω F _
  let aux_sym_9084 := Module.finBasis Ω (X.R 2 0)
  let M : Matrix s (Fin (finrank Ω (X.R 2 0))) Ω := fun k m => θ (p k) (aux_sym_9084 m)
  have hM : ∀ v : s → Ω, (∀ m, ∑ k, v k * M k m = 0) → v = 0 := fun v aux_sym_6589 => by
    have hz : θ (∑ k, v k • p k) = 0 := by
      refine aux_sym_9084.ext fun m => ?_
      simpa [M, map_sum, LinearMap.sum_apply] using aux_sym_6589 m
    have aux_sym_8385 : aux_sym_9993 (∑ k, v k • p k) := fun z => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
      simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp0]
    have h0 := aux_sym_10493 _ aux_sym_8385 ((h_step_8447 _).mp hz)
    funext l
    have := congrArg (fun D : Derivation ℤ Ω Ω => D l) h0
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at this
    simpa [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp1] using this
  have hc0 : c = 0 := by
    refine eq_zero_of_matrix_ring_hom_lem_3 e.toRingHom M hM c fun m => ?_
    have := congrArg (fun L : X'.R 2 0 →ₗ[Ω'] Ω' => L ⟨j' (aux_sym_9084 m), hmem _ (aux_sym_9084 m).2⟩) h_step_17435
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_step_29831 _ _ (hb k), aux_sym_1427 k _ (aux_sym_9084 m).2, h_step_2325 _ _ (ha k).1]
    rfl
  exact eq_zero_of_derivation_alg_hom_lem_4 hD e ht d' hci (fun l => congrFun hc0 l) μ

theorem of_ring_hom_lem_158 (hL : AuxNs2638) (hP : auxDef_126) (hD : auxDef_10453) (hE : auxDef_7923)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F] (n : ℕ)
    (aux_sym_6778 : Algebra.trdeg ℂ Ω = n) (aux_sym_10493 : ∀ d : Derivation ℤ Ω Ω, aux_sym_9993 d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : AuxNs5990 i.toRingHom j)
    (he : AuxNs5990 e.toRingHom j') : Set.range e ⊆ Set.range i := by
  rintro _ ⟨μ, rfl⟩
  have : CharZero Ω := AuxNs699.fld_2218 (k := Ω) (F := F)
  have : IsAlgClosed Ω := AuxNs699.fld_78 (k := Ω) (F := F)
  let _ : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have halg : IsAlgebraic Ω (e μ) := ((hD Ω Ω').2 (e μ)).mpr fun d hd =>
    eq_zero_of_derivation_ring_hom_lem_9 hL hP hD hE n aux_sym_6778 aux_sym_10493 i e j j' hi he d hd μ
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω (e μ)
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible halg.isIntegral))
  exact ⟨c, hc⟩

end aux_sym_5167.AuxNs6291.AuxNs4657.IntermediateFieldDerivationNs43

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open IntermediateFieldDerivationNs43 in
theorem aux_lem_26784 : auxDef_5264 := by
  intro hL hP hD hE _ Ω F _ _ _ _ _ _ aux_sym_6778 aux_sym_10493 Ω' F' _ _ _ _ _ i e j j' hi he
  exact Set.Subset.antisymm (of_ring_hom_lem_158 hL hP hD hE _ aux_sym_6778 aux_sym_10493 e i j' j he hi)
    (of_ring_hom_lem_158 hL hP hD hE _ aux_sym_6778 aux_sym_10493 i e j j' hi he)

end aux_sym_5167.AuxNs6291.AuxNs4657
