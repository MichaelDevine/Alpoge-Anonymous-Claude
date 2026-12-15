module
public import Proofs.MatrixLinear.ArtinGaloisNs2708MvpolyPolyEq
public import Proofs.ArtinGalois.ArtinGaloisNs2708SumMem2000
public import Proofs.ArtinGalois.ArtinGaloisNs2708WittSubspaceEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm ArtinGaloisNs2708

theorem ArtinGaloisNs2708 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_step_hyp_12104 : MvpolyPolyStruct92) (S : MatrixLinearNs708)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IsMvpolyPolyEqZeroPred o₁ ζ) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {C : IntermediateField S.E Ω} (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) :
    ∃ (γ : Type) (_ : Fintype γ) (k' K' : Type) (_ : Field k') (_ : CharZero k') (_ : Field K') (_ : CharZero K')
      (_ : Algebra k' K') (f : S.k →+* k') (c : γ → k') (j₀ : γ) (val_fld_48 : Fin (S.r + 1) → K') (φ : K' →+* Ω)
      (Φ : (S.ω.injDef f).SchemesCurvesNs168 o val_fld_48) (U : Finset γ) (T : Finset (Fin (S.r + 1))),
      Φ.PolynomialRingsNs1340 (G^[3] g) c U T ∧ c j₀ = f θ ∧ (∀ l, φ (val_fld_48 l) = ξ l) ∧
      (∀ a, φ (algebraMap k' K' (f a)) = algebraMap S.k Ω a) ∧
      (∀ j, AlgOfSize (G^[3] g) (polynomialRingsDef_1208 c U val_fld_48 T) (algebraMap k' K' (c j))) ∧
      gen (Sum.elim (fun j => algebraMap k' K' (c j)) val_fld_48) = ⊤ ∧
      ∀ j, φ (algebraMap k' K' (c j)) = algebraMap S.k Ω θ ∨
        (∃ i, φ (algebraMap k' K' (c j)) = algebraMap C Ω (Γ.u i)) ∨
          ∃ i b, φ (algebraMap k' K' (c j)) = algebraMap S.E Ω (Γ.lam i b) := by
  classical
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨n, D, e, σ, hδ, h_mem_hyp_1728, h_step_hyp_54974, h_step_hyp_36800, h_step_hyp_28284⟩ := zmod_eq_of_lin_indep_lem_2 S Γ
  let h_step_hyp_46124 : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → Ω := fun j => j.elim (algebraMap S.k Ω θ)
    (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun x => algebraMap S.E Ω (Γ.lam x.1 x.2))
  let k' : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range h_step_hyp_46124)
  have h_eq_hyp_9468 : ∀ j, h_step_hyp_46124 j ∈ k' := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have h_le_hyp_10016 : ∀ a : S.k, algebraMap S.k Ω a ∈ k' := by
    intro a
    let φ₀ := IsScalarTower.toAlgHom ℚ S.k Ω
    have h : φ₀ a ∈ (IntermediateField.adjoin ℚ {θ}).map φ₀ :=
      (IntermediateField.mem_map _).2 ⟨a, hD.1 ▸ IntermediateField.mem_top, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (h_eq_hyp_9468 none)) h
  let f : S.k →+* k' := (algebraMap S.k Ω).codRestrict k' h_le_hyp_10016
  have hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a := fun a => rfl
  have h_eq_hyp_7178 : ∀ i, ∀ x ∈ k', D i x = 0 := by
    intro i x hx
    refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 ((D i).restrictScalars ℚ) (S := Set.range h_step_hyp_46124) ?_
      (isAlgebraic_algebraMap (⟨x, hx⟩ : k'))
    rintro _ ⟨j | j | j, rfl⟩
    · change D i (algebraMap S.k Ω θ) = 0
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω, Derivation.map_algebraMap]
    · exact h_step_hyp_36800 i j
    · exact (D i).map_algebraMap _
  have he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k' := fun i a =>
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, rfl⟩; exact h_eq_hyp_9468 (some (Sum.inr x))) (h_mem_hyp_1728 i a)
  have h_mem_hyp_2074 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.artinGaloisDef_1510 D' P (σ s) • D s :=
    fun D' h => h_step_hyp_28284 D' fun j => h _ (h_eq_hyp_9468 (some (Sum.inl j)))
  obtain ⟨Φ, a', ha', h_mem_hyp_1606⟩ := matrix_linear_prop_lem_94 S k' ξ h_step_hyp_12104 hΛ K o₁ ζ hgen Γ.mvpolyPolyCardDef_18 Γ.convex_measure_prop_lem_1812 f hf D e σ hδ
    he h_step_hyp_54974 h_eq_hyp_7178 h_mem_hyp_2074
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let val_fld_48 := IsMvpolyPolyEqPred68 S k' ξ
  let c : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → k' := fun j => ⟨h_step_hyp_46124 j, h_eq_hyp_9468 j⟩
  let U : Finset (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) :=
    Finset.univ.map ⟨fun i => some (Sum.inl i), fun i j h => by simpa using h⟩
  have hU : ∀ i, some (Sum.inl i) ∈ U := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let combinatoricsGraphDef_120 : Fin Γ.a ≃ U := Equiv.ofBijective (fun i => ⟨_, hU i⟩) ⟨fun i j h => by simpa using h, fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
    exact ⟨i, Subtype.ext hi⟩⟩
  let E : U ⊕ Γ.T ≃ Fin Γ.a ⊕ Γ.T := Equiv.sumCongr combinatoricsGraphDef_120.symm (Equiv.refl _)
  let y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  have h_supp_mem_hyp_54 : ∀ x, K'.val (polynomialRingsDef_1208 c U val_fld_48 Γ.T x) = y (E x) := by
    rintro (j | t)
    · change h_step_hyp_46124 j.1 = algebraMap C Ω (Γ.u (combinatoricsGraphDef_120.symm j))
      have hj : j.1 = some (Sum.inl (combinatoricsGraphDef_120.symm j)) := congrArg Subtype.val (combinatoricsGraphDef_120.apply_symm_apply j).symm
      rw [hj]
      rfl
    · rfl
  have log_height_finrank_log_le_lem_8 : ∀ {z : K'} {m : ℕ}, AlgOfSize m y (K'.val z) → AlgOfSize m (polynomialRingsDef_1208 c U val_fld_48 Γ.T) z := by
    intro z m h
    have h3 := matrix_linear_iff_lem_602 E h
    have h4 : (y ∘ E) = fun t => K'.val.toRingHom (polynomialRingsDef_1208 c U val_fld_48 Γ.T t) := funext fun t => (h_supp_mem_hyp_54 t).symm
    rw [h4] at h3
    exact combinatorics_graph_prop_lem_1130 K'.val.toRingHom.injective h3
  have h_step_hyp_31806 : ∀ b, b ≤ G b := fun b =>
    le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have val_fld_4290 : ∀ b, G b ≤ G^[3] b := fun b => by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le h_step_hyp_31806 2 _
  have hg3 : g ≤ G^[3] g := (h_step_hyp_31806 g).trans (val_fld_4290 g)
  have h23 : 2 ≤ G^[3] g := by
    refine le_trans ?_ (val_fld_4290 g)
    exact le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (g + 2)) (hG.2 g))
  have h_mem_hyp_4048 : ∀ j, AlgOfSize (G^[3] g) y (h_step_hyp_46124 j) := by
    rintro (_ | i | x)
    · exact (artin_galois_prop_lem_2062 (algebraMap S.k Ω) hD.2.1 y).mono hg3
    · exact (mvpoly_poly_ne_lem_8 y (Sum.inl i)).mono h23
    · exact (artin_galois_prop_lem_2062 (algebraMap S.E Ω) (Γ.prop_fld_114 x.1 x.2).1 y).mono hg3
  have h_step_hyp_37382 : ∀ i j, S.artinGaloisDef_1510 (D i) P (σ j) = if i = j then 1 else 0 := fun i j => by
    rw [h_step_hyp_54974 i]
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  refine ⟨Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g), inferInstance, k', K', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, c, none, val_fld_48, K'.val.toRingHom, Φ, U, Γ.T,
    ⟨?_, ?_, ?_, ⟨a', ha'⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩, rfl, fun l => rfl, fun a => rfl,
    fun j => log_height_finrank_log_le_lem_8 (h_mem_hyp_4048 j), ?_, ?_⟩
  ·
    exact artin_galois_eq_lem_826 k'.val c fun z => z.2
  ·
    have hcard : Fintype.card (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) = Γ.a + Γ.p * S.ω.g + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card _ + S.r + S.ω.g + 1 ≤ G^[3] g
    rw [hcard]
    have hc := Γ.card
    have h_le_hyp_10964 := hD.2.2.2.2.2.1
    have hpg : Γ.p * S.ω.g ≤ g * g := Nat.mul_le_mul (by omega) h_le_hyp_10964
    have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h_sqrt_le_hyp_24 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    have val_fld_4718 := hG.2 g
    have h_eq_hyp_3842 := val_fld_4290 g
    linarith
  ·
    intro a b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a b l
    let ρ' : Option (Fin (S.r + 1)) → Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) ⊕ Fin (S.r + 1) :=
      fun x => x.elim (Sum.inl none) Sum.inr
    have hq' : Bounded2 g (rename ρ' q) := hq.rename ρ'
    refine ⟨rename ρ' q, hq'.mono hg3, ?_⟩
    change _ = map f (S.ω.c a b l)
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent.specialise
    refine Eq.trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem_132 (MvPolynomial.map f : MvPolynomial (Fin (S.r + 1)) S.k →+* MvPolynomial (Fin (S.r + 1)) k')
      (fun x : Option (Fin (S.r + 1)) => x.elim (MvPolynomial.C θ) X) q)
    refine congrArg (fun v => aeval v q) (funext fun x => ?_)
    rcases x with _ | i
    · change MvPolynomial.C (c none) = map f (MvPolynomial.C θ)
      rw [map_C]
      rfl
    · change X i = map f (X i)
      rw [map_X]
  ·
    refine AlgebraicIndependent.of_comp (K'.val : K' →+* Ω).toRatAlgHom ?_
    have h1 := Γ.basis.1.comp E E.injective
    convert h1 using 1
    funext x
    exact h_supp_mem_hyp_54 x
  ·
    intro j
    refine combinatorics_graph_prop_lem_1130 (φ := k'.val.toRingHom) k'.val.toRingHom.injective ?_
    rcases j with _ | i | x
    · exact (artin_galois_prop_lem_2062 (algebraMap S.k Ω) hD.2.1 _).mono hg3
    · have h := (mvpoly_poly_ne_lem_8 (fun j : U => k'.val.toRingHom (c j)) (combinatoricsGraphDef_120 i)).mono h23
      exact h
    · exact (artin_galois_prop_lem_2062 (algebraMap S.E Ω) (Γ.prop_fld_114 x.1 x.2).1 _).mono hg3
  · exact log_height_finrank_log_le_lem_8 ((Γ.size l).mono hg3)
  · obtain ⟨j, hj⟩ := h_mem_hyp_1606 i l
    refine log_height_finrank_log_le_lem_8 ?_
    rw [show K'.val (Φ.D i (val_fld_48 l)) = D j (ξ l) from hj]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1024 hG hT S hS' Γ D σ h_step_hyp_37382 h_step_hyp_36800 h_step_hyp_28284 j l
  ·
    refine artin_galois_eq_lem_826 (K'.val : K' →+* Ω).toRatAlgHom _ fun z => ?_
    have hr : (Set.range fun i => (K'.val : K' →+* Ω).toRatAlgHom
        (Sum.elim (fun j => algebraMap k' K' (c j)) val_fld_48 i)) = Set.range h_step_hyp_46124 ∪ Set.range ξ := by
      rw [← Set.Sum.elim_range]
      congr 1
      funext i
      rcases i with i | i <;> rfl
    rw [hr, ← IntermediateField.adjoin_adjoin_left]
    exact z.2
  · rintro (_ | i | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x.1, x.2, rfl⟩)

end Corollaries.LogCotangent
