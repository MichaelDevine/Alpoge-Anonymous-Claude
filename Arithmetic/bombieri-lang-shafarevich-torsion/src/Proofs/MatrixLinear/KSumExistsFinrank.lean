import Proofs.ArtinGalois.KSchemesCurvesNs450
import Proofs.PolynomialRings.KMvpolyPolyAbs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
theorem sum_exists_of_finrank_lin_indep_lem [IsAlgClosed Ω] (K : IntermediateField ArtinGaloisStruct462 Ω) (η : Fin N → Ω) [FiniteDimensional K (adjoin K (range η))] {ρ : Ω}
    (m : ρ ∈ K) (n : ρ ≠ 0) : ∃ (c : Fin N → ArtinGaloisStruct462) (β : Fin (finrank K (adjoin K (range η))) → Ω),
    LinearIndependent K (fun i : Fin (finrank K (adjoin K (range η))) => (∑ l, c l • η l) ^ (i : ℕ)) ∧
      ∀ g ∈ adjoin K (range η), ∃ t : _ → K, g = ∑ i, (t i : Ω) * β i ∧ ∀ i, ∃ (J : Type) (_ : Fintype J) (τ : J → Ω ≃ₐ[K] Ω),
        (t i : Ω) = ∑ j, τ j (g * (ρ * ∑ l, c l • η l) ^ (i : ℕ)) := by
  classical
  haveI := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  obtain ⟨y, hy, ext⟩ : ∃ y : Fin N → adjoin K (range η), (∀ l, (y l : Ω) = η l) ∧
      ∀ φ ψ : adjoin K (range η) →ₐ[K] Ω, φ ∘ y = ψ ∘ y → φ = ψ :=
    ⟨fun l => ⟨η l, subset_adjoin _ _ (mem_range_self l)⟩, fun _ => rfl, fun φ ψ h =>
      IntermediateField.adjoin_algHom_ext K (by rintro _ ⟨l, rfl⟩; exact congrFun h l)⟩
  generalize adjoin K (range η) = L at *
  obtain ⟨c, hc⟩ := val_ne_lem_10 (k := ArtinGaloisStruct462) (range fun φ : L →ₐ[K] Ω => φ ∘ y) (finite_range _)
  have e : ∀ φ : L →ₐ[K] Ω, φ (∑ l, algebraMap ArtinGaloisStruct462 K (c l) • y l) = ∑ l, c l • φ (y l) := fun φ => by
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (map_smul φ _ _).trans (algebraMap_smul K _ _)
  have e0 := e L.val
  simp only [IntermediateField.coe_val, hy] at e0
  have li := linearIndependent_pow (K := K) (∑ l, algebraMap ArtinGaloisStruct462 K (c l) • y l)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq K _).1 ((Field.primitive_element_iff_algHom_eq_of_eval' K Ω
    (fun _ => IsAlgClosed.splits _) _).2 fun φ ψ h => ext φ ψ (hc ⟨φ, rfl⟩ ⟨ψ, rfl⟩ ((e φ).symm.trans (h.trans (e ψ)))))] at li
  generalize ∑ l, algebraMap ArtinGaloisStruct462 K (c l) • y l = θ at li e0
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank K L)) K L, ∀ i, (b i : Ω) = (ρ * θ) ^ (i : ℕ) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ (li.units_smul fun i => Units.mk0 (⟨ρ, m⟩ : K)
      (fun k => n (congrArg Subtype.val k)) ^ (i : ℕ)) (by simp), fun i => by
      simp [basisOfLinearIndependentOfCardEqFinrank', Units.smul_def, mul_pow, Algebra.smul_def]⟩
  refine ⟨c, fun i => b.traceDual i, ?_, fun g hg => ⟨b.traceDual.repr ⟨g, hg⟩, ?_, fun i => ?_⟩⟩
  · simpa [Function.comp_def, e0] using li.map' L.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · simpa [Algebra.smul_def] using congrArg Subtype.val (b.traceDual.sum_repr ⟨g, hg⟩).symm
  · choose τ hτ using fun σ : L →ₐ[K] Ω => polynomial_rings_eq_lem_90 ((ideal_mem_lem_218 L.val fun _ : Unit => ⟨g, hg⟩ * b i).trans (ideal_mem_lem_218 σ _).symm)
    refine ⟨_, inferInstance, τ, ?_⟩
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← e0, ← hb]
    exact (trace_eq_sum_embeddings (K := K) (L := L) Ω).trans (Finset.sum_congr rfl fun σ _ => (congrFun (hτ σ) ()).symm)
theorem matrix_linear_eq_lem_12890 {ξ : Fin N → Ω} {D : ℕ} {a : Ω} (h : CoreArithmeticNs1650 ArtinGaloisStruct462 ξ D a) (τ : Ω ≃ₐ[adjoin ArtinGaloisStruct462 (range ξ)] Ω) : CoreArithmeticNs1650 ArtinGaloisStruct462 ξ D (τ a) := by
  intro O hO
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := artin_galois_exists_of_val_lem_2 (O.comap (τ : Ω →+* Ω)) ξ a D (h _ fun c =>
    (congrArg (· ∈ O) (τ.commutes (algebraMap ArtinGaloisStruct462 _ c))).mpr (hO c))
  have : τ w = w ∧ O.valuation w ≤ max 1 (valDef_34 O ξ) := by
    rcases abelianHeightsDef_260 with rfl | ⟨j, rfl⟩
    · simp
    · exact ⟨τ.commutes ⟨_, subset_adjoin _ _ (mem_range_self j)⟩, le_max_of_le_right (val_le_lem_300 O ξ j)⟩
  refine le_trans ((val_iff_lem_244 O (pow_ne_zero D polynomial_rings_lt_lem_158)).2 ?_) ((map_pow _ _ _).trans_le (pow_le_pow_left' this.2 D))
  simpa [this.1, div_eq_mul_inv] using complexAnalyticDef_38
theorem matrix_linear_le_of_finrank_tot_deg_lem [IsAlgClosed Ω] {ξ η : Fin N → Ω} (i : CoreArithmeticNs146 ξ)
    [FiniteDimensional (adjoin ArtinGaloisStruct462 (range ξ)) (adjoin (adjoin ArtinGaloisStruct462 (range ξ)) (range η))] {r : PolynomialRingsNs244 N} {D : ℕ}
    (r1 : r.totalDegree ≤ D) (r2 : aeval ξ r ≠ 0) (matrix_linear_le_lem_238 : ∀ l, CoreArithmeticNs1650 ArtinGaloisStruct462 ξ D (aeval ξ r * η l)) {a : ℕ}
    (ha : finrank (adjoin ArtinGaloisStruct462 (range ξ)) (adjoin (adjoin ArtinGaloisStruct462 (range ξ)) (range η)) = a) (p q : ℕ) :
    (a * (p + N).choose N : ℕ) ≤ Module.rank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p a) ∧
      Module.rank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p q) ≤ (a * (p + D * q + D * a + N).choose N : ℕ) := by
  have injDef_44 := polynomial_rings_mem_of_mvpoly_poly_lem_102 (F := adjoin ArtinGaloisStruct462 (range ξ)) fun l => subset_adjoin _ _ (mem_range_self (f := ξ) l)
  obtain ⟨c, β, li, H⟩ := sum_exists_of_finrank_lin_indep_lem _ η (injDef_44 r) r2
  subst ha
  have val_fld_4770 : ∑ l, c l • η l = aeval η (∑ l, c l • X l : PolynomialRingsNs244 N) := by simp
  have prop_fld_2294 : (∑ l, c l • X l : PolynomialRingsNs244 N).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X l).le
  have hr : ∀ (B : PolynomialRingsNs244 N) q, B.totalDegree ≤ q → CoreArithmeticNs1650 ArtinGaloisStruct462 ξ (D * q) (aeval ξ r ^ q * aeval η B) := fun B q hB O hO => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (artin_galois_prop_of_mvpoly_poly_lem_138 η hB O hO)).trans ((mul_pow _ _ _).ge.trans (pow_le_pow_left' ?_ q))
    have := artin_galois_prop_of_mvpoly_poly_lem_138 ξ r1 O hO
    rw [mul_max, mul_one]
    refine max_le this (Finset.sup_induction (p := fun x => O.valuation (aeval ξ r) * x ≤ max 1 (valDef_34 O ξ) ^ D)
      ((mul_zero _).trans_le zero_le') (fun a x b y => ?_) fun l _ =>
      (map_mul _ _ _).ge.trans (matrix_linear_le_lem_238 l O hO))
    rcases le_total a b with k | k <;> simpa [k]
  refine ⟨?_, ?_⟩
  · have l1 : LinearIndependent ArtinGaloisStruct462 fun m : Fin N →₀ ℕ => (⟨_, injDef_44 (monomial m 1)⟩ : adjoin ArtinGaloisStruct462 (range ξ)) :=
      .of_comp (adjoin ArtinGaloisStruct462 (range ξ)).val.toLinearMap ((basisMonomials (Fin N) ArtinGaloisStruct462).linearIndependent.map'
        (aeval ξ : PolynomialRingsNs244 N →ₐ[ArtinGaloisStruct462] Ω).toLinearMap (LinearMap.ker_eq_bot.2 i))
    have sqrtNormIntegralDef := linearIndependent_smul (l1.comp (Subtype.val : ((Finset.range (p + 1)).biUnion fun j =>
      (Finset.univ : Finset (Fin N)).finsuppAntidiag j) → _) Subtype.val_injective) li
    refine le_trans ?_ ((rank_span sqrtNormIntegralDef).ge.trans (Submodule.rank_mono (Submodule.span_mono ?_)))
    · rw [Cardinal.mk_range_eq _ sqrtNormIntegralDef.injective, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ (card_le_lem_748 N p)
    · rintro _ ⟨⟨⟨m, hm⟩, j⟩, rfl⟩
      obtain ⟨s, s1, s2⟩ := Finset.mem_biUnion.1 hm
      refine ⟨monomial m 1, (∑ l, c l • X l) ^ (j : ℕ), (totalDegree_monomial_le _ _).trans ?_,
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul j.2.le prop_fld_2294).trans_eq (mul_one _)), by rw [map_pow, ← val_fld_4770]; rfl⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact (Finset.mem_finsuppAntidiag.1 s2).1.trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 s1))
  · refine le_trans (Submodule.rank_mono (Submodule.span_le.2 ?_)) (mvpoly_poly_submodule_exists_lem_18 ξ (fun j => β j / aeval ξ r ^ q) _)
    rintro _ ⟨A, B, hA, hB, rfl⟩
    have m1 : ∀ P : PolynomialRingsNs244 N, aeval ξ P ∈ adjoin (adjoin ArtinGaloisStruct462 (range ξ)) (range η) := fun P =>
      IntermediateField.algebraMap_mem _ (⟨aeval ξ P, injDef_44 P⟩ : adjoin ArtinGaloisStruct462 (range ξ))
    have log_sum_prod_exists_lem : aeval η B ∈ (adjoin (adjoin ArtinGaloisStruct462 (range ξ)) (range η)).restrictScalars ArtinGaloisStruct462 := polynomial_rings_mem_of_mvpoly_poly_lem_102 (fun l =>
      (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 (subset_adjoin _ _ (mem_range_self l))) B
    obtain ⟨t, t1, t2⟩ := H (aeval ξ A * (aeval ξ r ^ q * aeval η B)) (mul_mem (m1 A)
      (mul_mem (pow_mem (m1 r) q) ((IntermediateField.mem_restrictScalars ArtinGaloisStruct462).1 log_sum_prod_exists_lem)))
    rw [mul_left_comm, mul_comm, ← eq_div_iff (pow_ne_zero q r2), Finset.sum_div] at t1
    rw [t1]
    refine sum_mem fun j _ => Submodule.subset_span ?_
    obtain ⟨J, _, τ, e⟩ := t2 j
    refine (mvpoly_poly_le_of_val_lem i (t j).2 fun O hO => ?_).imp fun Q k => ⟨j, k.1, by rw [k.2, mul_div_assoc]⟩
    rw [e]
    refine O.valuation.map_sum_le fun s _ => matrix_linear_eq_lem_12890 (fun O hO => ?_) _ O hO
    rw [map_mul, map_mul, pow_add, pow_add, mul_pow, val_fld_4770, ← map_pow (aeval η)]
    exact mul_le_mul' (mul_le_mul' (artin_galois_prop_of_mvpoly_poly_lem_138 ξ hA O hO) (hr B q hB O hO)) ((hr _ j ((totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ prop_fld_2294).trans_eq (mul_one _))) O hO).trans
        (pow_le_pow_right' (le_max_left _ _) (Nat.mul_le_mul_left _ j.2.le)))
theorem matrix_linear_eq_lem_1970 (int : CoreArithmeticNs1416) : IsFinrankExistsPred190 := fun N => by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), fun T S Ω' _ _ val_fld_48 η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[ArtinGaloisStruct462] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 val_fld_48 η' p q) = finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 (φ ∘ val_fld_48) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule ArtinGaloisStruct462 Ω => finrank ArtinGaloisStruct462 U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [schemes_curves_eq_of_mvpoly_poly_lem, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 (φ ∘ val_fld_48) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ val_fld_48 = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_step_hyp_47316 : ∀ s, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [artin_galois_le_lem_670 ξ l, al l]
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238, -⟩ := int T S Ω _ Sum.inl 1 h d t h_step_hyp_47316 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finrank_card_le_of_mvpoly_poly_lem (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_step_hyp_47316) (adjoin ArtinGaloisStruct462 (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin ArtinGaloisStruct462 (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (core_arithmetic_le_lem_14 ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := matrix_linear_le_of_finrank_tot_deg_lem (η := η) i r1 r2 (fun l => matrix_linear_le_lem_238 (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (polynomial_rings_le_lem_388 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := core_arithmetic_eq_lem_826 h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (polynomial_rings_le_lem_388 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith

end ArtinGaloisNs2890.K
