import Proofs.PolynomialRings.ArtinGaloisNs2586MatrixLinearStruct10
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2586
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω Ω' ι : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

theorem mvpoly_poly_val_exists_lem [Fintype ι] [IsAlgClosed k] (E : IntermediateField k Ω) (y : ι → Ω) (n : ℕ)
    (hn : mvpoly_poly_eq_lem_4 k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), polyIdealPrimeDef E y' = polyIdealPrimeDef E y → IsMvpolyPolyPropPred34 O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b := by
  obtain ⟨Ω₀, _, _, y₀, -, -, h⟩ := mvpolyPolySumDef (polyIdealPrimeDef E y) (RingHom.ker_isPrime _)
  letI : Algebra k Ω₀ := ((algebraMap E Ω₀).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E Ω₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : ∀ (φ : Ω₀ →ₐ[E] Ω) (a : Ω), a ∈ E ⊔ adjoin k (Set.range (φ ∘ y₀)) ↔ ∃ b ∈ adjoin E (Set.range y₀), φ b = a :=
    fun φ a => by
      rw [← restrictScalars_adjoin_eq_sup, Set.range_comp]
      exact polynomial_rings_iff_lem_2 φ _ a
  obtain ⟨φ, hφ⟩ := h Ω y rfl
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := matrix_linear_prop_of_matrix_lem (k := k) (E := E) y₀ n ((artin_galois_le_lem_1308 ((φ.comp (adjoin E (Set.range y₀)).val).restrictScalars k)
    (φ.comp (adjoin E (Set.range y₀)).val).toRingHom.injective _ fun a => isAlgebraic_algebraMap (⟨φ a, by
      rw [adjoin_union, adjoin_self, hφ]
      exact (hm φ _).2 ⟨a, a.2, rfl⟩⟩ : adjoin k ((E : Set Ω) ∪ Set.range y))).trans hn.le)
  refine ⟨(s1.image Subtype.val).toFinset, fun a ha => ?_, ?_⟩
  · obtain ⟨a, h1, rfl⟩ := (Set.Finite.mem_toFinset _).1 ha
    exact ⟨a.2, fun e => s2 ((Subtype.ext e : a = 0) ▸ h1)⟩
  rintro y' O I h1 hc hI hs ⟨a₀, ha₀, h0, h2⟩ a ha
  obtain ⟨ψ, rfl⟩ := h Ω y' h1
  obtain ⟨b, hb, rfl⟩ := (hm ψ a).1 ha
  have abs_eq_lem_1044 : ∀ c : E, ψ.toRingHom (algebraMap E Ω₀ c) = c := ψ.commutes
  obtain ⟨r, c, e⟩ := witt_subspace_eq_lem_2272 (O.comap ψ.toRingHom) I (polynomial_rings_prop_of_mvpoly_poly_lem_932 (ψ.restrictScalars k) hc) hI.ge (fun a ha => by
    rw [matrix_eq_lem_2506, abs_eq_lem_1044]
    exact hs _ ((Set.Finite.mem_toFinset _).2 ⟨a, ha, rfl⟩)) ⟨a₀, ha₀⟩ (fun e => h0 (congrArg Subtype.val e))
    (by rw [Ne, matrix_eq_lem_2506, abs_eq_lem_1044]; exact h2) b hb
  rw [val_iff_lem_20, abs_eq_lem_1044, map_pow, map_pow] at e
  exact ⟨r, c, c.2, e⟩

theorem ideal_mem_lem_218 {σ : Type} (z : ι → Ω) (f : σ → ι) : polyIdealPrimeDef k (z ∘ f) = (polyIdealPrimeDef k z).comap (rename f) := Ideal.ext fun P => by
  rw [Ideal.mem_comap, polyIdealPrimeDef, polyIdealPrimeDef, RingHom.mem_ker, RingHom.mem_ker, aeval_rename]
theorem polynomial_rings_exists_lem (φ : Ω →+* Ω) (h : ∀ c : k, φ (algebraMap k Ω c) = algebraMap k Ω c) {s : Set Ω} (hs : ∀ a ∈ s, φ a = a) {a : Ω}
    (ha : a ∈ adjoin k s) : φ a = a := by
  induction ha using adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap c => exact h c
  | add _ _ _ _ p q => rw [map_add, p, q]
  | inv _ _ p => rw [map_inv₀, p]
  | mul _ _ _ _ p q => rw [map_mul, p, q]
theorem artin_galois_eq_lem_4194 (φ : Ω →ₐ[k] Ω') (q : ι → Ω) : linear_recurrence_le_lem (φ ∘ q) = φ '' linear_recurrence_le_lem q := Set.ext fun _ =>
  ⟨fun ⟨i, j, e⟩ => ⟨_, ⟨i, j, rfl⟩, (map_div₀ φ _ _).trans e.symm⟩, fun ⟨_, ⟨i, j, e⟩, e'⟩ => ⟨i, j, by
    rw [← e', e]
    exact map_div₀ φ _ _⟩⟩

theorem artin_galois_prop_lem_2092 {F L : Type} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra F Ω] [Algebra L Ω] [CharZero Ω]
    [IsScalarTower F L Ω] (h0 : ∀ c, algebraMap k Ω c = algebraMap F Ω (algebraMap k F c)) {n : ℕ}
    (h1 : Algebra.trdeg k F = n) (h2 : Algebra.trdeg k Ω = n + 1) {x : Ω}
    (hx : x ≠ 0) (h : ∀ m : ℕ, ∃ φ : Ω →ₐ[L] Ω, φ x = (m + 1 : ℕ) * x) : Algebra.IsAlgebraic F L := by
  haveI := IsScalarTower.of_algebraMap_eq h0
  haveI : Algebra.Transcendental L Ω := by
    refine ⟨x, ?_⟩
    rintro ⟨p, hp, h0⟩
    have e1 : ∀ m : ℕ, ((m + 1 : ℕ) : Ω) * x ∈ p.rootSet Ω := fun m => by
      obtain ⟨φ, hφ⟩ := h m
      rw [Polynomial.mem_rootSet_of_ne hp, ← hφ, Polynomial.aeval_algHom_apply, h0, map_zero]
    refine Set.infinite_of_injective_forall_mem (fun m m' e => ?_) e1 (p.rootSet_finite Ω)
    have e2 : m + 1 = m' + 1 := Nat.cast_injective (mul_right_cancel₀ hx e)
    omega
  refine trdeg_eq_zero_iff.1 (by_contra fun h => ?_)
  have := add_le_add h1.ge (add_le_add (Cardinal.one_le_iff_ne_zero.2 h) (Cardinal.one_le_iff_pos.2 (trdeg_pos L Ω)))
  rw [trdeg_add_eq F L (A := Ω), trdeg_add_eq k F (A := Ω), h2] at this
  norm_cast at this
  omega

variable [IsAlgClosed k] [CharZero k] {S : WittSubspaceNs1120 k} (Q : Quot S)
theorem artin_galois_eq_lem_4298 : ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Algebra k Ω₀) (y₀ : S.ι → Ω₀) (q₀ : Q.T.ι → Ω₀),
    polyIdealPrimeDef k (Sum.elim y₀ q₀) = Q.D ∧ S.GeneralPosition y₀ ∧ Q.T.GeneralPosition q₀ ∧ (∀ a ∈ adjoin k (linear_recurrence_le_lem q₀), IsAlgebraic (S.polynomialRingsDef_528 y₀) a) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω), polyIdealPrimeDef k (Sum.elim y q) = Q.D →
      ∃ φ : Ω₀ →ₐ[k] Ω, y = φ ∘ y₀ ∧ q = φ ∘ q₀ := by
  obtain ⟨K, _, _, z, h1, h2, h3⟩ := mvpolyPolySumDef Q.D Q.prime
  obtain ⟨y, q, rfl⟩ : ∃ y q, z = Sum.elim y q := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  have h4 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y' : S.ι → Ω) (q' : Q.T.ι → Ω), polyIdealPrimeDef k (Sum.elim y' q') = Q.D →
      ∃ φ : K →ₐ[k] Ω, y' = φ ∘ y ∧ q' = φ ∘ q := fun Ω _ _ y' q' h => (h3 Ω _ h).imp fun φ e =>
    ⟨funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
  have hy : S.GeneralPosition y := (ideal_mem_lem_218 (Sum.elim y q) Sum.inl).trans (h1 ▸ Q.left)
  have hq : Q.T.GeneralPosition q := (ideal_mem_lem_218 (Sum.elim y q) Sum.inr).trans (h1 ▸ Q.right)
  refine ⟨K, inferInstance, inferInstance, y, q, h1, hy, hq, fun a ha => ?_, h4⟩
  have hj : q (.inl ⟨0, Q.T.pos⟩) ≠ 0 := fun e => X_ne_zero (R := k) (⟨0, Q.T.pos⟩ : Fin Q.T.n) (Q.T.indep _ (by
    rw [← show polyIdealPrimeDef k q = Q.T.I from hq, rename_X, polyIdealPrimeDef, RingHom.mem_ker, aeval_X, e]))
  have hs : ∀ c : K, Q.D ≤ polyIdealPrimeDef k (Sum.elim y (c • q)) := fun c => by
    have := Q.scale K y q 1 c h1.ge
    rwa [one_smul] at this
  obtain ⟨L, hL⟩ : ∃ L, L = adjoin (S.polynomialRingsDef_528 y) (linear_recurrence_le_lem q) := ⟨_, rfl⟩
  have h5 : ∀ c : k, c ≠ 0 → ∃ φ : K →ₐ[L] K, ∀ j, φ (q j) = algebraMap k K c * q j := fun c hc => by
    have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
    obtain ⟨φ, e1, e2⟩ := h4 K y (algebraMap k K c • q) (le_antisymm (fun P hP => by
      have hb : ∀ q' : Q.T.ι → K, aeval (Sum.elim y q') (bind₁ (Sum.elim (fun i => X (.inl i)) fun j => C c * X (.inr j)) P) =
          aeval (Sum.elim y (algebraMap k K c • q')) P := fun q' => by
        rw [aeval_bind₁]
        congr 2
        funext o
        cases o <;> simp [Algebra.smul_def]
      have := hs (algebraMap k K c)⁻¹ (h1.le ((hb q).trans hP))
      rw [polyIdealPrimeDef, RingHom.mem_ker, hb, smul_inv_smul₀ hc'] at this
      exact h1.le this) (hs _))
    have matrix_linear_eq_lem_9940 : ∀ j, φ (q j) = algebraMap k K c * q j := fun j => (congrFun e2 j).symm
    have matrix_linear_eq_lem_662 : ∀ b ∈ S.polynomialRingsDef_528 y, φ.toRingHom b = b := fun b hb =>
      polynomial_rings_exists_lem φ.toRingHom φ.commutes (Set.forall_mem_range.2 fun i => (congrFun e1 i).symm) hb
    have matrix_linear_eq_lem_8308 : ∀ b ∈ linear_recurrence_le_lem q, φ.toRingHom b = b := by
      rintro _ ⟨i, j, rfl⟩
      exact (map_div₀ φ _ _).trans (by rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940, mul_div_mul_left _ _ hc'])
    have core_arithmetic_eq_lem_18972 : ∀ b : L, φ.toRingHom b = b := fun b => polynomial_rings_exists_lem (k := S.polynomialRingsDef_528 y) φ.toRingHom (fun b => matrix_linear_eq_lem_662 b b.2) matrix_linear_eq_lem_8308 (hL.le b.2)
    exact ⟨⟨φ.toRingHom, core_arithmetic_eq_lem_18972⟩, matrix_linear_eq_lem_9940⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have e1 : Algebra.trdeg k (S.polynomialRingsDef_528 y) = S.n := (S.prime_iff_lem_2 hy.ge).1 hy
  have core_arithmetic_eq_lem_23628 : Algebra.IsAlgebraic (S.polynomialRingsDef_528 y) L := artin_galois_prop_lem_2092 (k := k) (fun _ => rfl) e1 (h2.trans Q.trdeg) hj fun m =>
    (h5 (m + 1 : ℕ) (Nat.cast_ne_zero.2 m.succ_ne_zero)).imp fun φ hφ => by rw [hφ, map_natCast]
  have h7 : adjoin k (linear_recurrence_le_lem q) ≤ L.restrictScalars k := adjoin_le_iff.2 fun z hz => hL.ge (subset_adjoin _ _ hz)
  exact (core_arithmetic_eq_lem_23628.1 ⟨a, h7 ha⟩).algHom L.val

theorem ideal_val_exists_lem : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), polyIdealPrimeDef k (Sum.elim y q) = Q.D → S.ArtinGaloisNs28 D → D ∉ C → IsMvpolyPolyPropPred34 O y D →
    (∃ a ∈ adjoin k (linear_recurrence_le_lem q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      IsValExistsPred116 O (S.polynomialRingsDef_528 y) (adjoin k (linear_recurrence_le_lem q)) ∧ IsValExistsPred116 O (adjoin k (linear_recurrence_le_lem q)) (S.polynomialRingsDef_528 y) := by
  obtain ⟨K, _, _, y, q, -, hy, -, h1, h2⟩ := artin_galois_eq_lem_4298 Q
  obtain ⟨n, hn⟩ : ∃ n, S.n = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos S.pos).symm⟩
  have h3 : ∀ a ∈ adjoin (adjoin k (linear_recurrence_le_lem q)) (Set.range y), a ∈ algebraicClosure (S.polynomialRingsDef_528 y) K := fun a ha => by
    induction ha using adjoin_induction with
    | mem z hz => exact (algebraicClosure (S.polynomialRingsDef_528 y) K).algebraMap_mem ⟨z, subset_adjoin _ _ hz⟩
    | algebraMap c => exact mem_algebraicClosure_iff.2 (h1 c c.2)
    | add _ _ _ _ p q => exact add_mem p q
    | inv _ _ p => exact inv_mem p
    | mul _ _ _ _ p q => exact mul_mem p q
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := matrix_linear_prop_of_matrix_lem (k := k) (E := adjoin k (linear_recurrence_le_lem q)) y n
    ((artin_galois_le_lem_1308 ((adjoin (adjoin k (linear_recurrence_le_lem q)) (Set.range y)).val.restrictScalars k) Subtype.val_injective (Set.range y)
      fun a => mem_algebraicClosure_iff.1 (h3 a a.2)).trans (((S.prime_iff_lem_2 hy.ge).1 hy).trans (congrArg _ hn)).le)
  haveI : CharZero (S.polynomialRingsDef_528 y) := charZero_of_injective_algebraMap (algebraMap k (S.polynomialRingsDef_528 y)).injective
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := val_eq_of_separable_lem_2 (k := k) (F := S.polynomialRingsDef_528 y) (fun c => ⟨algebraMap k _ c, rfl⟩)
    (linear_recurrence_le_lem q ∪ (Subtype.val '' s ∪ (fun a : adjoin k (linear_recurrence_le_lem q) => (a : K)⁻¹) '' s))
    (((Set.finite_range fun p : Q.T.ι × Q.T.ι => q p.1 / q p.2).subset (by rintro _ ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩)).union
      ((s1.image _).union (s1.image _))) fun a ha => (minpoly.irreducible (h1 a (by
        rcases ha with ha | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩
        exacts [subset_adjoin _ _ ha, b.2, inv_mem b.2])).isIntegral).separable
  have hf : ∀ w : S.polynomialRingsDef_528 y, ∃ P R : S.R, R ∉ S.I ∧ (w : K) = aeval y P / aeval y R := fun w => by
    obtain ⟨P, R, e⟩ := (mem_adjoin_range_iff k y w).1 w.2
    by_cases h0 : aeval y R = 0
    · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, by rw [e, h0, div_zero, map_zero, zero_div]⟩
    · exact ⟨P, R, fun h => h0 (hy.ge h), e⟩
  choose P R r1 r2 using hf
  refine ⟨⋃ w ∈ W, {D | S.ArtinGaloisNs28 D ∧ R w ∈ D}, abelianHeightsDef_260.biUnion fun w _ => S.abs_mem_lem_112 (r1 w), ?_⟩
  rintro Ω _ _ y' q' O I h hI hC hc ⟨a₀, ha₀, h0, h4⟩
  obtain ⟨φ, rfl, rfl⟩ := h2 Ω y' q' h
  have hc' := polynomial_rings_prop_of_mvpoly_poly_lem_932 φ hc
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := complexAnalyticDef_38 _ hc'.1 fun w hw => by
    show (w : K) ∈ O.comap φ.toRingHom
    rw [r2, div_eq_mul_inv]
    exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hc'.1 hc'.2.1 _) (artin_galois_mem_of_val_lem_34 (le_antisymm (matrix_linear_le_lem_42 (artin_galois_mem_of_mvpoly_poly_lem_90 hc'.1 hc'.2.1 _))
      (not_lt.1 fun e => hC (Set.mem_biUnion hw ⟨hI, (hc'.2.2 _).2 e⟩)))).2
  have m1 : ∀ a, a ∈ adjoin k (linear_recurrence_le_lem (φ ∘ q)) ↔ ∃ b ∈ adjoin k (linear_recurrence_le_lem q), φ b = a := fun a => by rw [artin_galois_eq_lem_4194, polynomial_rings_iff_lem_2]
  have log_sum_prod_exists_lem : ∀ a, a ∈ S.polynomialRingsDef_528 (φ ∘ y) ↔ ∃ b ∈ S.polynomialRingsDef_528 y, φ b = a := fun a => by
    rw [ArtinGaloisNs1976.polynomialRingsDef_528, Set.range_comp, polynomial_rings_iff_lem_2]
    rfl
  obtain ⟨a₁, ha₁, rfl⟩ := (m1 a₀).1 ha₀
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (log_sum_prod_exists_lem a).1 ha
    have h5 := hI.2.2
    rw [show (S.n : Cardinal) = (n : Cardinal) + 1 by rw [hn, Nat.cast_succ], Cardinal.add_one_inj] at h5
    have core_arithmetic_eq_lem_23628 : S.polynomialRingsDef_528 y ≤ (adjoin (adjoin k (linear_recurrence_le_lem q)) (Set.range y)).restrictScalars k :=
      adjoin_le_iff.2 (subset_adjoin (adjoin k (linear_recurrence_le_lem q)) (Set.range y))
    obtain ⟨r, c, e⟩ := witt_subspace_eq_lem_2272 _ I hc' h5.ge (fun a ha => val_mem_lem_76 (fun e => s2 ((Subtype.ext e : a = 0) ▸ ha))
      (u1 _ (Or.inr (Or.inl ⟨a, ha, rfl⟩))) (u1 _ (Or.inr (Or.inr ⟨a, ha, rfl⟩)))) ⟨a₁, ha₁⟩
      (fun e => h0 (by rw [show a₁ = 0 from congrArg Subtype.val e, map_zero])) (fun e => h4 ((matrix_eq_lem_2506 _ _ _).1 e)) b (core_arithmetic_eq_lem_23628 hb)
    rw [ringExpChar.eq_one k, one_pow, pow_one, val_iff_lem_20] at e
    exact ⟨φ c, (m1 _).2 ⟨c, c.2, rfl⟩, e⟩
  · obtain ⟨b, hb, rfl⟩ := (m1 a).1 ha
    obtain ⟨c, e⟩ := core_arithmetic_eq_lem_20322 b ((adjoin_le_iff (T := (adjoin (S.polynomialRingsDef_528 y) _).restrictScalars k)).2
      (Set.subset_union_left.trans (subset_adjoin (S.polynomialRingsDef_528 y) _)) hb)
    exact ⟨φ c, (log_sum_prod_exists_lem _).2 ⟨c, c.2, rfl⟩, (val_iff_lem_20 _ _ _ _).1 e⟩

end
end ArtinGaloisNs3042.ArtinGaloisNs2586
