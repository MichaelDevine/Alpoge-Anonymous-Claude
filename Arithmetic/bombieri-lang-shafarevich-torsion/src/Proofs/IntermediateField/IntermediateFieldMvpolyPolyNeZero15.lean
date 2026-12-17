import Proofs.IntermediateField.IntermediateFieldMvpolyIdealExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.aux_sym_8990
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω Ω' ι : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

theorem aux_sym_31 [Fintype ι] [IsAlgClosed k] (E : IntermediateField k Ω) (y : ι → Ω) (n : ℕ)
    (hn : aux_sym_79 k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), aux_sym_407 E y' = aux_sym_407 E y → auxDef_1495 O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b := by
  obtain ⟨Ω₀, _, _, y₀, -, -, h⟩ := aux_decl_187 (aux_sym_407 E y) (RingHom.ker_isPrime _)
  letI : Algebra k Ω₀ := ((algebraMap E Ω₀).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E Ω₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : ∀ (φ : Ω₀ →ₐ[E] Ω) (a : Ω), a ∈ E ⊔ adjoin k (Set.range (φ ∘ y₀)) ↔ ∃ b ∈ adjoin E (Set.range y₀), φ b = a :=
    fun φ a => by
      rw [← restrictScalars_adjoin_eq_sup, Set.range_comp]
      exact of_alg_hom_lem φ _ a
  obtain ⟨φ, hφ⟩ := h Ω y rfl
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_sym_216 (k := k) (E := E) y₀ n ((aux_lem_12023 ((φ.comp (adjoin E (Set.range y₀)).val).restrictScalars k)
    (φ.comp (adjoin E (Set.range y₀)).val).toRingHom.injective _ fun a => isAlgebraic_algebraMap (⟨φ a, by
      rw [adjoin_union, adjoin_self, hφ]
      exact (hm φ _).2 ⟨a, a.2, rfl⟩⟩ : adjoin k ((E : Set Ω) ∪ Set.range y))).trans hn.le)
  refine ⟨(s1.image Subtype.val).toFinset, fun a ha => ?_, ?_⟩
  · obtain ⟨a, h1, rfl⟩ := (Set.Finite.mem_toFinset _).1 ha
    exact ⟨a.2, fun e => s2 ((Subtype.ext e : a = 0) ▸ h1)⟩
  rintro y' O I h1 hc hI hs ⟨a₀, ha₀, h0, h2⟩ a ha
  obtain ⟨ψ, rfl⟩ := h Ω y' h1
  obtain ⟨b, hb, rfl⟩ := (hm ψ a).1 ha
  have aux_sym_7610 : ∀ c : E, ψ.toRingHom (algebraMap E Ω₀ c) = c := ψ.commutes
  obtain ⟨r, c, e⟩ := aux_sym_7098 (O.comap ψ.toRingHom) I (comap_of_mvpoly_ideal_lem (ψ.restrictScalars k) hc) hI.ge (fun a ha => by
    rw [aux_lem_27450, aux_sym_7610]
    exact hs _ ((Set.Finite.mem_toFinset _).2 ⟨a, ha, rfl⟩)) ⟨a₀, ha₀⟩ (fun e => h0 (congrArg Subtype.val e))
    (by rw [Ne, aux_lem_27450, aux_sym_7610]; exact h2) b hb
  rw [comap_iff_of_ring_hom_lem, aux_sym_7610, map_pow, map_pow] at e
  exact ⟨r, c, c.2, e⟩

theorem aux_lem_29514 {σ : Type} (z : ι → Ω) (f : σ → ι) : aux_sym_407 k (z ∘ f) = (aux_sym_407 k z).comap (rename f) := Ideal.ext fun P => by
  rw [Ideal.mem_comap, aux_sym_407, aux_sym_407, RingHom.mem_ker, RingHom.mem_ker, aeval_rename]
theorem aux_sym_35 (φ : Ω →+* Ω) (h : ∀ c : k, φ (algebraMap k Ω c) = algebraMap k Ω c) {s : Set Ω} (hs : ∀ a ∈ s, φ a = a) {a : Ω}
    (ha : a ∈ adjoin k s) : φ a = a := by
  induction ha using adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap c => exact h c
  | add _ _ _ _ p q => rw [map_add, p, q]
  | inv _ _ p => rw [map_inv₀, p]
  | mul _ _ _ _ p q => rw [map_mul, p, q]
theorem eq_of_alg_hom_lem_125 (φ : Ω →ₐ[k] Ω') (q : ι → Ω) : aux_sym_138 (φ ∘ q) = φ '' aux_sym_138 q := Set.ext fun _ =>
  ⟨fun ⟨i, j, e⟩ => ⟨_, ⟨i, j, rfl⟩, (map_div₀ φ _ _).trans e.symm⟩, fun ⟨_, ⟨i, j, e⟩, e'⟩ => ⟨i, j, by
    rw [← e', e]
    exact map_div₀ φ _ _⟩⟩

theorem of_alg_hom_lem_152 {F L : Type} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra F Ω] [Algebra L Ω] [CharZero Ω]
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

variable [IsAlgClosed k] [CharZero k] {S : aux_sym_10109 k} (Q : Quot S)
theorem alg_hom_eq_lem_159 : ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Algebra k Ω₀) (y₀ : S.ι → Ω₀) (q₀ : Q.T.ι → Ω₀),
    aux_sym_407 k (Sum.elim y₀ q₀) = Q.D ∧ S.AuxStruct27 y₀ ∧ Q.T.AuxStruct27 q₀ ∧ (∀ a ∈ adjoin k (aux_sym_138 q₀), IsAlgebraic (S.aux_sym_4696 y₀) a) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω), aux_sym_407 k (Sum.elim y q) = Q.D →
      ∃ φ : Ω₀ →ₐ[k] Ω, y = φ ∘ y₀ ∧ q = φ ∘ q₀ := by
  obtain ⟨K, _, _, z, h1, h2, h3⟩ := aux_decl_187 Q.D Q.prime
  obtain ⟨y, q, rfl⟩ : ∃ y q, z = Sum.elim y q := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  have h4 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y' : S.ι → Ω) (q' : Q.T.ι → Ω), aux_sym_407 k (Sum.elim y' q') = Q.D →
      ∃ φ : K →ₐ[k] Ω, y' = φ ∘ y ∧ q' = φ ∘ q := fun Ω _ _ y' q' h => (h3 Ω _ h).imp fun φ e =>
    ⟨funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
  have hy : S.AuxStruct27 y := (aux_lem_29514 (Sum.elim y q) Sum.inl).trans (h1 ▸ Q.left)
  have hq : Q.T.AuxStruct27 q := (aux_lem_29514 (Sum.elim y q) Sum.inr).trans (h1 ▸ Q.right)
  refine ⟨K, inferInstance, inferInstance, y, q, h1, hy, hq, fun a ha => ?_, h4⟩
  have hj : q (.inl ⟨0, Q.T.pos⟩) ≠ 0 := fun e => X_ne_zero (R := k) (⟨0, Q.T.pos⟩ : Fin Q.T.n) (Q.T.indep _ (by
    rw [← show aux_sym_407 k q = Q.T.I from hq, rename_X, aux_sym_407, RingHom.mem_ker, aeval_X, e]))
  have hs : ∀ c : K, Q.D ≤ aux_sym_407 k (Sum.elim y (c • q)) := fun c => by
    have := Q.scale K y q 1 c h1.ge
    rwa [one_smul] at this
  obtain ⟨L, hL⟩ : ∃ L, L = adjoin (S.aux_sym_4696 y) (aux_sym_138 q) := ⟨_, rfl⟩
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
      rw [aux_sym_407, RingHom.mem_ker, hb, smul_inv_smul₀ hc'] at this
      exact h1.le this) (hs _))
    have aux_sym_7858 : ∀ j, φ (q j) = algebraMap k K c * q j := fun j => (congrFun e2 j).symm
    have aux_sym_755 : ∀ b ∈ S.aux_sym_4696 y, φ.toRingHom b = b := fun b hb =>
      aux_sym_35 φ.toRingHom φ.commutes (Set.forall_mem_range.2 fun i => (congrFun e1 i).symm) hb
    have aux_sym_6595 : ∀ b ∈ aux_sym_138 q, φ.toRingHom b = b := by
      rintro _ ⟨i, j, rfl⟩
      exact (map_div₀ φ _ _).trans (by rw [aux_sym_7858, aux_sym_7858, mul_div_mul_left _ _ hc'])
    have aux_sym_8197 : ∀ b : L, φ.toRingHom b = b := fun b => aux_sym_35 (k := S.aux_sym_4696 y) φ.toRingHom (fun b => aux_sym_755 b b.2) aux_sym_6595 (hL.le b.2)
    exact ⟨⟨φ.toRingHom, aux_sym_8197⟩, aux_sym_7858⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have e1 : Algebra.trdeg k (S.aux_sym_4696 y) = S.n := (S.aux_iff_lem_112 hy.ge).1 hy
  have aux_sym_10106 : Algebra.IsAlgebraic (S.aux_sym_4696 y) L := of_alg_hom_lem_152 (k := k) (fun _ => rfl) e1 (h2.trans Q.trdeg) hj fun m =>
    (h5 (m + 1 : ℕ) (Nat.cast_ne_zero.2 m.succ_ne_zero)).imp fun φ hφ => by rw [hφ, map_natCast]
  have h7 : adjoin k (aux_sym_138 q) ≤ L.restrictScalars k := adjoin_le_iff.2 fun z hz => hL.ge (subset_adjoin _ _ hz)
  exact (aux_sym_10106.1 ⟨a, h7 ha⟩).algHom L.val

theorem ideal_ne_zero_lem_12 : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), aux_sym_407 k (Sum.elim y q) = Q.D → S.AuxNs190 D → D ∉ C → auxDef_1495 O y D →
    (∃ a ∈ adjoin k (aux_sym_138 q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      auxDef_13906 O (S.aux_sym_4696 y) (adjoin k (aux_sym_138 q)) ∧ auxDef_13906 O (adjoin k (aux_sym_138 q)) (S.aux_sym_4696 y) := by
  obtain ⟨K, _, _, y, q, -, hy, -, h1, h2⟩ := alg_hom_eq_lem_159 Q
  obtain ⟨n, hn⟩ : ∃ n, S.n = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos S.pos).symm⟩
  have h3 : ∀ a ∈ adjoin (adjoin k (aux_sym_138 q)) (Set.range y), a ∈ algebraicClosure (S.aux_sym_4696 y) K := fun a ha => by
    induction ha using adjoin_induction with
    | mem z hz => exact (algebraicClosure (S.aux_sym_4696 y) K).algebraMap_mem ⟨z, subset_adjoin _ _ hz⟩
    | algebraMap c => exact mem_algebraicClosure_iff.2 (h1 c c.2)
    | add _ _ _ _ p q => exact add_mem p q
    | inv _ _ p => exact inv_mem p
    | mul _ _ _ _ p q => exact mul_mem p q
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_sym_216 (k := k) (E := adjoin k (aux_sym_138 q)) y n
    ((aux_lem_12023 ((adjoin (adjoin k (aux_sym_138 q)) (Set.range y)).val.restrictScalars k) Subtype.val_injective (Set.range y)
      fun a => mem_algebraicClosure_iff.1 (h3 a a.2)).trans (((S.aux_iff_lem_112 hy.ge).1 hy).trans (congrArg _ hn)).le)
  haveI : CharZero (S.aux_sym_4696 y) := charZero_of_injective_algebraMap (algebraMap k (S.aux_sym_4696 y)).injective
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := alg_hom_eq_lem_107 (k := k) (F := S.aux_sym_4696 y) (fun c => ⟨algebraMap k _ c, rfl⟩)
    (aux_sym_138 q ∪ (Subtype.val '' s ∪ (fun a : adjoin k (aux_sym_138 q) => (a : K)⁻¹) '' s))
    (((Set.finite_range fun p : Q.T.ι × Q.T.ι => q p.1 / q p.2).subset (by rintro _ ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩)).union
      ((s1.image _).union (s1.image _))) fun a ha => (minpoly.irreducible (h1 a (by
        rcases ha with ha | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩
        exacts [subset_adjoin _ _ ha, b.2, inv_mem b.2])).isIntegral).separable
  have hf : ∀ w : S.aux_sym_4696 y, ∃ P R : S.R, R ∉ S.I ∧ (w : K) = aeval y P / aeval y R := fun w => by
    obtain ⟨P, R, e⟩ := (mem_adjoin_range_iff k y w).1 w.2
    by_cases h0 : aeval y R = 0
    · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, by rw [e, h0, div_zero, map_zero, zero_div]⟩
    · exact ⟨P, R, fun h => h0 (hy.ge h), e⟩
  choose P R r1 r2 using hf
  refine ⟨⋃ w ∈ W, {D | S.AuxNs190 D ∧ R w ∈ D}, aux_sym_3055.biUnion fun w _ => S.aux_mem_lem_762 (r1 w), ?_⟩
  rintro Ω _ _ y' q' O I h hI hC hc ⟨a₀, ha₀, h0, h4⟩
  obtain ⟨φ, rfl, rfl⟩ := h2 Ω y' q' h
  have hc' := comap_of_mvpoly_ideal_lem φ hc
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_2416 _ hc'.1 fun w hw => by
    show (w : K) ∈ O.comap φ.toRingHom
    rw [r2, div_eq_mul_inv]
    exact mul_mem (aux_sym_8037 hc'.1 hc'.2.1 _) (aux_mem_lem_1759 (le_antisymm (aux_lem_507 (aux_sym_8037 hc'.1 hc'.2.1 _))
      (not_lt.1 fun e => hC (Set.mem_biUnion hw ⟨hI, (hc'.2.2 _).2 e⟩)))).2
  have m1 : ∀ a, a ∈ adjoin k (aux_sym_138 (φ ∘ q)) ↔ ∃ b ∈ adjoin k (aux_sym_138 q), φ b = a := fun a => by rw [eq_of_alg_hom_lem_125, of_alg_hom_lem]
  have aux_sym_1112 : ∀ a, a ∈ S.aux_sym_4696 (φ ∘ y) ↔ ∃ b ∈ S.aux_sym_4696 y, φ b = a := fun a => by
    rw [AuxStruct217.aux_sym_4696, Set.range_comp, of_alg_hom_lem]
    rfl
  obtain ⟨a₁, ha₁, rfl⟩ := (m1 a₀).1 ha₀
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (aux_sym_1112 a).1 ha
    have h5 := hI.2.2
    rw [show (S.n : Cardinal) = (n : Cardinal) + 1 by rw [hn, Nat.cast_succ], Cardinal.add_one_inj] at h5
    have aux_sym_10106 : S.aux_sym_4696 y ≤ (adjoin (adjoin k (aux_sym_138 q)) (Set.range y)).restrictScalars k :=
      adjoin_le_iff.2 (subset_adjoin (adjoin k (aux_sym_138 q)) (Set.range y))
    obtain ⟨r, c, e⟩ := aux_sym_7098 _ I hc' h5.ge (fun a ha => aux_sym_9398 (fun e => s2 ((Subtype.ext e : a = 0) ▸ ha))
      (u1 _ (Or.inr (Or.inl ⟨a, ha, rfl⟩))) (u1 _ (Or.inr (Or.inr ⟨a, ha, rfl⟩)))) ⟨a₁, ha₁⟩
      (fun e => h0 (by rw [show a₁ = 0 from congrArg Subtype.val e, map_zero])) (fun e => h4 ((aux_lem_27450 _ _ _).1 e)) b (aux_sym_10106 hb)
    rw [ringExpChar.eq_one k, one_pow, pow_one, comap_iff_of_ring_hom_lem] at e
    exact ⟨φ c, (m1 _).2 ⟨c, c.2, rfl⟩, e⟩
  · obtain ⟨b, hb, rfl⟩ := (m1 a).1 ha
    obtain ⟨c, e⟩ := aux_sym_8753 b ((adjoin_le_iff (T := (adjoin (S.aux_sym_4696 y) _).restrictScalars k)).2
      (Set.subset_union_left.trans (subset_adjoin (S.aux_sym_4696 y) _)) hb)
    exact ⟨φ c, (aux_sym_1112 _).2 ⟨c, c.2, rfl⟩, (comap_iff_of_ring_hom_lem _ _ _ _).1 e⟩

end
end aux_sym_10583.aux_sym_8990
