import Proofs.MvPolynomial.MvpolySubfieldComplexDefs
import Proofs.Scheme.SchemeMvpolyIdealMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.aux_sym_5125
open aux_sym_9078 Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_eq_lem_3687 (hL2 : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) ∧ aux_sym_47 δ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := by
    ext i j
    simp [aux_sym_345, Matrix.mul_apply]
  obtain ⟨h_step_353, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_step_353⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem aux_eq_lem_463 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  have aux_sym_3753 : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := by
    ext i j
    simp [aux_sym_345, Matrix.one_apply]
  rw [(hL2 g).1, aux_sym_3753, ((hL2 g).2.2.1 τ).1]

theorem aux_eq_lem_11418 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 τ) = τ := by
  rw [← (aux_eq_lem_3687 hL2 _ _ hτ).1, inv_mul_cancel, aux_eq_lem_463 hL2]

theorem aux_eq_lem_6833 (hL2 : AuxNs459) {M : ℕ} {V : Set (aux_sym_3628 g)} (hV : aux_sym_223 (complexDef_327 M) V)
    (hinv : aux_sym_1032 (aux_sym_472 g M) V = V) (γ h : aux_sym_5458 g) (hh : h ∈ aux_sym_472 g M) :
    aux_sym_47 (γ * h).1 '' V = aux_sym_47 γ.1 '' V := by
  have hVs : V ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ aux_sym_472 g M, ∀ τ ∈ V, aux_sym_47 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨aux_sym_47 h.1 τ, hmem h hh τ hτ, ((aux_eq_lem_3687 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨aux_sym_47 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (aux_eq_lem_3687 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem aux_eq_lem_11103 (hL2 : AuxNs459) (aux_sym_9280 : aux_sym_11004) (γ : aux_sym_5458 g) {p : aux_sym_3628 g} (hp : p ∈ aux_sym_5808 g)
    {𝔥 : Lie g} {N : ℕ} (hA : aux_sym_7570 𝔥 p) (h_step_23904 : aux_sym_5355 𝔥 p = sd p) (hD : AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N) :
    ∃ h_step_36266 : Lie g, aux_sym_7570 h_step_36266 (aux_sym_47 γ.1 p) ∧ aux_sym_5355 h_step_36266 (aux_sym_47 γ.1 p) = sd (aux_sym_47 γ.1 p) ∧ AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, aux_sym_2202, h_step_12352⟩ := aux_sym_9280 g _ hα
  obtain ⟨h_step_36266, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_step_12352 𝔥 h_step_36266 h'
  obtain ⟨-, -, hadm, -, h_step_41197⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨h_step_36266, hadm hA, by rw [h_step_41197, h_step_23904, (aux_sym_2202 p hp).2.1], hden γ rfl N hD⟩

theorem aux_lem_13846 (hL2 : AuxNs459) (aux_sym_9280 : aux_sym_11004) (γ : aux_sym_5458 g) {p : aux_sym_3628 g} (hp : p ∈ aux_sym_5808 g) :
    sd (aux_sym_47 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((aux_sym_9280 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem eq_of_complex_lem_501 (aux_sym_9456 : aux_sym_10759) (aux_sym_7102 : AuxNs5361) (h_step_21490 : aux_sym_5844) {𝔥 : Lie g} {N : ℕ} {v : aux_decl_822 g ℤ}
    {p q : aux_sym_3628 g} (hA : aux_sym_7570 𝔥 p) (h_step_23904 : aux_sym_5355 𝔥 p = sd p) (aux_sym_6589 : AuxNs244 𝔥 N v) (hq : q ∈ aux_sym_5808 g)
    (hk : AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : aux_sym_7570 𝔥 q ∧ aux_sym_5355 𝔥 q = sd q := by
  obtain ⟨h_step_28412, hdom, hdn, hda, -⟩ := (aux_sym_7102 g p).2.1 𝔥 hA
  have hnq : aux_sym_5787 𝔥 q := (h_step_21490 g 𝔥 N v p h_step_28412 aux_sym_6589 q hq).1 hk
  have h_step_49406 : q ∈ aux_sym_108 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_step_49406, ?_⟩
  rw [((aux_sym_9456 g 𝔥 p h_step_28412).2.1 q (hdom ▸ h_step_49406)).2.2, h_step_23904, hs]

theorem aux_lem_20990 (aux_sym_7102 : AuxNs5361) (h_step_21490 : aux_sym_5844) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, AuxNs143 c τ → aux_sym_5787 𝔩 τ →
      AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N → ∃ v : aux_decl_822 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : aux_sym_3628 g} (hτ : AuxNs143 c τ) {𝔥 : Lie g} {N : ℕ} (h_step_38920 : N ≤ T)
    (hA : aux_sym_7570 𝔥 τ) (hD : AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N) :
    ∃ v : aux_decl_822 g ℤ, AuxNs244 𝔥 N v ∧ AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_step_28412 : aux_sym_5787 𝔥 τ := ((aux_sym_7102 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, aux_sym_6589⟩ := hC 𝔥 τ N hτ h_step_28412 hD
  have hp : AuxNs244 𝔥 N v := ⟨hD.1, aux_sym_6589⟩
  refine ⟨v, hp, (h_step_21490 g 𝔥 N v τ h_step_28412 hp τ hA.1).2 h_step_28412, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_step_38920
  have aux_sym_6804 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by
  simpa [aux_sym_345] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem aux_eq_lem_2299 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [(hL2 g).1, show aux_sym_345 ((1 : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 by simp [aux_sym_345]]
  exact ((hL2 g).2.2.1 τ).1

theorem aux_sym_9938 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).1

theorem aux_eq_lem_2185 (hL2 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, aux_sym_2869]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ (aux_sym_2720 δ).1

theorem aux_eq_lem_9749 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (-γ.1) τ = aux_sym_47 γ.1 τ := by
  obtain ⟨hq, aux_sym_2720, h1, hα⟩ := hL2 g
  have hm : (-1 : AuxNs196 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : aux_sym_345 (-γ.1) = -1 * aux_sym_345 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem eq_of_subgroup_finset_lem_3 (hL2 : AuxNs459) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hl : AuxNs5727 g M 𝒯)
    {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Over Γ M) {D : Set (aux_sym_3628 g)} (hD : D ⊆ aux_sym_5808 g) :
    aux_sym_1032 Γ (aux_sym_1032 (aux_sym_472 g M) D) = aux_sym_1032 Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.aux_sym_6874 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (aux_eq_lem_2185 hL2 γ s (hD hτ')).symm
    · let t : aux_sym_5458 g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [aux_eq_lem_2185 hL2 γ t (hD hτ')]
      exact congrArg (aux_sym_47 γ.1) (aux_eq_lem_9749 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (aux_sym_472 g M).one_mem, τ', hτ', (aux_eq_lem_2299 hL2 τ').symm⟩, rfl⟩

theorem eq_of_subgroup_lem_24 (hL2 : AuxNs459) {M : ℕ} (hst : (aux_sym_472 g M).FiniteIndex)
    (hinv : ∀ W, aux_sym_223 (complexDef_327 M) W → aux_sym_1032 (aux_sym_472 g M) W = W) (Γ : Subgroup (aux_sym_5458 g))
    {W : Set (aux_sym_3628 g)} (hW : aux_sym_223 (complexDef_327 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => aux_sym_47 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ aux_sym_472 g M, (fun τ => aux_sym_47 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ aux_sym_472 g M, (fun τ => aux_sym_47 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨aux_sym_47 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show aux_sym_47 s.1 (aux_sym_47 (s⁻¹).1 τ) = τ
    rw [← aux_eq_lem_2185 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, aux_eq_lem_2299 hL2]
  have := hst
  refine (Set.finite_range fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => (fun τ => aux_sym_47 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ
  refine ⟨(γ : aux_sym_5458 g ⧸ aux_sym_472 g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => aux_eq_lem_2185 hL2 γ s (hWs hτ)

theorem iff_of_subgroup_finset_lem (hL2 : AuxNs459) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Over Γ M) (S' : Set (aux_sym_3628 g)) :
    AuxNs5216 Γ S' ↔ ∃ S, AuxNs5216 (aux_sym_472 g M) S ∧ S' = F.aux_decl_279 (fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, aux_sym_108 𝔥 ⊆ aux_sym_5808 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, aux_sym_8036, rfl⟩
    exact ⟨aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥), ⟨𝔥, aux_sym_8036, rfl⟩, (eq_of_subgroup_finset_lem_3 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, aux_sym_8036, rfl⟩, rfl⟩
    exact ⟨𝔥, aux_sym_8036, eq_of_subgroup_finset_lem_3 hL2 hl hΓ (hdom 𝔥)⟩

theorem complex_eq_lem_301 (hA2 : aux_sym_10) (hL2 : AuxNs459) {M : ℕ} {𝒯} (hl : AuxNs5727 g M 𝒯) (γ : aux_sym_5458 g) : ∃ (π : aux_sym_6119 g M → aux_sym_6119 g M) (ζ : aux_sym_6119 g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (fun i => ζ i * aux_sym_9136 M τ (π i)) (aux_sym_9136 M (aux_sym_47 γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : aux_sym_9136 M (aux_sym_47 γ.1 τ) = s • fun i => ζ (π.symm i) * aux_sym_9136 M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (aux_sym_9938 hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem aux_le_lem_3293 (hA2 : aux_sym_10) (hL2 : AuxNs459) {M : ℕ} {𝒯} (hl : AuxNs5727 g M 𝒯) :
    (aux_sym_472 g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using complex_eq_lem_301 hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (aux_sym_6119 g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := aux_sym_6119 g M → aux_sym_6119 g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : aux_sym_5458 g ⧸ aux_sym_472 g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (aux_sym_9938 hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (aux_sym_9938 hL2 q.out⁻¹ hτ)
      rw [← aux_eq_lem_2185 hL2 _ _ hτ, mul_inv_cancel, aux_eq_lem_2299 hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [aux_eq_lem_2185 hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem eval_lem {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : aux_sym_5591 x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, aux_sym_122.eval_of_mvpoly_lem_5 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem aux_lem_26985 (hA2 : aux_sym_10) (hL2 : AuxNs459) {M δ : ℕ} {𝒯} (hl : AuxNs5727 g M 𝒯) (γ : aux_sym_5458 g) {V : Set (aux_sym_3628 g)}
    (hV : complexDef_231 Set.univ M δ V) : complexDef_231 Set.univ M δ (aux_sym_47 γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := complex_eq_lem_301 hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ aux_sym_5808 g, ∀ P ∈ 𝒢, eval (aux_sym_9136 M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (aux_sym_9136 M (aux_sym_47 γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [eval_lem hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨aux_sym_9938 hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (aux_sym_9938 hL2 γ hτ.1) P hP, aux_eq_lem_11418 hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨aux_sym_9938 hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← aux_eq_lem_2185 hL2 _ _ hτ.1, mul_inv_cancel, aux_eq_lem_2299 hL2]⟩

theorem aux_decl_327 (f : aux_sym_4831) {M : ℕ} {𝒯} {𝔉 : aux_sym_3628 g → Prop} {c K B ε : ℝ} (hl : AuxNs5727 g M 𝒯) (h_step_109 : complexDistDef_12 g M)
    (h_step_23599 : ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, 𝔉 (aux_sym_47 γ.1 τ)) (h_step_47793 : ∀ τ, 𝔉 τ → AuxNs143 c τ) (hCS : AuxNs3778 g c K) (hK1 : 1 ≤ K)
    {V : Set (aux_sym_3628 g)} (hV : aux_sym_223 (complexDef_327 M) V)
    (hC : ∀ (γ : aux_sym_5458 g) (T : ℝ) (S : Finset (aux_sym_3628 g)) (v : aux_sym_3628 g → aux_decl_822 g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ aux_sym_47 γ.1 '' V ∧ 𝔉 p ∧ AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ),
        AuxNs4853 τ ∧ aux_sym_8435 (aux_sym_6188 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_47 γ.1 '' V ∧ AuxNs5301 (w t) (τ t))
    (r T : ℕ) (S : Finset (aux_sym_3628 g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) (aux_sym_3023 M p) = r ∧ ∃ N ≤ T, auxDef_2384 M (aux_sym_3023 M p) N)
    (aux_sym_5649 : ∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (aux_sym_9136 M p) (aux_sym_9136 M q) → p = q)
    (hcard : ((aux_sym_472 g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.AuxNs156 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_3023 M) V p := by
  classical
  have hL2 := f.fld_1768
  have aux_sym_9456 := f.fld_700
  have aux_sym_7102 := f.fld_2942
  have aux_sym_9280 := f.fld_2676
  have h_step_21490 := f.fld_1933
  have h_step_8688 := f.fld_2350
  have aux_sym_10464 := f.fld_1452
  have aux_sym_9278 := f.fld_858
  obtain ⟨hstab, -, hfin, -, hclosed, h_step_9405, -, -⟩ := f.fld_1605 g M 𝒯 hl
  have hVs : V ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := aux_sym_5458 g ⧸ aux_sym_472 g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have h_step_37224 := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (aux_sym_472 g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : aux_sym_5458 g, τ ∈ aux_sym_5808 g → 𝔉 (aux_sym_47 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ aux_sym_5808 g
    · obtain ⟨γ, hγ⟩ := h_step_23599 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_step_41188 h_step_10513 using hγ
  let cls : aux_sym_3628 g → Q := fun p => (h_step_41188 p : Q)
  have hout : ∀ p, aux_sym_47 (Quotient.out (cls p)).1 '' V = aux_sym_47 (h_step_41188 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) (h_step_41188 p)
    change aux_sym_47 (Quotient.out (QuotientGroup.mk (h_step_41188 p) : Q)).1 '' V = _
    rw [hh]
    exact aux_eq_lem_6833 hL2 hV (h_step_9405 V hV) _ _ h.2
  have h_step_19766 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have aux_sym_5406 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set aux_sym_8053 := S.filter fun p => cls p = x with h_step_15048
  have h_step_983 : ∀ p ∈ aux_sym_8053, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_step_6957 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, aux_sym_7570 𝔥 (aux_sym_47 (h_step_41188 p).1 p) ∧
      aux_sym_5355 𝔥 (aux_sym_47 (h_step_41188 p).1 p) = sd (aux_sym_47 (h_step_41188 p).1 p) ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_step_38920, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (h_step_8688 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_step_23904, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨h_step_36266, h'⟩ := aux_eq_lem_11103 hL2 aux_sym_9280 (h_step_41188 p) hps hA h_step_23904 hD
    exact ⟨h_step_36266, N, h_step_38920, h'⟩
  have aux_sym_6589 : ∀ τ : aux_sym_3628 g, ∃ v : aux_decl_822 g ℤ, (∃ p ∈ S, τ = aux_sym_47 (h_step_41188 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      aux_sym_7570 𝔥 τ ∧ aux_sym_5355 𝔥 τ = sd τ ∧ AuxNs244 𝔥 N v ∧ AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = aux_sym_47 (h_step_41188 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_step_38920, hA, h_step_23904, hD⟩ := h_step_6957 p hp
      obtain ⟨v, hv1, aux_sym_3543, h_step_38136⟩ := aux_lem_20990 aux_sym_7102 h_step_21490 hCS le_rfl hK0
        (h_step_47793 _ (h_step_10513 p (hVs (hS p hp).1))) h_step_38920 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_step_23904, hv1, aux_sym_3543, h_step_38136⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose aux_sym_4658 hvf using aux_sym_6589
  set S' := aux_sym_8053.image fun p => aux_sym_47 (h_step_41188 p).1 p with hS'
  have hinj : Set.InjOn (fun p => aux_sym_47 (h_step_41188 p).1 p) aux_sym_8053 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_step_983 p hp
    obtain ⟨h_step_32101, h_step_14307⟩ := h_step_983 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q h_step_32101).1
    have aux_sym_446 : ((h_step_41188 p)⁻¹ * h_step_41188 q) ∈ aux_sym_472 g M := QuotientGroup.eq.1 (hpx.trans h_step_14307.symm)
    have hpq' : p = aux_sym_47 ((h_step_41188 p)⁻¹ * h_step_41188 q).1 q := by
      rw [(aux_eq_lem_3687 hL2 _ _ hqs).1, ← show aux_sym_47 (h_step_41188 p).1 p = aux_sym_47 (h_step_41188 q).1 q from hpq,
        aux_eq_lem_11418 hL2 _ hps]
    have := (hstab _).1 aux_sym_446 q hqs
    rw [← hpq'] at this
    exact (aux_sym_5649 q h_step_32101 p hpS this).symm
  have h_step_24709 : S'.card = aux_sym_8053.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_step_35866, h_step_50921, h_step_31128, hw0, hrk, h_step_34913⟩ := h_step_37224 x (K * (T : ℝ) ^ 2) S' aux_sym_4658
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_step_983 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_step_10513 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_step_24709]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← aux_sym_5406]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨h_step_32101, h_step_14307⟩ := h_step_983 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_step_34278, -⟩ := h_step_983 q' hq'
  have hqs := hVs (hS q h_step_32101).1
  obtain ⟨𝔥, N, hA, h_step_23904, h_step_23906, -, -⟩ := hvf _ ⟨q', h_step_34278, rfl⟩
  have aux_sym_6142 : AuxNs5301 ((aux_sym_4658 (aux_sym_47 (h_step_41188 q').1 q')).map (Int.cast : ℤ → ℂ)) (aux_sym_47 (h_step_41188 q).1 q) := by
    have := (h_step_34913 0 (Metric.mem_ball_self one_pos)).2
    rwa [h_step_31128, hw0] at this
  have aux_sym_4289 : sd (aux_sym_47 (h_step_41188 q).1 q) = sd (aux_sym_47 (h_step_41188 q').1 q') := by
    rw [aux_lem_13846 hL2 aux_sym_9280 _ hqs, aux_lem_13846 hL2 aux_sym_9280 _ (hVs (hS q' h_step_34278).1), (h_step_6957 q h_step_32101).1,
      (h_step_6957 q' h_step_34278).1]
  obtain ⟨hA₁, h_step_43062⟩ := eq_of_complex_lem_501 aux_sym_9456 aux_sym_7102 h_step_21490 hA h_step_23904 h_step_23906
    (aux_eq_lem_3687 hL2 1 (h_step_41188 q) hqs).2 aux_sym_6142 aux_sym_4289
  have hA₀ : aux_sym_7570 𝔥 (τ 0) := by rw [h_step_31128]; exact hA₁
  have h_step_20884 : aux_sym_5355 𝔥 (τ 0) = sd (τ 0) := by rw [h_step_31128]; exact h_step_43062
  have aux_sym_5952 := aux_sym_10464 g M 𝒯 hl h_step_109 (aux_sym_47 (Quotient.out x).1 '' V) 𝔥 N (aux_sym_4658 (aux_sym_47 (h_step_41188 q').1 q')) τ w
    (hclosed _ V hV) h_step_35866 h_step_50921 hrk hw0 h_step_23906 hA₀ h_step_20884 h_step_34913
  have hVx : aux_sym_47 (Quotient.out x).1 '' V = aux_sym_47 (h_step_41188 q).1 '' V := by rw [← h_step_14307]; exact hout q
  rw [h_step_31128, hVx] at aux_sym_5952
  exact ⟨q, h_step_32101, aux_sym_9278 g M 𝒯 hl (h_step_41188 q) V q hVs hqs aux_sym_5952⟩

theorem aux_lem_2593 (f : aux_sym_4831) {M b δ n : ℕ} {𝒯} {𝔉 : aux_sym_3628 g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : AuxNs5727 g M 𝒯) (h_step_109 : complexDistDef_12 g M)
    (h_step_23599 : ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, 𝔉 (aux_sym_47 γ.1 τ)) (h_step_47793 : ∀ τ, 𝔉 τ → AuxNs143 c τ) (hCS : AuxNs3778 g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : complexDistFinsetDef_2 g M 𝔉 C) :
    finsetCardDef_51 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_3023 M) (auxDef_2384 M) δ n ((aux_sym_472 g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS aux_sym_5649 hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := aux_decl_327 f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl h_step_109 h_step_23599 h_step_47793 hCS hb' (hV.aux_decl_184 subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (aux_lem_26985 f.fld_1605 f.fld_1768 hl γ hV)) r T S hT hS aux_sym_5649 h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((aux_sym_472 g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end aux_sym_3620.aux_sym_5125
