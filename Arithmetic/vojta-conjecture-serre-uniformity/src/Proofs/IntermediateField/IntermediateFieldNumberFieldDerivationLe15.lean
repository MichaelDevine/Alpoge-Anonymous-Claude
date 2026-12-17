module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs6735

private theorem aux_le_lem_9836 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b := by
  have := aux_le_lem_9836 hG b; nlinarith

private theorem aux_le_lem_2440 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (aux_sym_5016 hG _))

private theorem aux_sym_10705 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem aux_lem_20031 {g g' : ℕ} (hg : g ≤ g') {X : AuxStruct16} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : AuxNs302 g X y c w) : AuxNs302 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => aux_sym_10705 hg (hS.size.1 j),
    fun l => aux_sym_10705 hg (hS.size.2.1 l), fun i => aux_sym_10705 hg (hS.size.2.2 i)⟩

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [AuxStruct13.val, hx]

private theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hx', aux_sym_6400 z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]; exact map_one z.φ

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]; exact map_zero z.φ

private theorem aux_lem_253 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := aux_lem_585 z hx hx'
  rw [mul_inv_cancel₀ h0, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

private theorem eq_of_derivation_lem_439 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : aux_sym_7846 d u = AuxNs5957.aux_sym_10671 d u := by
  unfold aux_sym_7846 AuxNs5957.aux_sym_10671
  rw [← Matrix.det_transpose]; rfl


private theorem aux_lem_9076 {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem intermediate_field_lem_27 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (aux_sym_6589 : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := aux_sym_6589 ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem submodule_mem_of_derivation_lem_4 (ext : AuxNs5957.intermediateFieldDerivationDef_13) (X : AuxStruct16) (E : Derivation ℚ X.K X.K)
    (hE : AuxNs5957.auxDef_2958 X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem of_derivation_lem_205 {G : ℕ → ℕ} (hD : derivationDef_91 G) {g h : ℕ} {X : AuxStruct16} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : AuxNs302 g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, aux_sym_9536 h y (d (c (j b)))) (h_step_53920 : ∀ i, aux_sym_9536 h y (d (X.T i))) (x : X.K)
    (hx : aux_sym_9536 h y x) : aux_sym_9536 (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : AuxStruct16 :=
    { K := X.K, κ := gen (c ∘ j),
      fld_2344 := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := intermediate_field_lem_27 _ _ hS.top, s := X.s, T := X.T, basis := aux_lem_9076 _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : AuxNs302 h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => aux_sym_10705 (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [aux_sym_10705 (by omega) (hS.size.1 l), aux_sym_10705 (by omega) (hS.size.2.1 l)],
        fun i => aux_sym_10705 (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc h_step_53920 x hx

set_option maxHeartbeats 1000000 in
theorem aux_lem_5314 : auxDef_341 := by
  intro choice h_step_17585 minor ext G G' hL aux_sym_8186 hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n aux_sym_1508 T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have h_step_51441 : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (aux_sym_5016 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (aux_sym_5016 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (aux_le_lem_2440 hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [aux_lem_319]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact aux_sym_10705 h1 (aux_lem_12297 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n aux_sym_1508 T₀ hT
  obtain ⟨h_step_32240, h_step_50180, -⟩ := aux_sym_8186
  let E : AuxNs1828 := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, aux_sym_9536 h y a → aux_sym_9536 h y b → aux_sym_9536 (G h) y (a * b) :=
    fun ha hb => (h_step_32240 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, aux_sym_9536 h y a → aux_sym_9536 (G h) y a⁻¹ :=
    fun ha => (h_step_32240 E _ _ _ ha ha).2.2.2.1
  have aux_sym_6395 : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, aux_sym_9536 h y (M a b)) → aux_sym_9536 (G h) y M.det :=
    fun M hc hM => (h_step_50180 E _ _).2 M hc hM
  have aux_sym_10764 : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → aux_sym_9536 h y a → aux_sym_9536 h' y a :=
    fun hh ha => aux_sym_10705 hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → aux_sym_9536 h y (0 : X.K) := fun hh => aux_sym_10705 hh (aux_lem_19447 y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → aux_sym_9536 h y (1 : X.K) := fun hh => aux_sym_10705 hh (aux_lem_12297 y)
  have c1 := h_step_51441 (g + 2)
  have c2 := h_step_51441 (G (g + 2))
  have aux_sym_10146 := h_step_51441 (G (G (g + 2)))
  have aux_sym_10046 := h_step_51441 (G (G (G (g + 2))))
  have aux_sym_4544 := h_step_51441 (G (G (G (G (g + 2)))))
  have aux_sym_6327 := h_step_51441 (G (G (G (G (G (g + 2))))))
  have aux_sym_6317 := h_step_51441 (G (G (G (G (G (G (g + 2)))))))
  have aux_sym_4986 := h_step_51441 (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : AuxNs302 (g + 2) X y c w := aux_lem_20031 (by omega) hS
  have h_step_14152 : ∀ i x, aux_sym_9536 (g + 2) y x → aux_sym_9536 (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := aux_le_lem_9836 hG (g + 2); nlinarith
  have h_step_12524 : ∀ a x, aux_sym_9536 (G (g + 2)) y x → aux_sym_9536 (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine of_derivation_lem_205 hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have aux_sym_2511 : ∀ (q : Fin k ⊕ Fin X.s) x, aux_sym_9536 (g + 2) y x →
      aux_sym_9536 (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact h_step_12524 q x (aux_sym_10764 (by omega) hx)
    · exact aux_sym_10764 (by omega) (h_step_14152 q x hx)
  have aux_sym_6589 : ∀ a i, aux_sym_9536 (g + 2) y (ι (u a i)) := fun a i => aux_sym_10764 (by omega) (hu a i)
  have h_step_1308 : ∀ q a i, aux_sym_9536 (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (aux_sym_10764 (by omega) (aux_sym_2511 q _ (aux_sym_6589 a i))) (hinv (aux_sym_10764 (by omega) (aux_sym_6589 a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have h_step_19501 : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      aux_sym_9536 (G (G (G (G (G (g + 2)))))) y (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => aux_sym_6395 _ (by simp; omega) fun i i' => h_step_1308 (.inr i') a (e (B' i))
  have h_step_27684 : ∀ a, aux_sym_9536 (G (G (G (G (G (g + 2)))))) y (AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => aux_sym_6395 _ (by simp; omega) fun i i' => h_step_1308 i' a (e i)
  have h_step_30065 : ∀ a, AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (aux_sym_7846 aux_sym_1508 (u a)) :=
    fun a => by rw [eq_of_derivation_lem_439]; exact hcon (u a)
  have h_step_28292 : ∀ a B' B₀, aux_sym_9536 (G (G (G (G (G (G (G (g + 2)))))))) y
      (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (aux_sym_10764 (by omega) (h_step_19501 a B')) (hinv (h_step_19501 a B₀))
  have hρ : ∀ a B₀, aux_sym_9536 (G (G (G (G (G (G (G (g + 2)))))))) y
      (AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (aux_sym_10764 (by omega) (h_step_27684 a)) (hinv (h_step_19501 a B₀))
  have hψs : aux_sym_9536 (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have h_step_54962 : ψ = AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (aux_sym_7846 aux_sym_1508 (u a₀)))⁻¹ := by
      rw [h_step_30065, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [h_step_54962]; exact hmul (aux_sym_10764 (by omega) (h_step_27684 a₀)) (hinv (aux_sym_10764 (by omega) (hlj a₀).2))
  have aux_sym_5406 : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have h_step_30675 : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, AuxNs1384 (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : AuxStruct13 X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ B') / AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ B') /
          AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := h_step_17585 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' h_step_42058 => submodule_mem_of_derivation_lem_4 ext X E' h_step_42058)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, h_step_24276, h_step_8165, h_step_43592⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀))
      (AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => aux_sym_10764 (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => h_step_28292 a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, h_step_24276, fun x hx => hS.base ▸ h_step_8165 x hx, ?_⟩
    intro _ F _ z hSA hyA h_step_32397 v r hr h_step_54617 hyv
    exact h_step_43592 F z hSA hyA h_step_32397 v r hr h_step_54617 hyv
  choose Sf h_step_24276 h_step_8165 h_step_43592 using h_step_30675
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := aux_le_lem_9836 hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) aux_sym_5406
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (aux_sym_7846 aux_sym_1508 (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (AuxNs5957.aux_sym_10671 X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have h_step_15706 : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (h_step_24276 p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have aux_sym_7858 := Finset.card_union_le S I₀
    have hsq := aux_le_lem_9836 hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have h_step_31127 : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have h_step_18645 : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) h_step_31127
    nlinarith
  have aux_sym_9575 := h_step_51441 (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, aux_sym_9536 (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact aux_sym_10764 (by omega) ((h_step_24276 p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact aux_sym_10764 (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact aux_sym_10764 (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact aux_sym_10764 (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact aux_sym_10764 (by omega) (h_step_19501 p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact aux_sym_10764 (by omega) (hinv (h_step_19501 p.1 p.2))
  have h_step_27925 : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans h_step_27925, fun x hx => aux_sym_10764 h_step_27925 (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact h_step_8165 p x hp
  have h_step_51863 : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have h_step_43079 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have h_step_4292 : ∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have h_step_52638 : ∀ a B', AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have h_step_34523 : ∀ a B', (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨aux_lem_253 z h_step_51863 h_step_43079 hψ, fun v r hr h_step_54617 a => ?_⟩
  have hfne : AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [h_step_30065]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have h_step_18726 : z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := aux_lem_253 z (h_step_52638 a B₀) (h_step_34523 a B₀) hB₀
  have hpos : 0 < v (z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos h_step_18726
  have h_step_11615 : ∀ B', AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (h_step_52638 a B') (h_step_34523 a B₀)
  have hfA : AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [h_step_30065]; exact z.A.mul_mem h_step_51863 (h_step_4292 a)
  have h_step_32397 : AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_step_34523 a B₀)
  have hrv : ∀ B', v (z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') /
      AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, aux_sym_290, map_zero]; exact zero_le_one
    · have hmul' : AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀) *
          AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀) = AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', aux_lem_585 z (h_step_11615 B') (h_step_52638 a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := h_step_43592 (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) h_step_11615 h_step_32397 v r hr
    (fun x hx => h_step_54617 x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have h_step_2030 : z.val ψ * z.val (ι (aux_sym_7846 aux_sym_1508 (u a))) =
      z.val (AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (AuxNs5957.aux_sym_10671 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← aux_lem_585 z h_step_51863 (h_step_4292 a), ← aux_lem_585 z h_step_32397 (h_step_52638 a B₀), div_mul_cancel₀ _ hB₀, h_step_30065]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [eq_of_derivation_lem_439]; exact h_step_18726
  · rw [h_step_2030, map_mul, eq_of_derivation_lem_439]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [h_step_2030, map_mul, eq_of_derivation_lem_439]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end aux_sym_5167.V.aux_sym_7037.Field
