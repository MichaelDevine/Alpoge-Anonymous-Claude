module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly14

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem eq_of_ring_hom_lem_251 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (aux_sym_4300 j₀ t).map f = aux_sym_4300 j₀ (f t) := by
  unfold aux_sym_4300
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem aux_eq_lem_14148 {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (aux_sym_4300 j₀ (0 : R)).baseChange S = aux_sym_4300 j₀ (0 : S) := by
  rw [baseChange, eq_of_ring_hom_lem_251, map_zero]

open Classical in
private theorem aux_ne_zero_lem_512 {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (aux_sym_4300 j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [aux_sym_4300, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem aux_sym_4820 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem eq_zero_of_zmod_lem_17 {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem of_prime_lem_101 (hB : weierstrassNumberFieldZmodDef) (hR : weierstrassEvalDef_2) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((aux_sym_4300 j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := aux_sym_4300 j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (aux_ne_zero_lem_512 hj) (by omega)
  set aux_sym_7932 := AlgebraicClosure ℚ
  have : CharZero aux_sym_7932 := (RingHom.charZero_iff (algebraMap ℚ aux_sym_7932).injective).1 inferInstance
  set f := (W.baseChange aux_sym_7932).preΨ p with hf
  have h_step_21156 : f = (W.preΨ p).map (algebraMap ℚ aux_sym_7932) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : aux_sym_7932) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have aux_sym_706 : f ≠ 0 := preΨ_ne_zero _ hp0
  have aux_sym_8921 : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange aux_sym_7932).Δ ≠ 0 := by
    rw [hW, aux_eq_lem_14148]
    exact aux_ne_zero_lem_512 hj
  have aux_sym_5102 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v aux_sym_6589
    have aux_sym_8036 : e v ≠ 0 := fun h => aux_sym_6589 (hinj (h.trans (map_zero e).symm))
    have h_step_12634 : p • e v = 0 := by rw [← map_nsmul, eq_zero_of_zmod_lem_17, map_zero]
    have := (hR aux_sym_7932 (W.baseChange aux_sym_7932) (e v) p hΔ hodd (by exact_mod_cast hp0) aux_sym_8036).1 h_step_12634
    rw [Multiset.mem_toFinset, mem_roots aux_sym_706]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have h_step_23817 : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_image.1 hb
    have aux_sym_10642 : v ≠ 0 := (Finset.mem_erase.1 aux_sym_6589).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, h_step_54074⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have aux_sym_8036 : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases aux_sym_4820 (aux_sym_8036 u hu0) (aux_sym_8036 v aux_sym_10642) h_step_54074 with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have h_step_40890 := Finset.card_le_mul_card_image s 2 h_step_23817
  have h_step_5657 : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_image.1 hb
    exact aux_sym_5102 v (Finset.mem_erase.1 aux_sym_6589).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have h_step_35044 := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits aux_sym_706 (IsAlgClosed.splits f)).1 h_step_35044
  rw [h_step_21156] at hsep
  exact (separable_map (algebraMap ℚ aux_sym_7932)).1 hsep

open Classical in
private theorem alg_hom_lem_138 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (aux_sym_4300 j₀ (0 : K)).preΨ n =
      ((aux_sym_4300 j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, aux_eq_lem_14148]

open Classical in
private theorem aux_ne_zero_lem_14 (hB : weierstrassNumberFieldZmodDef) (hR : weierstrassEvalDef_2)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (aux_sym_4300 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((aux_sym_4300 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have aux_sym_8036 : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have h_step_12634 : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (aux_ne_zero_lem_512 hj) hodd (by exact_mod_cast hp.ne_zero)
    aux_sym_8036).1 h_step_12634
  have hsep : ((aux_sym_4300 j₀ (0 : K)).preΨ p).Separable := by
    rw [alg_hom_lem_138]
    exact (of_prime_lem_101 hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def aux_sym_5229 {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem aux_eq_lem_5312 {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ aux_sym_5229 T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [aux_sym_5229])
    have hy : y ∈ M := hT y (by simp [aux_sym_5229])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem aux_eq_lem_12659 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem aux_eq_lem_12406 (hB : weierstrassNumberFieldZmodDef) (hS : numberFieldPrimeFinsetDef_2)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (aux_sym_4300 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((aux_sym_4300 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have aux_sym_8036 : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (aux_sym_4300 j₀ (0 : K)).toAffine.Point) ▸ hP)
  have h_step_12634 : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (aux_sym_4300 j₀ (0 : K)) p (aux_ne_zero_lem_512 hj) (by omega)
  set aux_sym_7932 := AlgebraicClosure K
  set S : Finset aux_sym_7932 := Finset.univ.biUnion fun v => aux_sym_5229 (e v)
  set M := IntermediateField.adjoin K (S : Set aux_sym_7932)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((aux_sym_4300 j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := aux_sym_4300 j₀ (0 : K)) M.val Q = e v := fun v =>
    aux_eq_lem_5312 _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have h_step_30246 := Affine.Point.map_injective (W' := aux_sym_4300 j₀ (0 : K)) M.val
  have h_step_55953 : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ h_step_55953, Finset.card_univ]
    simp
  have h_step_42739 : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply h_step_30246
    rw [map_nsmul, hlift, ← map_nsmul, eq_zero_of_zmod_lem_17, map_zero, map_zero]
  obtain ⟨Q, h_step_39640, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, h_step_39640.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have aux_sym_1515 : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have aux_sym_10106 := aux_sym_1515 (6 * p)
    rw [hw, one_pow] at aux_sym_10106
    simpa [map_ofNat] using aux_sym_10106.symm
  set P' := Affine.Point.map (W' := aux_sym_4300 j₀ (0 : K)) (Algebra.ofId K M)
    (show ((aux_sym_4300 j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have h_step_38409 :=
    Affine.Point.map_injective (W' := aux_sym_4300 j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have h_step_52263 : P' ≠ 0 := fun h => aux_sym_8036 (h_step_38409 (h.trans (map_zero _).symm))
  have h_step_9297 : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ h_step_12634).trans (map_zero _)
  have hψ : ((aux_sym_4300 j₀ (0 : K)).baseChange M).preΨ p =
      ((aux_sym_4300 j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← aux_eq_lem_14148 (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert h_step_42739) P' P'
    (by convert h_step_9297) (by convert h_step_9297) h_step_52263
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl aux_sym_8036
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← aux_sym_1515] at h2
  exact aux_eq_lem_12659 he h2

open Classical in
private theorem aux_lem_11610 (hB : weierstrassNumberFieldZmodDef) (hR : weierstrassEvalDef_2)
    (hS : numberFieldPrimeFinsetDef_2) : numberFieldPrimeEvalDef := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨aux_ne_zero_lem_14 hB hR hj hp h5 hP,
    fun _ w hw _ => aux_eq_lem_12406 hB hS hj hp h5 hP w hw⟩

open Classical in
theorem aux_lem_878 : auxDef_3342 :=
  fun hB hR hS => aux_lem_11610 hB hR hS

end AuxNs3019
