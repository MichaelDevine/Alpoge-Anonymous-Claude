module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open Fintype (card)

namespace PolynomialRingsNs162

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem matrix_linear_prop_of_inj_lem {σ σ' R : Type} [CommRing R] {e : ℕ} {t : σ → R} {f : σ' → σ}
    (hf : Function.Injective f) (h : Exceptional e (t ∘ f)) : Exceptional e t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f hf (h'.trans (map_zero _).symm)), polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf hb, ?_⟩
  rw [aeval_rename]
  exact h0

theorem polynomial_rings_prop_lem_936 {σ σ' F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} {t : σ → F} (f : σ' ≃ σ)
    (h : IsMvpolyPolyExistsPred246 e r (t ∘ f)) : IsMvpolyPolyExistsPred246 e r t := by
  obtain ⟨H, hH, hd, hc, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f f.injective (h'.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans hd, fun α => ?_, ?_⟩
  · have hα : α = Finsupp.mapDomain f (Finsupp.mapDomain f.symm α) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hα, coeff_rename_mapDomain f f.injective]
    exact hc _
  · rw [eval_rename]
    exact h0

theorem polynomial_rings_eq_lem_722 {K K' ι σ : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K']
    {v : ι → K} (core_arithmetic_eq_lem_15176 : gen v = ⊤) {x : σ → K'} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (L : IntermediateField ℚ K') (h_step_hyp_16782 : ∀ i, algebraMap K K' (v i) ∈ L) (hxL : ∀ i, x i ∈ L) : L = ⊤ := by
  have hK : ∀ f : K, algebraMap K K' f ∈ L := by
    intro f
    have hle : gen v ≤ L.comap (algebraMap K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_step_hyp_16782 i
    exact hle (core_arithmetic_eq_lem_15176 ▸ IntermediateField.mem_top)
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤ L.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact hK f
    · exact hxL i
  exact hle hy

variable (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [CharZero K']
  [Algebra X.K K'] (x' : S.γ ⊕ τ → K')

def tensorLiouvilleDef_160 : X.ι ⊕ τ → K' := Sum.elim (algebraMap X.K K' ∘ X.w) (x' ∘ Sum.inr)

def polynomialRingsDef_506 (htop : gen (Sum.elim (polynomialRingsDef_412 X S x') (tensorLiouvilleDef_160 X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (polynomialRingsDef_412 X S x')) (polynomialRingsDef_384 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (core_arithmetic_eq_lem_15176 : ∀ i, ∀ x ∈ gen (polynomialRingsDef_412 X S x'), D i x = 0)
    (hd : ∀ i j, D i ((polynomialRingsDef_384 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) : PolynomialRingsNs44 where
  K := K'
  κ := gen (polynomialRingsDef_412 X S x')
  val_fld_5326 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  fg := by
    refine ⟨(Set.finite_range (Sum.elim (polynomialRingsDef_412 X S x') (tensorLiouvilleDef_160 X S x'))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro y _
    have hle : gen (Sum.elim (polynomialRingsDef_412 X S x') (tensorLiouvilleDef_160 X S x')) ≤
        (IntermediateField.adjoin (gen (polynomialRingsDef_412 X S x')) (Set.range (Sum.elim (polynomialRingsDef_412 X S x') (tensorLiouvilleDef_160 X S x')))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle (htop ▸ IntermediateField.mem_top)
  s := S.T.card
  T := polynomialRingsDef_384 X S x' ∘ S.T.equivFin.symm
  basis := hb
  D := D
  vertical := core_arithmetic_eq_lem_15176
  dual := hd

def artin_galois_eq_lem_7100 (htop : gen (Sum.elim (polynomialRingsDef_412 X S x') (tensorLiouvilleDef_160 X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (polynomialRingsDef_412 X S x')) (polynomialRingsDef_384 X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (core_arithmetic_eq_lem_15176 : ∀ i, ∀ x ∈ gen (polynomialRingsDef_412 X S x'), D i x = 0)
    (hd : ∀ i j, D i ((polynomialRingsDef_384 X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) (z' : CoreArithmeticNs62 K' ℚ)
    (hloc : MatrixLinearNs82 z')
    (hmem : (∀ k, polynomialRingsDef_412 X S x' k ∈ z'.A) ∧ (∀ l, tensorLiouvilleDef_160 X S x' l ∈ z'.A) ∧
      ∀ i, (polynomialRingsDef_384 X S x' ∘ S.T.equivFin.symm) i ∈ z'.A) : ComplexAnalyticNs64 where
  toPolynomialRingsNs44 := polynomialRingsDef_506 X S x' htop hb D core_arithmetic_eq_lem_15176 hd
  γ := X.γ ⊕ S.γ
  ι := X.ι ⊕ τ
  c := (polynomialRingsDef_412 X S x' : X.γ ⊕ S.γ → K')
  w := (tensorLiouvilleDef_160 X S x' : X.ι ⊕ τ → K')
  m := S.U.card
  j := fun k => Sum.inr (S.U.equivFin.symm k : S.γ)
  z := z'
  isLocal := hloc
  mem := hmem

omit [CharZero K'] in
theorem polynomial_rings_eq_lem_2602 (a : Fin X.m ↪ S.γ)
    (heq : ∀ i ∉ mvpolyPolyDef_1170 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyPolyDef_318 X S a i) = 0)
    (k : Fin X.m) : x' (.inl (a k)) = algebraMap X.K K' (X.c (X.j k)) := by
  classical
  have hnot : (Sum.inl (a k) : S.γ ⊕ τ) ∉ mvpolyPolyDef_1170 X S a := by
    simp only [mvpolyPolyDef_1170, Finset.inl_mem_disjSum, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ => ⟨k, rfl⟩
  have hch : ∀ h : ∃ k', a k' = a k, h.choose = k := fun h => a.injective h.choose_spec
  have hex : ∃ k', a k' = a k := ⟨k, rfl⟩
  have h := heq _ hnot
  simp only [mvpolyPolyDef_318, Sum.elim_inl, hex, ↓reduceDIte, hch, map_sub, aeval_X,
    Sum.elim_inr, Function.comp_apply, ComplexAnalyticNs64.y, sub_eq_zero] at h
  exact h

end PolynomialRingsNs162

open PolynomialRingsNs162 in
theorem deriv_eq_lem_768 : PolynomialRingsNs162 := by
  intro dual indep deriv h_step_hyp_60274 X g e τ _ ω S c a K' _ _ _ x' z' hX hτ hS he hT ha hloc zmodDef_48 hx' heq hind htop
    core_arithmetic_eq_lem_7230 hb
  classical
  set eT := S.T.equivFin
  set combinatoricsGraphDef_120 := S.U.equivFin
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have hb' : IsTranscendenceBasis (gen (polynomialRingsDef_412 X S x')) (polynomialRingsDef_384 X S x' ∘ eT.symm) := hb.comp_equiv eT.symm
  obtain ⟨D, h_step_hyp_43102, h_le_hyp_4568⟩ := dual K' (gen (polynomialRingsDef_412 X S x')) S.T.card _ hb'
  have h_mem_hyp_2526 : gen (Sum.elim (polynomialRingsDef_412 X S x') (tensorLiouvilleDef_160 X S x')) = ⊤ := by
    refine polynomial_rings_eq_lem_722 hX.top htop _ ?_ ?_
    · rintro (k | l)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl l), rfl⟩
    · rintro (j | t)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr j), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inr t), rfl⟩
  have h_step_hyp_28034 : ∀ p : S.T, polynomialRingsDef_384 X S x' p ∈ z'.A ∧ z'.val (polynomialRingsDef_384 X S x' p) = t₀ p := by
    rintro ⟨i | t, hi⟩
    · exact zmodDef_48 _ (X.mem.2.2 i)
    · exact hx' (.inr t)
  have hmem : (∀ k, polynomialRingsDef_412 X S x' k ∈ z'.A) ∧ (∀ l, tensorLiouvilleDef_160 X S x' l ∈ z'.A) ∧
      ∀ i, (polynomialRingsDef_384 X S x' ∘ eT.symm) i ∈ z'.A := by
    refine ⟨?_, ?_, fun i => (h_step_hyp_28034 _).1⟩
    · rintro (k | j)
      · exact (zmodDef_48 _ (X.mem.1 k)).1
      · exact (hx' (.inl j)).1
    · rintro (l | t)
      · exact (zmodDef_48 _ (X.mem.2.1 l)).1
      · exact (hx' (.inr t)).1
  set X' := artin_galois_eq_lem_7100 X S x' h_mem_hyp_2526 hb' D h_step_hyp_43102 h_le_hyp_4568 z' hloc hmem
  have hfix := polynomial_rings_eq_lem_2602 X S x' a heq
  let zmodDef_270 : Fin X.m ⊕ Fin X.s → Fin X'.m ⊕ Fin X'.s :=
    Sum.map (fun k => combinatoricsGraphDef_120 ⟨a k, (ha k).1⟩) fun i => eT ⟨.inl i, hT i⟩
  have h_ideal_eq_hyp_48 : Function.Injective zmodDef_270 := by
    exact Sum.map_injective.2 ⟨fun k k' h => a.injective (congrArg Subtype.val (combinatoricsGraphDef_120.injective h)),
      fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
  have h_eq_hyp_3080 : ∀ t, X'.y (zmodDef_270 t) = algebraMap X.K K' (X.y t) := by
    rintro (k | i)
    · show x' (.inl (combinatoricsGraphDef_120.symm (combinatoricsGraphDef_120 ⟨a k, (ha k).1⟩) : S.γ)) = _
      rw [Equiv.symm_apply_apply]
      exact hfix k
    · show polynomialRingsDef_384 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have hsize : ∀ g₀ x, AlgOfSize g₀ X.y x → AlgOfSize g₀ X'.y (algebraMap X.K K' x) :=
    fun g₀ x h => h_step_hyp_60274 g₀ g₀ _ _ X.K K' (algebraMap X.K K') zmodDef_270 X.y X'.y x h_ideal_eq_hyp_48 h_eq_hyp_3080 le_rfl h
  have hconst : ∀ x ∈ X.κ, algebraMap X.K K' x ∈ gen (polynomialRingsDef_412 X S x') := by
    intro x hx
    rw [hX.base] at hx
    have hle : gen X.c ≤ (gen (polynomialRingsDef_412 X S x')).comap (algebraMap X.K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨.inl k, rfl⟩
    exact hle hx
  let ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X' :=
    { j := algebraMap X.K K'
      e := ⟨fun i => eT ⟨.inl i, hT i⟩, fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
      coord := fun i => by
        show polynomialRingsDef_384 X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      const := hconst
      size := hsize
      val := zmodDef_48 }
  refine ⟨X', ε, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inr, fun t => (hx' (.inr t)).2, fun u hu hj hw => deriv X.K K' (S.γ ⊕ τ) x' htop u hj ?_⟩
    rintro (j | t)
    · exact hu (x' (.inl j)) (IntermediateField.subset_adjoin ℚ (Set.range (polynomialRingsDef_412 X S x')) ⟨.inr j, rfl⟩)
    · exact hw t
  · have hy : X'.y = polynomialRingsDef_368 X S x' ∘ Sum.map combinatoricsGraphDef_120.symm eT.symm := by
      funext t
      rcases t with k | i <;> rfl
    have tensorLiouvilleDef_128 : ∀ x, AlgOfSize g X.y x → AlgOfSize e X'.y (algebraMap X.K K' x) := fun x h =>
      h_step_hyp_60274 g e _ _ K' K' (RingHom.id K') id X'.y X'.y _ Function.injective_id (fun _ => rfl) (by omega)
        (hsize g x h)
    have hnew : ∀ l, AlgOfSize e X'.y (x' l) := fun l =>
      h_step_hyp_60274 e e _ _ K' K' (RingHom.id K') (Sum.map combinatoricsGraphDef_120 eT) (polynomialRingsDef_368 X S x') X'.y (x' l)
        (Sum.map_injective.2 ⟨combinatoricsGraphDef_120.injective, eT.injective⟩) (by rintro (j | p) <;> simp [hy]) le_rfl (core_arithmetic_eq_lem_7230 l)
    refine ⟨?_, rfl, h_mem_hyp_2526, ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact (indep X g τ S a K' x' hX hT (fun k => (ha k).1) heq hind).comp _
        (Sum.map_injective.2 ⟨combinatoricsGraphDef_120.symm.injective, eT.symm.injective⟩)
    · have h1 := hX.card_le
      have h2 := hS.1
      have h3 : S.U.card ≤ card S.γ := Finset.card_le_univ _
      have h4 : S.T.card ≤ X.s + card τ := by simpa using Finset.card_le_univ S.T
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      show card (Fin S.U.card ⊕ Fin S.T.card) + card (X.γ ⊕ S.γ) + card (X.ι ⊕ τ) + S.T.card ≤ e
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (k | j)
      · exact tensorLiouvilleDef_128 _ (hX.size.1 k)
      · exact hnew (.inl j)
    · rintro (l | t)
      · exact tensorLiouvilleDef_128 _ (hX.size.2.1 l)
      · exact hnew (.inr t)
    · intro i
      refine (?_ : ∀ p : S.T, @AlgOfSize e _ K' _ X'.y (polynomialRingsDef_384 X S x' p)) (eT.symm i)
      rintro ⟨i₀ | t, hp⟩
      · exact tensorLiouvilleDef_128 _ (hX.size.2.2 i₀)
      · exact hnew (.inr t)
  · rintro (k | j)
    · exact .inl ⟨k, (zmodDef_48 _ (X.mem.1 k)).2⟩
    · exact .inr ⟨j, (hx' (.inl j)).2⟩
  · intro h J h_le_hyp_470 hω
    refine ⟨?_, fun i => ?_⟩
    · rintro (l | t)
      · show ht (z'.val (algebraMap X.K K' (X.w l))) ≤ _
        rw [(zmodDef_48 _ (X.mem.2.1 l)).2]
        exact h_le_hyp_470.1 l
      · show ht (z'.val (x' (.inr t))) ≤ _
        rw [(hx' (.inr t)).2]
        exact hω t
    · show ht (z'.val (polynomialRingsDef_384 X S x' (eT.symm i))) ≤ _
      rw [(h_step_hyp_28034 _).2]
      generalize eT.symm i = p
      rcases p with ⟨i₀ | t, hp⟩
      · exact h_le_hyp_470.2 i₀
      · exact hω t
  · intro e' r h_eq_hyp_3552
    have hy : z'.val ∘ X'.y = S.ncard_supp_eq_zero_of_lin_indep_lem c t₀ ∘ Sum.map combinatoricsGraphDef_120.symm eT.symm := by
      funext t
      rcases t with k | i
      · exact (hx' (.inl _)).2
      · exact (h_step_hyp_28034 _).2
    have hT' : z'.val ∘ X'.T = (fun p : S.T => t₀ p) ∘ eT.symm := funext fun i => (h_step_hyp_28034 _).2
    rcases h_eq_hyp_3552 with h | h
    · exact .inl (matrix_linear_prop_of_inj_lem (Sum.map_injective.2 ⟨combinatoricsGraphDef_120.symm.injective, eT.symm.injective⟩)
        (by rw [← hy]; exact h))
    · exact .inr (polynomial_rings_prop_lem_936 eT.symm (by rw [← hT']; exact h))

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
