import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly
import Proofs.Complex.RingHomComplexExpExists
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq3
import Proofs.MvPolynomial.MvpolyRingHomComplex2
import Proofs.Scheme.SchemeMvpolyFinrankNeZero
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixRingHom20

namespace AuxNs4304

open MvPolynomial Matrix AuxNs2092.K aux_sym_1701

open SchemeGaloisNs in
def numberFieldMatrixDetDef_19 : Prop := ∀ g, ∃ (K : AuxStruct297) (_ : NumberField K) (X : AuxNs4256 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dim X) → _) (u : _ →+ aux_sym_3628 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ RingHomComplexDerivStruct (U := U) t u ∧ aux_sym_4990 Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : AuxNs1944.aux_sym_4014 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem complex_finset_eq_lem_5 (h : AuxNs104 e Λ f) : ∃ s : Finset AuxNs1944.aux_sym_4014, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, complexDef_472 f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι AuxNs1944.aux_sym_4014)
    {p : MvPolynomial ι AuxNs1944.aux_sym_4014 | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => aux_sym_2950.T.aux_sym_5356.aux_decl_184 ⟨h.diff, h.ne, h.inj, h.aux_sym_8220, h.aux_sym_1588, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _ _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem prod_lem_48 (h : AuxNs104 e Λ f) :
    AuxNs104 e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j, f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.aux_sym_1588
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.aux_sym_8220 (T z) (T t) c ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem number_field_exists_lem_3 (h : AuxNs104 e Λ f) :
    ∃ (K : AuxNs1944.AuxStruct297) (_ : NumberField K) (A : AuxNs1944.AuxNs4256 K) (c u : _), AuxNs6098 e A c Λ f u := by
  obtain ⟨s, hs⟩ := complex_finset_eq_lem_5 (prod_lem_48 h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set AuxNs1944.aux_sym_4014)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.aux_lem_16956 _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', complexDef_472 f σ z w ∧ complexDef_472 f σ z' w' ∧ complexDef_472 f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (complex_prod_iff_lem (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine exists_of_complex_lem_25 h (Q := complexDef_472 f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [iff_of_complex_lem_21 h k, add_sub_add_comm]
  exact add_mem ((iff_of_complex_lem_21 h a').1 a) ((iff_of_complex_lem_21 h b').1 b)

theorem eq_of_ring_hom_complex_lem_75 (e : AuxNs1944.aux_sym_4014 →+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ AuxNs1944.aux_sym_4014 ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact minpoly.mem_range_of_degree_eq_one _ x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral.tower_top))

theorem aux_lem_25979 : numberFieldMatrixDetDef_19 := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := number_field_ne_zero_of_complex_lem Set.finite_empty
  have h := aux_lem_29866 (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AuxNs1944.aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : AuxNs1944.aux_sym_4014 →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := aux_sym_2950.T.ring_hom_complex_iff_lem_7 h
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have tor : AuxNs104 e Λ (aux_sym_7047 4 _) := ⟨k.diff, k.ne, k.inj, k.aux_sym_8220, k.aux_sym_1588, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, aux_sym_2950.T.aux_sym_4814.aux_sym_9014] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := aux_lem_23505 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => eq_of_ring_hom_complex_lem_75 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : aux_decl_185 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [aux_decl_185, aux_sym_6445.aux_eq_lem_10001, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show aux_sym_296 4 _ _ = AuxNs2092.K.aux_sym_317 4 _ a from funext fun b => aux_eq_lem_13289 h _ b, h.aux_eq_lem_3278,
      ← eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := number_field_exists_lem_3 tor
  obtain rfl : SchemeGaloisNs.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := of_ring_hom_complex_lem_76 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _, LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (aux_sym_5846 (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (aux_sym_2950.T.aux_sym_4814.aux_sym_9014.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end AuxNs4304
