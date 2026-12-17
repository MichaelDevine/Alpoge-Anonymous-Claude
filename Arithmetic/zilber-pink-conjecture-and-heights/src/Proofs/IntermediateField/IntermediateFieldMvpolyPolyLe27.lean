import Proofs.NumberField.NumberFieldMvpolyMatrix119

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open aux_sym_9078.aux_sym_3096 MvPolynomial
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
variable {ι σ F : Type} [Fintype ι]

theorem card_le_of_mvpoly_lem_16 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem of_mvpoly_lem_291 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem aux_eq_lem_15152 [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (of_mvpoly_lem_291 h hμ)
  simp only [aeval_prod_eq_lem_2, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem card_of_mvpoly_lem_8 {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : aux_sym_4958 f D B) :
    aux_sym_4958 (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := aux_sym_2249.aux_decl_233 _ f D B h
  refine (aux_sym_4958.aux_sym_39 _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_of_mvpoly_lem_16 h1)) h.aux_sym_189)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (of_mvpoly_lem_291 h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.aux_sym_189
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem aux_lem_4488 {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem aux_sym_7960 [IsAlgClosed F] (h : AuxStruct76 Y Z z I P) (hY : aux_sym_6058 Y) (m : Fintype.card ι ≤ Y) (aux_sym_5944 : aux_sym_8248 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, aux_sym_10453 Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := aux_sym_787.aux_lem_15288 ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, aux_sym_398⟩ := (AuxNs4558.aux_sym_284 _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (aux_sym_1037 T f) = aux_sym_1037 (z ∘ I) f := fun f => by
    rw [aeval_eq_of_mvpoly_lem_140, aux_sym_10227 ev (aux_sym_1568 T), funext aux_sym_398]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [aeval_eval_eq_of_mvpoly_lem_57, mvpoly_poly_eq_of_option_lem_3, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have aux_sym_9284 : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, aux_sym_10453 Y (l j) := fun j => coeff_of_mvpoly_option_lem_4 (h.sz j) _
  have aux_sym_7392 : ∀ j, aux_sym_1037 (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (aux_sym_9284 j)
    (h.ind _ ((sl j).mono ((aux_sym_3620.aux_le_lem_8309 20 Y).trans aux_sym_5944)) e)
  have h_step_48776 : ∀ j, aux_sym_1037 T (l j) ≠ 0 := fun j e => aux_sym_7392 j (by rw [← vj, e, aux_sym_290])
  have aux_sym_1403 := fun j => Polynomial.monic_integralNormalization (aux_sym_9284 j)
  have aux_sym_2809 : ∀ j, ((U (P j)).integralNormalization.map (aux_sym_1037 T)).natDegree = (U (P j)).natDegree := fun j =>
    ((aux_sym_1403 j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a aux_sym_5130 a1 a2 using fun j => (AuxNs4558.aux_sym_284 _ L T hT F).2 ev _ (aux_sym_1037 (z ∘ I) (l j) * z j) ((aux_sym_1403 j).map (aux_sym_1037 T))
    (fun k => aux_sym_787.coeff_mem_lem_57 _ (aux_sym_1568 T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (aux_sym_1403 j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((aeval_eval_eq_of_mvpoly_lem_57 (z ∘ aux_sym_8995 I j) _).symm.trans (h.root j)))
  have ha : ∀ j, aux_sym_4240 T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (poly_of_coeff_eval_lem (aux_sym_6212 (Y * Y)) ((aux_sym_1403 j).map (aux_sym_1037 T)) (a1 j) fun k hk => by
    rw [aux_sym_2809] at hk ⊢
    have := aux_sym_6619 (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact aux_sym_4240.aux_decl_80 (((coeff_of_mvpoly_option_lem_4 (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((aux_sym_5701.aux_sym_5862 Y).pow (by omega)).2))).mono le_rfl
    ((aux_sym_5701.aux_sym_121 ((aux_sym_2809 j).trans_le (aux_sym_6619 (h.sz j)))).mul (aux_sym_5701.aux_sym_5862 _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = aux_sym_1037 T (l j) * ζ j := ⟨fun j => a j / aux_sym_1037 T (l j), fun j =>
    (mul_div_cancel₀ _ (h_step_48776 j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (aeval_eval_eq_of_mvpoly_lem_57 (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h_step_48776 _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have aux_sym_8738 : ∀ j, aux_sym_1037 T (∏ i, l i) * ζ j = aux_sym_1037 T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, aux_sym_4240 T (aux_sym_1037 T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (aux_sym_4240.aux_decl_100 s fun i _ => aux_sym_4240.aux_decl_80 (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((aux_sym_5701.aux_sym_5862 Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (aux_sym_1037 T (∏ i, l i)) fun j => aux_sym_1037 T (∏ i, l i) * ζ j
  have hb : ∀ o, aux_sym_4240 T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((aux_sym_5701.aux_sym_5862 _).le (by omega))) fun j => (show b (some j) = _ from aux_sym_8738 j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = aux_sym_1037 (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [aux_sym_10227 ev fun o => (hb o).aux_sym_6480, ← aux_eq_lem_15152 _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (aux_sym_8738 j)).trans ?_)
    rw [aux_lem_585 ev (hl _).aux_sym_6480 (aux_sym_5130 j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [aux_eq_lem_15152 _ _ le_rfl, e, mul_zero, aux_sym_290, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_7392 i))
  have d := (aux_sym_2249.aux_decl_233 _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have aux_sym_1988 : ∀ f, aux_sym_1037 T f ∈ IntermediateField.adjoin (AuxNs187 T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, aux_sym_8037 _ (aux_sym_2301 T) f⟩ : AuxNs187 T)
  have aux_sym_8407 : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .aux_decl_256 le_rfl | exact .aux_decl_256 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have aux_sym_6691 : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .aux_decl_256 le_rfl | exact .aux_decl_256 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .aux_lem_283 (by omega)
  have := AuxNs366.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (aux_sym_1225 h.ind aux_sym_398) ((aux_sym_4240.comp (card_of_mvpoly_lem_8 s) (aux_sym_6212 _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((aux_sym_5701.aux_sym_121 le_rfl).pow m).mul (aux_sym_5701.aux_sym_5862 Y)).mul ((aux_sym_5701.aux_sym_5862 _).pow le_rfl)).2))
    ((poly_finrank_le_of_intermediate_field_lem_7 (aux_sym_8037 _ (Option.rec (aux_sym_1988 _) fun j => (show b (some j) = _ from aux_sym_8738 j) ▸ mul_mem (aux_sym_1988 _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (aux_lem_4488 a (fun j => ⟨_, ((aux_sym_1403 j).map (aux_sym_1037 T)).ne_zero, (aux_sym_2809 j).trans_le (aux_sym_6619 (h.sz j)),
        fun k => ⟨⟨_, aux_sym_787.coeff_mem_lem_57 (AuxNs187 T) (aux_sym_2301 T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((aux_sym_8407 hY).trans aux_sym_5944) ((aux_sym_6691 hY).trans aux_sym_5944) (by rw [key f Y d, e, mul_zero])
  rw [aux_eq_lem_15152 _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => h_step_48776 i))

end AuxNs893.AuxNs643
