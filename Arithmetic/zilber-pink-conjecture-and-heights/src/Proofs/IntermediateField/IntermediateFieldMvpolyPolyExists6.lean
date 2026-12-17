import Proofs.Galois.GaloisIntermediateFieldNumberField62
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly14
import Proofs.General.AuxLemmas242
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs6496
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_9078.aux_sym_6091.aux_sym_5800
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800 aux_sym_5629 mvpoly_aeval_eq_lem_44 mem_of_mvpoly_lem_2
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem exists_of_mvpoly_lem_3 (f : MvPolynomial τ ℤ) : ∃ Y, AuxNs30 f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (aux_sym_4958.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((aux_sym_2248 a (Nat.le_add_right x y)).add (aux_sym_2248 b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, aux_lem_8308 a (aux_sym_10128 i)⟩
theorem aux_lem_9130 {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : mvpolyPolyCoeffDef_5 p Y) (l : Y ≤ Y') : mvpolyPolyCoeffDef_5 p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => aux_sym_2248 (h.2.2 k) l⟩
theorem aux_lem_12302 {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ aux_decl_700 T) : ∃ p Y, mvpolyPolyCoeffDef_5 p Y ∧ ∀ i, p.eval₂ (aux_sym_1037 T) (a i) = 0 := by
  choose q aux_sym_1323 aux_sym_1492 using fun i => aux_iff_lem_1957.1 (h i)
  choose Y hY using fun k => exists_of_mvpoly_lem_3 ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => aux_sym_1323 i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact aux_sym_2248 (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using mvpoly_lem_190 (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (aux_sym_1492 i)
theorem mvpoly_aux (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, aux_sym_3129, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 aux_sym_3129, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem aeval_eq_of_mvpoly_lem_135 (g : MvPolynomial σ ℤ) : aux_sym_5629 T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (aux_sym_5629 T).comp (map (Int.castRingHom ℚ))) (g := aux_sym_1037 T) (RingHom.ext_int _ _)
    fun i => by simp [aux_sym_1037]) g
theorem lt_of_subring_finset_lem {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem lt_of_mvpoly_lem_5 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * aux_sym_5629 T f ∈ (aux_sym_1037 T).range :=
  (mvpoly_aux f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((aeval_eq_of_mvpoly_lem_135 g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem aux_lt_lem_1052 {a : L} (h : a ∈ aux_sym_4464 T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ aux_decl_700 T := by
  obtain ⟨p, hp, e⟩ := aux_iff_lem_106.1 h
  obtain ⟨M, M0, hM⟩ := lt_of_subring_finset_lem (Finset.range p.natDegree) _ fun k => lt_of_mvpoly_lem_5 (T := T) (p.coeff k)
  refine ⟨M, M0, mem_of_poly_coeff_lem_13 (p := (p.map (aux_sym_5629 T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (aux_sym_8037 _ (aux_mem_lem_689 T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem aux_sym_240 [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (AuxNs4558.aux_sym_284 σ L T hT F).1 t
  obtain ⟨j, e⟩ := aux_lem_20466 hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (aux_sym_1568 T i)).trans (h i)⟩
theorem ring_hom_complex_eq_of_poly_lem_4 {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (aux_sym_9078.F.aux_lem_3728 (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure aux_sym_1905 (κ : Type) where
  n : ℕ
  K : Type
  [aux_sym_4494 : Field K]
  [aux_sym_7755 : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ aux_decl_700 x
  aux_sym_5331 : ∀ i, M * x i ∈ (aux_sym_1037 ξ).range
attribute [instance] aux_sym_1905.aux_sym_4494 aux_sym_1905.aux_sym_7755 aux_sym_1905.ac

theorem aux_lem_14711 {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : aux_sym_1905 κ, RingHom.ker (aux_sym_5629 G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := aux_lem_15288 ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := AuxNs4558.ring_hom_eq_lem_7 _ _ K g.toRingHom (aux_sym_5629 x) g2 g1 hx.1
  have inj := injective_of_ring_hom_lem_6 g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (aux_sym_9078.F.aux_lem_3728 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := aux_sym_240 hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : aux_sym_5629 (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := aux_eq_lem_244 fun i => aux_eq_lem_2813 i
  obtain ⟨M, M0, hM⟩ := lt_of_subring_finset_lem Finset.univ _ fun i => aux_lt_lem_1052 (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (aux_iff_lem_106.2 (hψ ▸ of_ring_hom_lem_82 ψ (g2 _)))
  obtain ⟨M', aux_sym_1090, hM'⟩ := lt_of_subring_finset_lem (a := x) Finset.univ (aux_sym_1037 fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : aux_sym_5629 (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← aux_eq_lem_2813 (T := x) i, ← hψ]; rfl
    exact this ▸ lt_of_mvpoly_lem_5 f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 aux_sym_1090, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (aux_sym_5629 fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem aux_sym_1905.aux_sym_6480 {κ : Type} (G : aux_sym_1905 κ) (i : κ) : G.ξ i ∈ aux_sym_4464 G.x := aux_mem_lem_304 G.pos (aux_mem_lem_2043 (G.int i))
theorem aux_sym_1905.aux_sym_283 {κ : Type} (G : aux_sym_1905 κ) {s : κ → ℂ} (h : RingHom.ker (aux_sym_5629 G.ξ) ≤ RingHom.ker (aux_sym_5629 s)) :
    ∃ p : aux_sym_4464 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := AuxNs4558.ext _ (aux_sym_4464 G.x) ℂ ((aux_sym_5629 G.ξ).codRestrict _ (mem_of_mvpoly_lem_2 _ G.aux_sym_6480 (aux_mem_lem_207 _))) (aux_sym_5629 s) (fun a =>
    of_ring_hom_lem_123 (i := (aux_sym_4464 G.x).subtype) Subtype.val_injective ((aux_sym_10118 (aux_sym_5629 G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => aux_eq_lem_15771 (T := G.ξ) q ▸ hO _
      refine aux_iff_lem_386.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.aux_sym_5331 i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ aux_sym_8037 O (fun i => aux_eq_lem_2813 (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [aux_lem_9595 p (G.aux_sym_6480 i), ← aux_eq_lem_2813 (T := s) i, ← hp]; exact congrArg p (Subtype.ext (aux_eq_lem_2813 i).symm)⟩

theorem aux_sym_6499 (aux_sym_9531 : auxDef_4192) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (h_step_2388 : ∀ s ∈ 𝒮, s o = ζ)
    (h : aux_sym_1905 κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (aux_sym_1905 κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : aux_sym_4464 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : aux_sym_1905 κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (aux_sym_5629 G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (aux_lem_14711 ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := aux_lem_14711 P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := ring_hom_complex_eq_of_poly_lem_4 hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, h_step_2388 s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : aux_sym_1905 κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((aeval_eq_of_mvpoly_lem_135 _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((aeval_eq_of_mvpoly_lem_135 _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := aux_sym_9531 _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (aux_sym_5629 s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((aeval_eq_of_mvpoly_lem_135 _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).aux_sym_283 (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem intermediate_field_finrank_le_of_alg_hom_lem (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[AuxNs187 T] L) i, g (x i) ∈ R) :
    Module.finrank (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := intermediate_field_lem_11 (K := AuxNs187 T) x
  rw [← AlgHom.card (AuxNs187 T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (alg_hom_eq_of_intermediate_field_lem_6 _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem card_le_of_alg_hom_finset_lem_2 (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[AuxNs187 T] L, g a ∈ R) : aux_sym_377 T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := intermediate_field_finrank_le_of_alg_hom_lem hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem aux_sym_1032 [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[AuxNs187 T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : mvpolyPolyCoeffDef_5 p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[AuxNs187 T] L) a, p.eval₂ (aux_sym_1037 w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (aux_sym_1037 w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : aux_sym_1037 (fun i => g (w i)) = (g : L →+* L).comp (aux_sym_1037 w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_1037]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem of_eval_lem (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : mvpolyPolyCoeffDef_5 p Y) (h_step_5294 : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, aux_sym_1830 T (ν * w i) Y) {a : L} (e : p.eval₂ (aux_sym_1037 w) a = 0) : aux_sym_1830 T (ν ^ Y * a) (aux_sym_638 Y) := by
  simpa using aux_lem_31490 aux_sym_2249.aux_decl_233 AuxNs366.aux_lem_294 hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 h_step_5294 hν hw aux_lem_4565 (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem aux_le_lem_2198 (Y : ℕ) : Y ≤ aux_sym_638 Y := Nat.le_add_left _ _
theorem alg_hom_finset_eq_zero_lem (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : mvpolyPolyCoeffDef_5 p Y)
    (hq : mvpolyPolyCoeffDef_5 q Y) (h_step_5294 : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, aux_sym_1830 T (t i) Y ∧ t i ∈ AuxNs187 T) (hu : ∀ i, q.eval₂ (aux_sym_1037 t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (aux_sym_1037 u) a = 0 → ν ^ aux_sym_638 Y * a ∈ aux_decl_700 T ∧
      ∀ b, p.eval₂ (aux_sym_1037 u) b = 0 → aux_sym_1830 T (ν ^ aux_sym_638 Y * (a - b)) (aux_sym_638 (aux_sym_638 Y) + 1) ∧ ∀ g : L ≃ₐ[AuxNs187 T] L, g (ν ^ aux_sym_638 Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_sym_1032 (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := aux_sym_1032 (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, aux_sym_2416 g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h_step_5294.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (aux_sym_1037 u) a = 0 → aux_sym_1830 T (ν ^ aux_sym_638 Y * a) (aux_sym_638 (aux_sym_638 Y)) := fun a => of_eval_lem hT (aux_lem_9130 hp (aux_le_lem_2198 Y)) h_step_5294
    (aux_lem_19769 hν (aux_le_lem_2198 Y)) fun i => by
      simpa using of_eval_lem hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ aux_sym_638 Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ aux_sym_638 Y : L) a b ▸ ((z a e).aux_sym_60 (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (aux_sym_3055.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end aux_sym_6671.H.AuxNs6496
