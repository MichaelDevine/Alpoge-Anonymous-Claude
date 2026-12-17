import Proofs.NumberField.NumberFieldMatrixFinrankEq21
import Proofs.NumberField.NumberFieldMatrixSum2
import Proofs.NumberField.NumberFieldMatrixLinearMap12
import Proofs.NumberField.NumberFieldRingHomAlgHom9
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq10
import Proofs.Finset.FinsetSumLe6
import Proofs.Scheme.SchemeIntermediateFieldNumberField12
import Proofs.NumberField.NumberFieldMatrixComputable3

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain AuxNs4304 AuxNs237 AuxNs2639

namespace AuxNs4536

open AuxNs2426 (auxDef_7885)

variable {K : aux_decl_563} {A B : AuxNs6036 K} {b n m g : ℕ}

abbrev AuxNs6036.auxDef_13534 {F : Type} [Field F] (A : AuxNs6036 F) : SchemeStruct7 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev auxDef_12814 (A : SchemeStruct7 K) : AuxNs6036 K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem aux_iff_lem_2023 {w} : A.ringHomAlgHomPrimeDef_2 w ↔ auxDef_2373 A.auxDef_13534 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => AuxNs3789.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.aux_sym_4280 E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [auxDef_4115] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg AuxNs3789.schemeRingHomDef (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [ringHomPrimeNormDef_6] using hs⟩ n (.ofMul P) (by
        simpa [auxDef_4115] using hn) hP)⟩

private theorem aux_iff_lem_128 [NumberField K] {w} : A.AuxNs6688 w ↔ auxDef_2373 A.auxDef_13534 w :=
  (aux_lem_32008 K A.auxDef_13534 w).symm

private theorem aux_iff_lem_1946 [NumberField K] {δ : 𝓞 K} :
    A.aux_decl_507 b δ ↔ AuxNs4304.aux_decl_507 b (δ : K) A.auxDef_13534 :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => aux_iff_lem_128.1 (h ((norm_iff_lem_2 E δ).1 u)),
    fun h u => aux_iff_lem_128.2 fun s ⟨E, hs⟩ => h E ((norm_iff_lem_2 E δ).2 u) s ⟨E, hs⟩⟩)

private theorem aux_iff_lem_1882 {o Z} : A.AuxNs5943 o Z ↔ ∃ c : AuxNs4304.AuxNs6103 A.X (Fin m),
    c.AuxNs2941 (0 : algHomDef_172 A.auxDef_13534).schemeRingHomDef o ∧
      ∀ y, (∃ P : algHomDef_172 A.auxDef_13534, c.AuxNs2941 P.schemeRingHomDef y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem aux_iff_lem_377 {σ Λ} : A.ringHomComplexDerivDef σ Λ ↔
    ∃ (U : _) (t : Fin (auxDef_10826 A.auxDef_13534) → _) (u : _ →+ AuxNs3789 A.auxDef_13534 σ),
      RingHomComplexDerivStruct2 (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem aux_nonempty_lem_97 (h : AuxNs6453 A.auxDef_13534 B.auxDef_13534) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    aux_eq_lem_5402 (S := Set.univ) (Set.image_univ ▸ of_scheme_ring_hom_lem_5
      (algebraMap K aux_sym_7787) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg AuxNs3789.aux_sym_4280 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem eq_of_matrix_complex_lem_98 {A : SchemeStruct7 K} {σ U} {t : Fin g → _} {u : _ →+ AuxNs3789 A σ}
    (h : RingHomComplexDerivStruct2 (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem of_number_field_finrank_lem_3 {M D D' E : ℕ} {L : intermediateFieldDef_13} [NumberField L]
    (z : AuxNs4635 g M L)
    (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    numberFieldFinrankRingHomDef_10 ⟨z.Ω, z.aux_sym_5808⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.complex_le_lem_6 M₀ h_step_21241
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem aux_lem_29332 {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, AuxNs3099 g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → numberFieldMatrixDetDef_17 g M d k (D' (g, d, k)) (E' (g, d, k))) :
    AuxNs403 fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := aux_iff_lem_377.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, h_step_21241, h⟩ := h A.aux_decl_432
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.auxDef_13534 S σ U t u le_rfl rfl (fun w hw => aux_iff_lem_128.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.aux_sym_5808⟩, ⟨N, Q, eq_of_matrix_complex_lem_98 hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      of_number_field_finrank_lem_3 z M₀ h_step_21241 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, h_step_21241, h⟩ := h' A.aux_decl_432
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.auxDef_13534 S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => aux_iff_lem_128.1 (good w hw)) hu Ω.2 N₀ (fun v aux_sym_6589 => (h₁ v aux_sym_6589).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.aux_sym_5808⟩ = Ω := Subtype.ext e
    exact of_number_field_finrank_lem_3 z M₀ h_step_21241 (by positivity) hL h₄ le_add_self

theorem aux_le_lem_10553 {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem iff_of_finset_lem_61 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open aux_sym_4781.AuxNs6036.Complex in
theorem aux_eq_lem_8460 {F : Type} [Field F] (A : AuxNs6036 F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := aux_lem_10964 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((le_of_alg_hom_lem_26 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (AuxNs6036.Complex.schemeDef_245 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', aux_sym_5944⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val aux_sym_5944, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.le_of_scheme_lem θ y))

theorem aux_lem_17647 (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.AuxNs5943 o Z) :
    A.AuxNs5943 o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := aux_iff_lem_1882.1 h
  refine aux_iff_lem_1882.2 ⟨AuxNs6103.aux_sym_254 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AuxNs6103.iff_of_scheme_lem_21 c]
    have : (0 : algHomDef_172 A.auxDef_13534).schemeRingHomDef ≫ f.hom.left =
      (0 : algHomDef_172 B.auxDef_13534).schemeRingHomDef :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.aux_sym_4280 ≫ f.hom), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.aux_sym_4280 ≫ f.inv), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).2 ?_⟩
    have : P.schemeRingHomDef = ((P.aux_sym_4280 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem of_number_field_lem_11 [NumberField K] : numberFieldDef_169 A := by
  refine ⟨?_, fun _ => aux_iff_lem_128.trans aux_iff_lem_2023.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => aux_lem_17647 f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := aux_eq_lem_8460 A
    rw [AuxNs6036.aux_decl_432, h]
    rfl
  · obtain ⟨S, hS⟩ := (aux_sym_1929 K A.auxDef_13534).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (aux_iff_lem_128.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := of_ring_hom_complex_lem_76 A.auxDef_13534 σ
    exact ⟨_, aux_iff_lem_377.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := aux_iff_lem_1882.1 h
    obtain ⟨c', o₂, h'⟩ := aux_iff_lem_1882.1 h'
    exact aux_nonempty_lem_97 (aux_lem_10412 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold AuxNs6036.aux_decl_432
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem aux_ne_zero_lem_801 (Ω : AuxNs1421 g) : aux_sym_3115 Ω ≠ 0 := fun e => by
  have h : AuxNs628 Ω.1 := Ω.2
  refine aux_ne_zero_lem_1156 h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : aux_sym_5167.aux_sym_6953.matrixComplexDef_138 8 Ω.1 c = aux_sym_3115 Ω c := by
    unfold aux_sym_3115 aux_sym_5167.aux_sym_6953.matrixComplexDef_138 aux_sym_5167.aux_sym_6953.aux_sym_3667
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [aux_sym_3965 h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [AuxNs4304.aux_eq_lem_15779 h, aux_decl_655, zero_add, ← aux_sym_1156, a, mul_zero,
    Pi.zero_apply]

theorem aux_sym_4681 : aux_sym_8238 := by
  refine ⟨fun K _ => ⟨⟨?_, iff_of_finset_lem_61⟩, fun _ => of_number_field_lem_11⟩, fun _ _ => aux_eq_lem_8460,
    fun g =>
    ⟨aux_ne_zero_lem_801, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := aux_lem_8557 g n h; ⟨K, i, auxDef_12814 A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_step_54887, N₀, h⟩ := aux_lem_25979 g
    exact ⟨K, ‹_›, auxDef_12814 A, d, σ, _, ⟨Ω, h_step_54887⟩, aux_iff_lem_377.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := aux_lem_27268 _ g.succ_ne_zero
    exact ⟨K, ‹_›, auxDef_12814 A, d, w, mt aux_iff_lem_128.1 h⟩

private theorem aux_lem_24283 {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, AuxNs4185 g (min b n) n (H b n)) :
    AuxNs20 fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => aux_le_lem_10553
    (r := fun A B : AuxNs6036 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.aux_decl_432 = g ∧ A.aux_decl_507 b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).auxDef_13534) d D (fun i => (hf i).1) fun i w E lt =>
        aux_iff_lem_128.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← aux_iff_lem_249 E, auxDef_4115,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, aux_nonempty_lem_97 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem aux_iff_lem_648 {β : Basis (Fin n) ℚ K} {x : AuxNs2861 n} :
    AuxNs5676 (auxDef_281 β) x A ↔ AuxNs4304.AuxNs5676 (x.aux_decl_158 β) A.auxDef_13534 := by
  refine aux_iff_lem_1882.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem of_number_field_lem_17 {Φ : matrixFinsetDef_8} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : intermediateFieldDef_13) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, AuxNs5886 β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : SchemeStruct7 K, AuxNs4304.aux_decl_507 b (auxDef_281 β δ) A ∧
        AuxNs4304.AuxNs5676 (AuxNs2861.aux_decl_158 β x) A) ∧
        ∀ A : SchemeStruct7 K, AuxNs4304.aux_decl_507 b (auxDef_281 β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ AuxNs4304.AuxNs5676 (AuxNs2861.aux_decl_158 β x) A) :
    auxDef_269 Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : aux_sym_335)) = auxDef_281 β := funext fun v => by
    rw [auxDef_281, Basis.equivFun_symm_apply]
  have e₂ : auxDef_281 β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, aux_iff_lem_648, aux_iff_lem_1946, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨auxDef_12814 A, k⟩, fun A => q A.auxDef_13534⟩

attribute [local irreducible] Computable AuxNs237.auxDef_137 auxDef_5756 in
theorem aux_lem_19243 : auxDef_255 := by
  refine ⟨aux_sym_4681, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (aux_lem_27316 e C h g d).aux_le_lem_121 F A.auxDef_13534 hd hg,
    aux_lem_24283 fun b n => (aux_lem_4666 e C h b n _ le_rfl).classes,
      of_number_field_lem_17 (aux_lem_7377 e C h),
    of_number_field_lem_17 fun K _ n β T t δ b o i => (aux_lem_7508 e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    of_number_field_lem_17 fun K _ n β T t δ b o i => ⟨aux_lem_13895 e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨computable_lem_675 he hC, computable_lem_856 he hC, ?_⟩⟩⟩
  · have h := aux_lem_3245 h
    exact aux_lem_29332
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.aux_lem_4848 (h _).1 (h _).2.1 fun _ => list_sum_le_lem_4 _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.aux_lem_22247 (h g).1 (h g).2.1 hk fun _ => list_sum_le_lem_4 _⟩
  · have E := (computable_lem_417 (computable_lem_569 he)
      (computable_lem_395 he hC (computable_lem_569 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact ComputableListNs.computable_lem_804 (ComputableListNs.computable_lem_674 .fst (.const 1))
      (computable_lem_44 .fst (computable_lem_20 .fst E .snd) .snd)

end AuxNs4536
