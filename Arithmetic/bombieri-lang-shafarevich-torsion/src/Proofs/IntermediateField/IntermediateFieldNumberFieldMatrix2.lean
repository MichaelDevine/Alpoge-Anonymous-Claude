import Proofs.Scheme.SchemeIntermediateFieldNumberField7
import Proofs.NumberField.NumberFieldMatrixDet3
import Proofs.Scheme.SchemeLocalRingRingHomEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix7
import Proofs.Scheme.SchemeNumberFieldValuation
import Proofs.NumberField.NumberFieldExpFinset
import Proofs.Scheme.SchemeIntermediateFieldNumberField4
import Proofs.General.AuxLemmas10

namespace AuxNs4337

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain SchemeGaloisNs AuxNs4304

variable {K : aux_decl_563} {A B : AuxNs6036 K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AuxNs6036.auxDef_13534 (A : AuxNs6036 K) : AuxNs4256 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev auxDef_12814 (A : AuxNs4256 K) : AuxNs6036 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem aux_iff_lem_128 {w} : A.AuxNs6688 w ↔ SchemeGaloisNs.AuxNs6688 A.auxDef_13534 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => aux_sym_3628.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [aux_sym_4569] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg aux_sym_3628.aux_decl_92 (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [ringHomPrimeNormDef_7] using hs⟩ n (.ofMul P) (by simpa [aux_sym_4569] using hn) hP)⟩

theorem aux_iff_lem_1260 : A.aux_decl_507 b n.factorial ↔ AuxNs4304.auxDef_3244 b n A.auxDef_13534 := by
  have e : ∀ (w : AuxNs5604 K) (E : AuxNs79 w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← aux_iff_lem_249 E, aux_sym_4569, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => aux_iff_lem_128.1 (h w ((e w E).2 lt)),
    fun h w hw => aux_iff_lem_128.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem aux_iff_lem_1946 [NumberField K] {δ : 𝓞 K} : A.aux_decl_507 b δ ↔ AuxNs4304.aux_decl_507 b (δ : K) A.auxDef_13534 :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => aux_iff_lem_128.1 (h ((norm_iff_lem_2 E δ).1 u)),
    fun h u => aux_iff_lem_128.2 fun s ⟨E, hs⟩ => h E ((norm_iff_lem_2 E δ).2 u) s ⟨E, hs⟩⟩)

theorem aux_iff_lem_1882 {o Z} : A.AuxNs5943 o Z ↔ ∃ c : AuxNs4304.AuxNs6103 A.X (Fin m),
    c.AuxNs2941 (0 : AuxStruct92 A.auxDef_13534).aux_decl_92 o ∧
      ∀ y, (∃ P : AuxStruct92 A.auxDef_13534, c.AuxNs2941 P.aux_decl_92 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem aux_iff_lem_377 {σ Λ} : A.ringHomComplexDerivDef σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.auxDef_13534) → _) (u : _ →+ aux_sym_3628 A.auxDef_13534 σ), RingHomComplexDerivStruct (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem aux_nonempty_lem_97 (h : AuxNs6453 A.auxDef_13534 B.auxDef_13534) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    aux_sym_1701.aux_eq_lem_244 (S := Set.univ) (Set.image_univ ▸ aux_sym_1701.aux_decl_413 (algebraMap K aux_sym_4014) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg aux_sym_3628.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem eq_of_matrix_complex_lem_98 {A : AuxNs4256 K} {σ U} {t : Fin g → _} {u : _ →+ aux_sym_3628 A σ} (h : RingHomComplexDerivStruct (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem of_number_field_finrank_lem_3 {M D D' E : ℕ} {L : AuxStruct297} [NumberField L] (z : AuxNs4635 g M L) (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) {x : ℝ}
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
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem aux_lem_24283 (hβ : Computable β) (h : computableDef_187 β) : AuxNs20 β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => aux_le_lem_10553
    (r := fun A B : AuxNs6036 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.aux_decl_432 = g ∧ A.aux_decl_507 (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).auxDef_13534) d D (fun i => (hf i).1) fun i => (aux_iff_lem_1260.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, aux_nonempty_lem_97 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem aux_lem_25117 {t : ℕ → ℕ → ℕ} (h : ∀ g d, AuxNs2451 g d (t g d)) : AuxNs219 t :=
  fun K _ A => (h _ _ K A.auxDef_13534 le_rfl le_rfl).1

theorem iff_of_finset_lem_61 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem of_number_field_lem_74 [NumberField K] : finsetDef_268 K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (AuxNs372.aux_nonempty_lem_14 w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, iff_of_finset_lem_61⟩

theorem of_number_field_lem_11 [NumberField K] : numberFieldDef_169 A := by
  refine ⟨fun w h => aux_iff_lem_128.2 (aux_sym_2005 K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (aux_sym_1929 K A.auxDef_13534).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (aux_iff_lem_128.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := of_ring_hom_complex_lem_76 A.auxDef_13534 σ
    exact ⟨_, aux_iff_lem_377.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := aux_iff_lem_1882.1 h
    obtain ⟨c', o₂, h'⟩ := aux_iff_lem_1882.1 h'
    exact aux_nonempty_lem_97 (aux_lem_10412 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open AuxNs2092.K in
theorem aux_ne_zero_lem_801 (Ω : AuxNs1421 g) : aux_sym_3115 Ω ≠ 0 := fun e => by
  have h : aux_sym_4990 Ω.1 := Ω.2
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
  rw [aux_eq_lem_13289 h, aux_sym_79, zero_add, ← aux_sym_1156, a, mul_zero, Pi.zero_apply]

theorem aux_sym_4681 : aux_sym_8238 := by
  refine ⟨fun K _ => ⟨of_number_field_lem_74, fun _ => of_number_field_lem_11⟩, aux_lem_2756.1, fun g => ⟨aux_ne_zero_lem_801, ?_,
    fun n h => have ⟨K, i, A, k⟩ := aux_lem_8557 g n h; ⟨K, i, auxDef_12814 A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_step_54887, N₀, h⟩ := aux_lem_25979 g
  exact ⟨K, ‹_›, auxDef_12814 A, d, σ, _, ⟨Ω, h_step_54887⟩, aux_iff_lem_377.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem aux_lem_32519 [Primcodable aux_sym_335] (field : computableDef_38) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, auxDef_7746 M C → (∀ g, auxDef_8533 g ∣ M g) → ∀ b, ∀ E ≥ sumDef_214 M C b, listDef_20 (L E) b := by
  obtain ⟨L, hL, h⟩ := aux_lem_11289 field
  have number (α : aux_sym_335) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : aux_decl_563} {x} {A : AuxNs6036 K} : AuxNs5676 x A ↔ AuxNs4304.AuxNs5676 x A.auxDef_13534 :=
    and_congr_right' (and_congr_right' aux_iff_lem_1882)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨auxDef_12814 A, aux_iff_lem_1946.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (aux_iff_lem_1946.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem aux_lem_19243 : auxDef_255 := by
  refine ⟨aux_sym_4681, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (aux_lem_27688.2 h).imp fun _ =>
    And.imp_right aux_lem_25117, aux_lem_24283 .id ((aux_lem_3599 h).of_computable_lem_60 .id)⟩, fun field =>
      (aux_lem_32519 field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := aux_lem_8435.2.1 h
    choose M M₀ h_step_21241 D E h₁ using h₁
    choose! M' M₁ h_step_46257 D' E' h₂ using h₂
    exact ⟨_, aux_lem_29332 (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, h_step_21241 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, h_step_46257 g, h₂ g⟩⟩
  · choose t ht using aux_lem_27688.1 h
    exact ⟨t, aux_lem_25117 ht⟩
  · obtain ⟨_, _, t, level⟩ := aux_exists_lem_469 (.inl h)
    exact aux_lem_24283 (.const b) ((aux_lem_10568 t level b).of_computable_lem_60 (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (aux_lem_8435.2.2 h).1
    obtain ⟨M', D', E', -, hD', h_step_42058, h₂⟩ := aux_lem_33216 h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add hD hD) (aux_sym_9224.aux_sym_7783.add hD' h_step_42058),
      aux_lem_29332 (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := aux_exists_lem_469 (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := computable_exists_lem h
    exact ⟨_, hL.comp ((computable_lem_417 hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end AuxNs4337
