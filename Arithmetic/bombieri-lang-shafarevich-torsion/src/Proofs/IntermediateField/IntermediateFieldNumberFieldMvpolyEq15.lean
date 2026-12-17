import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace9
set_option autoImplicit false

noncomputable section
namespace aux_sym_7646.B.AuxNs6787
open MvPolynomial NumberField Module IntermediateField aux_sym_4033 aux_sym_7646.BirationalCaseInternal

theorem aux_sym_9307 (Ω : Type) [Field Ω] [CharZero Ω] (r : ℕ) (B : ℝ) : ∃ Z : Set Ω, Z.Finite ∧ ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* Ω) (a : L), finrank ℚ L = r → AuxNs211 B a → φ a ∈ Z := by
  classical
  let C := Nat.ceil (max B 1 ^ r * r.choose (r / 2))
  refine ⟨_, Polynomial.bUnion_roots_finite (algebraMap ℤ Ω) r (Set.finite_Icc (-C : ℤ) C), fun L _ _ φ a e h => ?_⟩
  subst e
  have m := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.1
  simp_rw [Set.mem_iUnion]
  refine ⟨_, ⟨?_, fun i => ?_⟩, Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero h.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom a _).trans (by rw [minpoly.aeval, map_zero])⟩⟩
  · rw [← (minpoly.monic h.1).natDegree_map (algebraMap ℤ ℚ), ← m]
    exact minpoly.natDegree_le a
  rw [Set.mem_Icc, ← abs_le, ← @Int.cast_le ℝ]
  refine (Eq.trans_le ?_ <| Embeddings.coeff_bdd_of_norm_le h.2 i).trans (Nat.le_ceil _)
  rw [m, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
theorem aux_sym_10243 (Ω : Type) [Field Ω] [CharZero Ω] (c : ℕ) (H : ℝ) : ∃ Z : Set Ω, Z.Finite ∧ ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* Ω) (a : L), finrank ℚ L ≤ c → AuxNs32 H a → φ a ∈ Z := by
  choose Z f h using fun r => aux_sym_9307 Ω r (H * H)
  refine ⟨_, (Set.finite_Iic c).biUnion fun r _ => (Set.finite_Iic ⌈H⌉₊).biUnion fun b _ => (f r).image ((b : Ω)⁻¹ * ·), fun L _ _ φ a l ⟨⟨b, aux_sym_3389, aux_sym_3176, i⟩, k⟩ => ?_⟩
  refine Set.mem_biUnion l (Set.mem_biUnion (show b ∈ Set.Iic ⌈H⌉₊ from Nat.cast_le.1 (aux_sym_3176.trans (Nat.le_ceil H))) ⟨_, h _ L φ _ rfl ⟨i, fun ι => ?_⟩, ?_⟩)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul aux_sym_3176 (k ι) (norm_nonneg _) (b.cast_nonneg.trans aux_sym_3176)
  · simp [aux_sym_3389.ne']
theorem aux_sym_5331 {Ω : Type} [Field Ω] {m : ℕ} (c : ℕ) {Z : Set Ω} (f : Z.Finite) : {χ : MvPolynomial (Fin m) Ω | χ.totalDegree ≤ c ∧ ∀ α, χ.coeff α ∈ Z}.Finite := by
  have := (Finsupp.finite_of_degree_le (σ := Fin m) c).to_subtype
  refine Set.Finite.of_injOn (f := fun (χ : MvPolynomial (Fin m) Ω) (α : {α : Fin m →₀ ℕ | α.degree ≤ c}) => χ.coeff α.1) (t := {g | ∀ i, g i ∈ Z}) (fun χ h α => h.2 α.1) (fun χ h χ' h' e => MvPolynomial.ext _ _ fun α => ?_) (Set.Finite.pi' fun _ => f)
  by_cases l : α.degree ≤ c
  · exact congrFun e ⟨α, l⟩
  · rw [coeff_eq_zero_of_totalDegree_lt (h.1.trans_lt (not_le.1 l)), coeff_eq_zero_of_totalDegree_lt (h'.1.trans_lt (not_le.1 l))]

variable {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {n N d : ℕ}
theorem aux_sym_294 {D : Type} [CommRing D] [IsDomain D] [Algebra Ω D] (y : Fin (n + 1) → D) (gy : Algebra.adjoin Ω (Set.range y) = ⊤) (π : D →ₐ[Ω] R) (g : adjoin Ω (Set.range (π ∘ y)) = ⊤)
    (r : Algebra.trdeg Ω R = n) {f : D} (o : f ≠ 0) (z : π f = 0) : AlgebraicIndependent Ω y := by
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω (Set.range (π ∘ y))) R := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, g.ge trivial⟩ : adjoin Ω (Set.range (π ∘ y))))⟩
  obtain ⟨s, u, b⟩ := exists_isTranscendenceBasis_subset (R := Ω) (Set.range (π ∘ y))
  choose i e using fun a : s => u a.2
  have p : (fun a => π ((y ∘ i) a)) = Subtype.val := funext e
  have v : AlgebraicIndependent Ω (y ∘ i) := .of_comp π (by rw [← p] at b; exact b.1)
  have w := (v.option_iff_transcendental f).2 fun a => Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker π) o z a (eq_bot_iff.2 fun x k => by
    obtain ⟨P, h⟩ := (Algebra.adjoin_range_eq_range_aeval Ω _).le x.2
    have k' : π (aeval (y ∘ i) P) = 0 := (congrArg π h).trans k
    rw [comp_aeval_apply, p] at k'
    exact Subtype.ext (h.symm.trans (by rw [algebraicIndependent_iff.1 b.1 P k', map_zero]; rfl)))
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω (Set.range y)) D := ⟨fun a => isAlgebraic_algebraMap (⟨a, gy.ge trivial⟩ : Algebra.adjoin Ω (Set.range y))⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω y (le_of_eq_of_le (by simp [b.cardinalMk_eq_trdeg, r]) w.cardinalMk_le_trdeg)).1
theorem mvpoly_lem_11 (t : Fin (n + 1) → R) (g : adjoin Ω (Set.range t) = ⊤) (r : Algebra.trdeg Ω R = n) {χ : MvPolynomial (Fin (n + 1)) Ω} (c0 : χ ≠ 0) (c : aeval t χ = 0) :
    RingHom.ker (aeval t : MvPolynomial (Fin (n + 1)) Ω →ₐ[Ω] R) ∈ (Ideal.span {χ}).minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, (Ideal.span_singleton_le_iff_mem _).2 c⟩, fun 𝔮 q l f z => by_contra fun o => ?_⟩
  have := q.1
  have ay : (aeval fun j => Ideal.Quotient.mkₐ Ω 𝔮 (X j)) = Ideal.Quotient.mkₐ Ω 𝔮 := algHom_ext fun j => aeval_X _ j
  have l' : ∀ a ∈ 𝔮, aeval t a = 0 := fun a h => l h
  have k : ∀ P, Ideal.Quotient.liftₐ 𝔮 (aeval t) l' (Ideal.Quotient.mkₐ Ω 𝔮 P) = aeval t P := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp 𝔮 _ l')
  refine c0 (algebraicIndependent_iff.1 (aux_sym_294 (fun j => Ideal.Quotient.mkₐ Ω 𝔮 (X j)) ?_ (Ideal.Quotient.liftₐ 𝔮 (aeval t) l') ?_ r (f := Ideal.Quotient.mkₐ Ω 𝔮 f)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 o) ((k f).trans z)) χ ?_)
  · rw [Algebra.adjoin_range_eq_range_aeval, ay, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective Ω 𝔮
  · rw [← g]; congr 2; exact funext fun j => (k _).trans (aeval_X t j)
  · rw [ay]; exact Ideal.Quotient.eq_zero_iff_mem.2 (q.2 (Ideal.mem_span_singleton_self χ))
theorem aux_lem_17079 {D : Type} [CommRing D] [Algebra Ω D] (a : D →ₐ[Ω] R) (a' : D →ₐ[Ω] R') (i : Function.Injective a) (i' : Function.Injective a') (s : ∀ z, ∃ x y, z = a x / a y) :
    ∃ e : R →ₐ[Ω] R', ∀ x, e (a x) = a' x := by
  let _ : Algebra D R := a.toRingHom.toAlgebra
  have : IsScalarTower Ω D R := .of_algebraMap_eq fun c => (a.commutes c).symm
  have : FaithfulSMul D R := (faithfulSMul_iff_algebraMap_injective D R).2 i
  have : IsFractionRing D R := .of_field D R s
  exact ⟨IsFractionRing.liftAlgHom i', IsFractionRing.lift_algebraMap i'⟩
theorem aux_sym_369 {ι : Type} (t : ι → R) (t' : ι → R') (g : adjoin Ω (Set.range t) = ⊤) (g' : adjoin Ω (Set.range t') = ⊤)
    (k : RingHom.ker (aeval t : MvPolynomial ι Ω →ₐ[Ω] R) = RingHom.ker (aeval t' : MvPolynomial ι Ω →ₐ[Ω] R')) : ∃ e : R →ₐ[Ω] R', e.fieldRange = ⊤ := by
  obtain ⟨P, h⟩ : ∃ P, RingHom.ker (aeval t' : MvPolynomial ι Ω →ₐ[Ω] R') = P := ⟨_, rfl⟩
  have A : ∀ (S : Type) [Field S] [Algebra Ω S] (f : MvPolynomial ι Ω →ₐ[Ω] S), RingHom.ker f = P → ∃ a : (_ ⧸ P) →ₐ[Ω] S, Function.Injective a ∧ ∀ x, a (Ideal.Quotient.mk P x) = f x := by
    rintro S _ _ f rfl
    exact ⟨Ideal.kerLiftAlg f, Ideal.kerLiftAlg_injective f, Ideal.kerLiftAlg_mk f⟩
  obtain ⟨a, i, u⟩ := A R _ (k.trans h)
  obtain ⟨a', i', u'⟩ := A R' _ h
  obtain ⟨e, v⟩ := aux_lem_17079 a a' i i' fun z => by
    obtain ⟨x, y, e⟩ := (mem_adjoin_range_iff Ω t z).1 (g.ge trivial)
    exact ⟨Ideal.Quotient.mk P x, Ideal.Quotient.mk P y, by rw [u, u, e]⟩
  refine ⟨e, top_le_iff.1 (g'.ge.trans (adjoin_le_iff.2 ?_))⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨_, (v _).trans ((u' _).trans (aeval_X t' j))⟩
theorem aux_sym_8472 {I : Ideal (MvPolynomial (Fin N) Ω)} {x : Fin N → R} (h : auxDef_3164 I x) (e : R →ₐ[Ω] R') (s : e.fieldRange = ⊤) : auxDef_3164 I fun i => e (x i) := by
  refine ⟨fun f m k => by rw [h.1 f m k, ← comp_aeval_apply]; exact (map_eq_zero e).symm, top_le_iff.1 (s.ge.trans ?_)⟩
  rw [AlgHom.fieldRange_eq_map, ← h.2, adjoin_map]
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨_, ⟨i, j, rfl⟩, rfl⟩
  exact ⟨i, j, map_div₀ e _ _⟩

theorem alg_hom_eq_lem_33 (fb : linearMapIdealAlgHomDef) {J : Type} (G : J → aux_sym_123 N Ω) : aux_decl_279 (gen (aux_sym_10091 (algebraMap Ω R) G)) = (aux_decl_279 (gen G)).map (map (algebraMap Ω R)) := by
  rw [← (fb N Ω R _).2.1, gen, gen, Ideal.map_span, ← Set.range_comp]; rfl
theorem aux_sym_9431 (aux_sym_6682 : idealRingHomEvalDef_2) {a b : ℕ} {I : Ideal (aux_sym_123 N Ω)} (h : AuxNs6188 n d a b I) : aux_decl_279 I = I ∧ I.IsPrime ∧ ∀ l, X l ∉ I := by
  have e : aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) = I := Ideal.ext fun f => (h.cut f).symm
  have s : aux_decl_279 I = I := by rw [← e]; exact (aux_sym_6682 N Ω _).2.1
  obtain ⟨P, p, q, r⟩ := h.integral Ω (RingHom.id Ω)
  rw [show map (σ := Fin N) (RingHom.id Ω) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at q
  obtain rfl : P = I := (Ideal.ext q : P = aux_decl_279 I).trans s
  exact ⟨s, p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X Ω l))⟩
theorem up (aux_sym_6682 : idealRingHomEvalDef_2) (fb : linearMapIdealAlgHomDef) {a b : ℕ} {I : Ideal (aux_sym_123 N Ω)} (h : AuxNs6188 n d a b I) : AuxNs6188 n d a b (I.map (map (algebraMap Ω R))) := by
  have := ((aux_sym_6682 N Ω I).2.2.2.2.2.2 R (algebraMap Ω R)).2.2.2.2 n d a b h
  rwa [(fb N Ω R I).2.1, (aux_sym_9431 aux_sym_6682 h).1] at this
theorem aux_sym_425 [CharZero Ω] (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) (ge : AuxNs48) {a b : ℕ} {I : Ideal (aux_sym_123 N Ω)} (h : AuxNs6188 n d a b I) :
    ∃ s : Finset (aux_sym_123 N Ω), auxDef_2101 n d a b (Subtype.val : s → _) ∧ aux_decl_279 (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  have e : aux_decl_279 (gen (Subtype.val : s → _)) = I := by
    rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (aux_sym_123 N Ω)) from v]
    exact Ideal.ext fun f => (h.cut f).symm
  obtain ⟨c, γ, k⟩ := h.canonical
  rw [← e, (aux_sym_6682 N Ω _).2.2.2.2.2.1] at k
  have m := fun (L : Type) (_ : Field L) (φ : Ω →+* L) x (o : aux_sym_7508 (gen (Subtype.val : s → _)) φ x) => (k.2 L φ x o.1 o.2).elim fun w q => q.elim fun _ q =>
    ((((gb N Ω s Subtype.val).1 L φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2
  refine ⟨s, ⟨fun j => (u j.2).2, ge N _ Ω s _ (fun L _ φ x o => (m L _ φ x o).1) fun ι κ l => ?_, c, γ, k⟩, e⟩
  obtain ⟨-, p, r⟩ := aux_sym_9431 aux_sym_6682 h
  obtain ⟨j, z⟩ := (aux_sym_6682 N Ω _).2.2.2.2.1 _ (fun L _ φ x o => (m L _ φ x o).2 ι κ) l
  exact e.ge ((p.mem_or_mem (p.mem_of_pow_mem j (e.le ((aux_sym_6682 N Ω _).1 z)))).resolve_left (r l)) l

theorem aux_decl_21 (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) (fb : linearMapIdealAlgHomDef) (ge : AuxNs48) (sh : numberFieldFinrankAlgHomDef_4) (aux_sym_8265 : auxDef_10629) (pb : algHomDef_204) (sz : BirationalCaseInternal.auxDef_4835) : BirationalCaseInternal.AuxNs360 := by
  intro N n d K _ _ S
  classical
  obtain ⟨c, hc⟩ := sz N n d (finrank ℚ K)
  let Ω := AlgebraicClosure K
  obtain ⟨Z, f, aux_sym_5944⟩ := aux_sym_10243 Ω c (Real.exp (c * AuxNs954.aux_decl_449 S))
  let Q := fun (P : Ideal (MvPolynomial (Fin (n + 1)) Ω)) (I : Ideal (aux_sym_123 N K)) => ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (x : Fin N → R) (t : Fin (n + 1) → R),
    auxDef_3164 (I.map (map (algebraMap K Ω))) x ∧ adjoin Ω (Set.range t) = ⊤ ∧ RingHom.ker (aeval t : _ →ₐ[Ω] R) = P
  have F := ((aux_sym_5331 (m := n + 1) c f).biUnion fun χ _ => (Ideal.span {χ}).finite_minimalPrimes_of_isNoetherianRing).image fun P => Classical.epsilon (Q P)
  refine ⟨F.toFinset, fun I g => ?_⟩
  obtain ⟨L, R, _, _, _, _, _, x, t, χ, lc, fx, gt, c0, aux_sym_1771, aux_sym_7769, ht⟩ := hc K rfl S I g
  have aux_sym_5355 : AuxNs6188 n d 0 0 (I.map (map (algebraMap K L))) := up aux_sym_6682 fb ⟨g.2.1, g.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _,
    fun k _ φ y aux_sym_3129 z => (g.1.smooth k φ y aux_sym_3129 z).imp fun w q => ⟨1, q.1, q.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨s, aux_sym_4243, e⟩ := aux_sym_425 aux_sym_6682 gb ge aux_sym_5355
  obtain ⟨R₀, _, _, x₀, g₀, r₀, u₀⟩ := pb N n d L s _ aux_sym_4243 (by rw [alg_hom_eq_lem_33 fb, e]; exact (aux_sym_9431 aux_sym_6682 (up aux_sym_6682 fb aux_sym_5355)).2.1)
  have aux_sym_5889 : auxDef_704 (Subtype.val : s → _) x := ⟨⟨fun z => g₀.1.1 (funext fun l => ((aux_sym_9431 aux_sym_6682 aux_sym_5355).2.2 l ((fx.1 _ 1 (isHomogeneous_X L l)).2 (by simp [z]))).elim),
    fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e)).trans (fx.1 p k h)⟩, fx.2⟩
  obtain ⟨-, -, un, ex⟩ := aux_sym_8265 N d L R s _ x aux_sym_4243.1 aux_sym_5889
  obtain ⟨ε⟩ := un R₀ x₀ g₀
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨⟨R', _, _, j, li⟩, ex⟩ := ex Ω φ.toRingHom
  have aux_sym_423 := (ex R' j (fun a h => (IntermediateField.mem_bot.1 (u₀ _ (h.algHom ε.toAlgHom))).elim fun b q => IntermediateField.mem_bot.2 ⟨b, ε.injective ((ε.commutes b).trans q)⟩) li).1
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have e' : aux_decl_279 (gen (aux_sym_10091 φ.toRingHom (Subtype.val : s → _))) = I.map (map (algebraMap K Ω)) := (alg_hom_eq_lem_33 fb _).trans (by
    rw [e, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).trans (congrArg (map · p) φ.comp_algebraMap)))
  have aux_sym_7835 : ∀ p, aeval (j ∘ t) (map φ.toRingHom p) = j (aeval t p) := RingHom.congr_fun (show (aeval (j ∘ t) : _ →ₐ[Ω] R').toRingHom.comp (map φ.toRingHom) = j.comp (aeval t : _ →ₐ[L] R).toRingHom from
    ringHom_ext (fun a => by simp [li.1]) fun i => by simp)
  have gt' : adjoin Ω (Set.range (j ∘ t)) = ⊤ := top_le_iff.1 (li.2.1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff L t a).1 (gt.ge trivial)
    exact (mem_adjoin_range_iff Ω _ _).2 ⟨map φ.toRingHom p, map φ.toRingHom q, by rw [aux_sym_7835, aux_sym_7835, map_div₀]⟩)))
  have fx' : auxDef_3164 (I.map (map (algebraMap K Ω))) (j ∘ x) := ⟨fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e')).symm.trans (aux_sym_423.1.2 p k h), aux_sym_423.2⟩
  refine ⟨_, F.mem_toFinset.2 ⟨_, Set.mem_biUnion (x := map φ.toRingHom χ) ⟨(Finset.sup_mono (support_map_subset _ _)).trans aux_sym_7769, fun α => ?_⟩
    (mvpoly_lem_11 (j ∘ t) gt' (li.2.2.trans (ε.trdeg_eq.trans r₀)) ((map_ne_zero_iff _ (map_injective _ φ.injective)).2 c0) (by rw [aux_sym_7835, aux_sym_1771, map_zero])), rfl⟩, ?_⟩
  · have q := (sh L (χ.coeff α)).1
    have l := Real.exp_le_exp.2 (ht α)
    rw [coeff_map]
    exact aux_sym_5944 L _ _ lc ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (q.2 ι).trans l⟩
  · obtain ⟨R₁, _, _, x₁, t₁, f₁, g₁, k₁⟩ := Classical.epsilon_spec (p := Q _) ⟨I, R', _, _, _, _, fx', gt', rfl⟩
    obtain ⟨η, w⟩ := aux_sym_369 t₁ _ g₁ gt' k₁
    exact ⟨R', _, _, _, _, fx', aux_sym_8472 f₁ η w⟩
end aux_sym_7646.B.AuxNs6787
