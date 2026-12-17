import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem10

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126.AuxNs112
open CategoryTheory Limits AlgebraicGeometry Polynomial IntermediateField AuxNs409 TopologicalSpace

theorem aux_le_lem_5668 {F K : Type} [Field F] [Field K] [Algebra F K] {u : K} {W : ValuationSubring K}
    (hu : F⟮u⟯ = ⊤) (o : Over F W) (S : Set (ValuationSubring K)) (hS : S.Finite) :
    (∀ V ∈ S, Over F V ∧ ¬ W ≤ V) → ∃ m > 0, ∃ g : K, (∀ V, Over F V → V.valuation g ≤ max 1 (V.valuation u) ^ m) ∧
      W.valuation g = max 1 (W.valuation u) ^ m ∧ ∀ V ∈ S, V.valuation g < max 1 (V.valuation u) ^ m := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _
    rcases le_total (W.valuation u) 1 with h | h
    · exact ⟨1, one_pos, 1, fun V _ => by simp, by simp [max_eq_left h], by simp⟩
    · exact ⟨1, one_pos, u, fun V _ => by simp, by simp [max_eq_right h], by simp⟩
  | @insert V₀ S _ _ ih =>
    intro H
    obtain ⟨m, hm, g, h1, h2, h3⟩ := ih fun V hV => H V (.inr hV)
    obtain ⟨m', -, g', aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_lem_189 hu o (H V₀ (.inl rfl)).1 (H V₀ (.inl rfl)).2
    have pos : ∀ (V : ValuationSubring K) n, 0 < max 1 (V.valuation u) ^ n := fun V n =>
      pow_pos (lt_max_of_lt_left one_pos) n
    refine ⟨m + m', by omega, g * g', fun V v => ?_, ?_, fun V hV => ?_⟩ <;> rw [map_mul, pow_add]
    · exact mul_le_mul' (h1 V v) (aux_sym_5336 V v)
    · rw [h2, aux_sym_5555]
    · have v := (H V hV).1
      rcases hV with rfl | hV
      · exact (mul_le_mul' (h1 V v) le_rfl).trans_lt (mul_lt_mul_of_pos_left ((aux_sym_5336 V v).lt_of_ne aux_sym_3657) (pos _ _))
      · exact (mul_le_mul' le_rfl (aux_sym_5336 V v)).trans_lt (mul_lt_mul_of_pos_right (h3 V hV) (pos _ _))

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem aux_lem_4782 (h : algHomDef_4 p f a) (h' : algHomDef_4 p g b) : algHomDef_4 p (f + g) (a + b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s + t, map_add _ _ _, map_add _ _ _⟩

theorem aux_lem_10141 (h : algHomDef_4 p f a) (h' : algHomDef_4 p g b) : algHomDef_4 p (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem aux_lem_32152 : algHomDef_4 p 1 1 := ⟨1, map_one _, map_one _⟩

theorem aux_eq_lem_5790 (h : algHomDef_4 p f a) (h' : algHomDef_4 p f b) : a = b := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, e, rfl⟩ := h'
  rw [IsFractionRing.injective _ _ e]

theorem aux_sym_1144 (h : algHomDef_4 p f a) : f ∈ aux_sym_5398 (aux_sym_234 p) := h.imp fun _ e => e.1

theorem aux_exists_lem_69 (h : f ∈ aux_sym_5398 (aux_sym_234 p)) : ∃ a, algHomDef_4 p f a := h.elim fun s e => ⟨_, s, e, rfl⟩

theorem aux_lem_5143 (v : AuxNs1781) (h : algHomDef_4 p f a) : a ≠ 0 ↔ AuxNs5534 (aux_sym_234 p) f := by
  obtain ⟨φ, h1, h2⟩ := (v X L p).1
  obtain ⟨e, rfl⟩ := (h1 f a).1 h
  exact h2 _

theorem aux_sym_6306 {U : X.Opens} {y : X} (h : y ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes y).mem_open U.2 h

theorem aux_eq_lem_244 (v : AuxNs1781) (s : auxDef_11446) {p' : Spec (.of L) ⟶ X} (e : aux_sym_234 p = aux_sym_234 p')
    (h : ∀ f z, algHomDef_4 p f z → algHomDef_4 p' f z) : p = p' := by
  obtain ⟨V, hV, m, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (aux_sym_234 p))
  obtain ⟨φ, hφ⟩ := ((s X V L).1 p).1 m
  have k : ∀ g, schemeDef_249 p g (φ g) := fun g => ((hφ g).1 _).2 rfl
  exact ((s X V L).2 hV φ).unique k fun g => ((v X L p').2.1 V (aux_sym_6306 m) g _ (e ▸ m)).1
    (h _ _ (((v X L p).2.1 V (aux_sym_6306 m) g _ m).2 (k g)))

end

variable {F : Type} [Field F] {C : AuxNs2369 F}

structure AuxNs934 (W : C.X → ValuationSubring C.field) : Prop where
  mem : ∀ x f, f ∈ aux_sym_5398 x ↔ f ∈ W x
  base : ∀ x, Over F (W x)
  inj : Function.Injective W
  aux_sym_1139 : ∀ V, Over F V → ∃ x, W x = V
  closed : ∀ x, x ≠ genericPoint C.X → IsClosed {x} ∧ ∀ y, W y ≤ W x → y = x
  const : ∀ f, (∀ V : ValuationSubring C.field, Over F V → f ∈ V) ↔ ∃ c, algebraMap F C.field c = f
  centre : ∀ x y : C.AuxStruct13, x.aux_decl_415 = y.aux_decl_415 → x = y
  point : ∀ V ∈ aux_sym_7738 F C.field, ∃ x : C.AuxStruct13, W x.aux_decl_415 = V

theorem aux_decl_41 [PerfectField F] (b : AuxStruct43) (C : AuxNs2369 F) : ∃ W, AuxNs934 (C := C) W := by
  obtain ⟨h, e, he⟩ := b.aux_sym_9771 F C
  obtain ⟨-, p, -, q⟩ := b.aux_sym_9854 F C.field h
  obtain ⟨r, hr⟩ := b.aux_sym_10606 F C
  have inj : Function.Injective fun x => (e x).1 := fun x y h => e.injective (Subtype.ext h)
  have top : (e (genericPoint C.X)).1 = ⊤ := by_contra fun h => ((he _).2 h).2 rfl
  refine ⟨fun x => (e x).1, fun x f => by rw [← (he x).1]; rfl, fun x => (e x).2, inj,
    fun V v => ⟨e.symm ⟨V, v⟩, by simp⟩, fun x hx => ?_, fun f => ⟨fun h => b.aux_sym_1334 F C f ((p f).1 h), ?_⟩,
    fun x y h => r.injective (Subtype.ext (ValuationSubring.toSubring_injective (by rw [hr, hr, h]))),
    fun V v => ⟨r.symm ⟨V, v⟩, ValuationSubring.toSubring_injective (by rw [(he _).1, ← hr]; simp)⟩⟩
  · have n : (e x).1 ≠ ⊤ := fun h => hx (inj (h.trans top.symm))
    refine ⟨((he x).2 n).1, fun y hy => inj ?_⟩
    have n' : (e y).1 ≠ ⊤ := fun h => n (top_le_iff.1 (h ▸ hy))
    exact (hy.eq_or_lt).resolve_right fun h => n (((q _ (e y).2).1 n').2.2 _ h)
  · rintro ⟨c, rfl⟩ V v
    exact v c

variable {W : C.X → ValuationSubring C.field} (w : AuxNs934 W) {u : C.field}
include w

theorem AuxNs934.aux_sym_303 (x f) : AuxNs5534 x f ↔ (W x).valuation f = 1 := by rw [aux_iff_lem_231, AuxNs5534, w.mem, w.mem]

theorem AuxNs934.aux_sym_117 {x f} (h : f ∈ aux_sym_5398 x) : (W x).valuation f < 1 ↔ ¬ AuxNs5534 x f := by
  rw [w.aux_sym_303, lt_iff_le_and_ne, and_iff_right (((W x).valuation_le_one_iff _).2 ((w.mem _ _).1 h))]

theorem AuxNs934.aux_sym_256 (v : AuxNs1781) {L : Type} [Field L] {p : Spec (.of L) ⟶ C.X} {f}
    (h : (W (aux_sym_234 p)).valuation f < 1) : algHomDef_4 p f 0 := by
  obtain ⟨a, ha⟩ := aux_exists_lem_69 ((w.mem _ _).2 (aux_mem_lem_1699 h))
  rwa [not_not.1 (mt (aux_lem_5143 v ha).1 ((w.aux_sym_117 (aux_sym_1144 ha)).1 h))] at ha

theorem AuxNs934.aux_lem_200 {O : C.X.Opens} {y} (h : y ∈ O) : ((O : Set C.X)ᶜ).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : IsNoetherian C.X := {}
  obtain ⟨S, h1, h2, h3, e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible O.2.isClosed_compl
  have e' : (O : Set C.X)ᶜ = ⋃₀ S := e
  refine e' ▸ h1.sUnion fun t ht => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (h3 t ht) (h2 t ht)
  have n : x ≠ genericPoint C.X := by
    rintro rfl
    exact (e'.ge ⟨t, ht, hx.mem⟩) (aux_sym_6306 h)
  rw [← hx.def, (w.closed x n).1.closure_eq]
  exact Set.finite_singleton x

theorem AuxNs934.aux_sym_7363 (hu : F⟮u⟯ = ⊤) {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) : schemeDef_130 C.hom c := by
  intro O y hy
  obtain ⟨m, hm, g, h1, h2, h3⟩ := aux_le_lem_5668 hu (w.base y) _ ((w.aux_lem_200 hy).image W) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨w.base z, fun h => hz ((w.closed z (by rintro rfl; exact hz (aux_sym_6306 hy))).2 y h ▸ hy)⟩)
  have pos : ∀ z, 0 < max 1 ((W z).valuation u) ^ m := fun z => pow_pos (lt_max_of_lt_left one_pos) m
  have e : ∀ z, (W z).valuation (η ^ m * g / c z ^ m) = (W z).valuation g / max 1 ((W z).valuation u) ^ m := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hc, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (by simpa using h0))]
  refine ⟨m, hm, ⊤, η ^ m * g, trivial, by rw [w.aux_sym_303, e, h2, div_self (pos y).ne'], fun z _ => ⟨?_, fun h => ?_⟩⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff, e]
    exact div_le_one_of_le₀ (h1 _ (w.base z)) zero_le
  · rw [w.aux_sym_303, e, div_eq_one_iff_eq (pos z).ne'] at h
    exact by_contra fun n => (h3 _ ⟨z, n, rfl⟩).ne h

omit w in
theorem aux_lem_14270 (x : C.AuxStruct13) : IsClosedImmersion x.1 ∧ IsClosed {x.aux_decl_415} := by
  have : IsClosedImmersion (x.1 ≫ C.hom) := by rw [x.2]; infer_instance
  have : IsClosedImmersion x.1 := .of_comp _ C.hom
  exact ⟨this, (Set.image_singleton (f := x.1)).subst
    (x.1.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := IsLocalRing.closedPoint F)))⟩

theorem AuxNs934.aux_decl_265 {n : ℕ} (y : Fin n → C.AuxStruct13) (hy : Function.Injective y) : ∃ (Z : Scheme.{0}) (z : Z ⟶ C.X),
    IsClosedImmersion z ∧ Etale (z ≫ C.hom) ∧ IsReduced Z ∧ Set.range z = Set.range fun j => (y j).aux_decl_415 := by
  let g : Fin n → Scheme.{0} := fun _ => Spec (.of F)
  let z : ∐ g ⟶ C.X := Sigma.desc fun j => (y j).1
  have cl := fun j => (aux_lem_14270 (y j)).1
  have aux_sym_2072 : ∀ j, z (Sigma.ι g j (IsLocalRing.closedPoint F)) = (y j).aux_decl_415 := fun j =>
    congrArg (fun q : Spec (.of F) ⟶ C.X => q (IsLocalRing.closedPoint F)) (Sigma.ι_comp_desc (fun j => (y j).1) j)
  have all : ∀ s, ∃ j, s = Sigma.ι g j (IsLocalRing.closedPoint F) := fun s => by
    obtain ⟨j, x, rfl⟩ := (sigmaOpenCover g).exists_eq s
    exact ⟨j, congrArg (Sigma.ι g j) (Subsingleton.elim (α := PrimeSpectrum F) _ _)⟩
  have hs : SurjectiveOnStalks z := IsZariskiLocalAtSource.sigmaDesc fun j => inferInstance
  refine ⟨_, z, ⟨.of_continuous_injective_isClosedMap z.continuous (fun s t h => ?_) fun T _ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := all s
    obtain ⟨k, rfl⟩ := all t
    rw [aux_sym_2072, aux_sym_2072] at h
    rw [hy (w.centre _ _ h)]
  · have : z '' T = ⋃ j ∈ {j | Sigma.ι g j (IsLocalRing.closedPoint F) ∈ T}, {(y j).aux_decl_415} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      refine ⟨?_, fun ⟨j, h, e⟩ => ⟨_, h, (aux_sym_2072 j).trans e.symm⟩⟩
      rintro ⟨s, h, rfl⟩
      obtain ⟨j, rfl⟩ := all s
      exact ⟨j, h, aux_sym_2072 j⟩
    exact this ▸ (Set.toFinite _).isClosed_biUnion fun j _ => (aux_lem_14270 (y j)).2
  · have : z ≫ C.hom = Limits.Sigma.desc (f := g) fun _ => 𝟙 (Spec (.of F)) := Sigma.hom_ext _ _ fun j => by
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, (y j).2]
    have _ : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    rw [this]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun j => inferInstanceAs (Etale (𝟙 (Spec (.of F))))
  · exact @IsReduced.of_openCover _ (sigmaOpenCover g) fun _ => inferInstanceAs (IsReduced (Spec (.of F)))
  · refine Set.ext fun x => ⟨?_, fun ⟨j, e⟩ => ⟨_, (aux_sym_2072 j).trans e⟩⟩
    rintro ⟨s, rfl⟩
    obtain ⟨j, rfl⟩ := all s
    exact ⟨j, (aux_sym_2072 j).symm⟩

omit w in
theorem aux_sym_4716 (l : schemeDef_69) (s : auxDef_208) {Z : Scheme.{0}} [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (f : C.field) (aux_sym_1305 : f ≠ 0) (O : C.X.Opens) (y) (hy : y ∈ O) (h : ∀ x ∈ O, f ∈ aux_sym_5398 x ∧
      (x ∈ Set.range z → ¬ AuxNs5534 x f) ∧ ∀ b ∈ aux_sym_5398 x, (x ∈ Set.range z → ¬ AuxNs5534 x b) → b / f ∈ aux_sym_5398 x) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧ U.1 ≤ O ∧
      z.ker.ideal U = Ideal.span {a} ∧ C.X.presheaf.germ U.1 _ h a = f := by
  obtain ⟨U, hU, m, le⟩ := exists_isAffineOpen_mem_and_subset hy
  have g := aux_sym_6306 m
  have S := (s F C.X C.hom U g).2.1
  obtain ⟨_, a, ha⟩ := (S f).2 fun x hx => (h x (le hx)).1
  have K : ∀ b : Γ(C.X, U), b ∈ z.ker.ideal ⟨U, hU⟩ ↔
      ∀ x ∈ U, x ∈ Set.range z → ¬ AuxNs5534 x (C.X.presheaf.germ U _ g b) := fun b => by
    rw [z.ker_apply, RingHom.mem_ker]
    refine (basicOpen_eq_bot_iff _).symm.trans ?_
    rw [← Scheme.preimage_basicOpen, eq_bot_iff]
    refine ⟨?_, fun H t ht => H _ (C.X.basicOpen_le b ht) ⟨t, rfl⟩
      (((l C.X).2.2 U g b _ (C.X.basicOpen_le b ht)).2.2 ht)⟩
    rintro H _ hx ⟨t, rfl⟩ e
    exact H (((l C.X).2.2 U g b _ hx).2.1 e)
  refine ⟨⟨U, hU⟩, g, a, m, le, le_antisymm (fun b hb => ?_) ?_, ha⟩
  · obtain ⟨_, c, hc⟩ := (S (C.X.presheaf.germ U _ g b / f)).2 fun x hx =>
      (h x (le hx)).2.2 _ ((l C.X).2.2 U g b x hx).1 ((K b).1 hb x hx)
    refine Ideal.mem_span_singleton'.2 ⟨c, germ_injective_of_isIntegral C.X _ g ?_⟩
    rw [map_mul, hc, ha]
    exact div_mul_cancel₀ (G₀ := C.field) _ aux_sym_1305
  · rw [Ideal.span_singleton_le_iff_mem, K, ha]
    exact fun x hx => (h x (le hx)).2.1

section
variable (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : AuxNs1781) {L : Type} [Field L]
  {p : Spec (.of L) ⟶ C.X} {a : L}
include hF v

theorem AuxNs934.aux_decl_80 (h : algHomDef_4 p u a) (σ : F →+* L) (q : F[X]) : algHomDef_4 p (aeval u q) (q.eval₂ σ a) := by
  obtain ⟨φ, h1, -⟩ := (v C.X L p).1
  have c : ∀ x, algHomDef_4 p (algebraMap F C.field x) (σ x) := fun x => (h1 _ _).2 ⟨(w.mem _ _).2 (w.base _ x),
    DFunLike.congr_fun ((hF L).elim (φ.comp ((algebraMap F C.field).codRestrict _
      fun x => (w.mem _ _).2 (w.base _ x))) σ) x⟩
  induction q using Polynomial.induction_on with
  | C x => simpa using c x
  | add p q hp hq => simpa [eval₂_add] using aux_lem_4782 hp hq
  | monomial n x H => simpa [pow_succ, mul_assoc] using aux_lem_10141 H h

theorem AuxNs934.aux_decl_310 (hu : F⟮u⟯ = ⊤) (h : algHomDef_4 p u a) (σ : F →+* L) {f z} (hf : algHomDef_4 p f z) : ∃ r q : F[X],
    q.eval₂ σ a ≠ 0 ∧ f * aeval u q = aeval u r ∧ z * q.eval₂ σ a = r.eval₂ σ a := by
  obtain ⟨r, q, hq, e⟩ := aux_sym_4111 hu (w.base _) ((w.mem _ _).1 (aux_sym_1144 h)) ((w.mem _ _).1 (aux_sym_1144 hf))
  rw [eq_div_iff (aux_iff_lem_231.1 hq).1] at e
  exact ⟨r, q, (aux_lem_5143 v (w.aux_decl_80 hF v h σ q)).2 ((w.aux_sym_303 _ _).2 hq), e,
    aux_eq_lem_5790 (e ▸ aux_lem_10141 hf (w.aux_decl_80 hF v h σ q)) (w.aux_decl_80 hF v h σ r)⟩

theorem AuxNs934.ext (s : auxDef_11446) (hu : F⟮u⟯ = ⊤) {p' : Spec (.of L) ⟶ C.X} (h : algHomDef_4 p u a) (h' : algHomDef_4 p' u a) :
    p = p' := by
  let σ : F →+* L := (Spec.preimage (p ≫ C.hom)).hom
  have le : ∀ {p p' : Spec (.of L) ⟶ C.X}, algHomDef_4 p u a → algHomDef_4 p' u a → W (aux_sym_234 p) ≤ W (aux_sym_234 p') := fun h h' =>
    aux_sym_8340 hu (w.base _) (w.base _) ((w.mem _ _).1 (aux_sym_1144 h)) ((w.mem _ _).1 (aux_sym_1144 h')) fun q e =>
      (w.aux_sym_303 _ _).1 ((aux_lem_5143 v (w.aux_decl_80 hF v h' σ q)).1 ((aux_lem_5143 v (w.aux_decl_80 hF v h σ q)).2 ((w.aux_sym_303 _ _).2 e)))
  have e := w.inj (le_antisymm (le h h') (le h' h))
  refine aux_eq_lem_244 v s e fun f z hf => ?_
  obtain ⟨z', hz⟩ := aux_exists_lem_69 (p := p') (e ▸ aux_sym_1144 hf)
  obtain ⟨r, q, n, e1, e2⟩ := w.aux_decl_310 hF v hu h σ hf
  have aux_sym_7858 := aux_eq_lem_5790 (e1 ▸ aux_lem_10141 hz (w.aux_decl_80 hF v h' σ q)) (w.aux_decl_80 hF v h' σ r)
  rwa [mul_right_cancel₀ n (e2.trans aux_sym_7858.symm)]

end

end aux_sym_5167.AuxNs2369.aux_sym_126.AuxNs112
