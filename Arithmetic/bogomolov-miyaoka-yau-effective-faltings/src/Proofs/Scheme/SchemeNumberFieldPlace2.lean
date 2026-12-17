import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation26
import Proofs.NumberField.NumberFieldPlaceLaurent
import Proofs.NumberField.NumberFieldPolyFinrank7
import Proofs.NumberField.NumberFieldPlaceLaurentMem
import Proofs.NumberField.NumberFieldPolyLaurent
import Proofs.General.AuxDefs38

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 aux_sym_7962.Field aux_sym_7962.AuxNs1254 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : aux_sym_8946) (U : AuxStruct211) {g n r : ℕ} {ε a b B : ℝ}

abbrev aux_sym_5528 (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem aux_lem_7525 (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', aux_sym_5528 S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem aux_lem_23262 (S : Finset (FinitePlace F)) : bound (aux_sym_5528 S) (1 + ε) (1 + ε) B =
    (1 + ε) * (primeSum_2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← place_ideal_mem_of_finset_lem, mul_add (1 + ε)]

include T

theorem iff_of_place_finset_lem_2 {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ aux_sym_5528 S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.aux_sym_1532 F w.maximalIdeal c).symm

include U

theorem aux_lem_5 {C : AuxNs2369 F} {x : C.AuxStruct13} {j : C.field →ₐ[F] F⸨X⸩} (hx : laurentAlgHomDef_15 x j) (pos : 0 < C.aux_sym_2928)
    {S : Finset (FinitePlace F)} (good : C.finsetDef_191 (aux_sym_5528 S)) :
    IsPointedCurve2 C.aux_sym_2928 (regularOff_2 j) ∧ ∀ w ∉ S, AuxNs919 C.aux_sym_2928 (regularOff_2 j) w.1 :=
  ⟨(U.aux_sym_3696 F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (iff_of_place_finset_lem_2 T S fun w O hO => (U.aux_sym_10733 F C x w O hO).2 j pos hx).1 good⟩

theorem aux_lem_10672 (pos : 0 < g) (h : PointHeightAt2 g r ε B) : numberFieldFinrankDef_30 g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := aux_lem_7525 S
  exact aux_lem_23262 S ▸ h F hr _ S (aux_lem_5 T U hx pos good).1 (aux_lem_5 T U hx pos good).2

theorem aux_lem_6911 (pos : 0 < g) (h : numberFieldPlaceLaurentDef_3 g r a b B) : numberFieldLaurentFinrankDef_4 g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := aux_lem_7525 S
  exact place_ideal_mem_of_finset_lem S ▸ h F E hr _ S (aux_lem_5 T U hx pos good).1 (aux_lem_5 T U hx pos good).2 m hm

omit U in
theorem aux_lem_426 {C : AuxNs2369 F} {x : C.AuxStruct13} {j : C.field →ₐ[F] F⸨X⸩} (hx : laurentAlgHomDef_15 x j) (c : regularOff_2 j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.aux_sym_4408 F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem aux_decl_323 {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : laurentAlgHomDef_15 P.x j) {I : Ideal (regularOff_2 j)}
    (hI : P.laurentIdealAlgHomDef j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff_2 j ⧸ I) = P.aux_sym_327 := by
  obtain ⟨-, I', hI', h⟩ := U.aux_sym_3696 F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (aux_lem_426 T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem aux_lem_10086 (pos : 0 < g) (h : DivisorHeightAt2 g n r ε B) : numberFieldFinrankDef_27 g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := aux_lem_7525 S
  obtain ⟨ne, aux_sym_6549, deg⟩ := aux_decl_323 T U hx hI
  exact aux_lem_23262 S ▸ h F hr _ I S (U.aux_sym_3696 F P j hx).1 ne aux_sym_6549 deg
    ((iff_of_place_finset_lem_2 T S fun w O hO => (U.aux_sym_952 F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem aux_iff_lem_504 {C : AuxNs2369 F} {y : C.X} {f : C.field} {c : F} (h : AuxNs4283 y (f - algebraMap F _ c)) :
    AuxNs4283 y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem aux_lem_16563 (pos : 0 < g) (h : numberFieldPlaceLaurentDef_9 g n r ε B) : numberFieldFinrankAlgHomDef_2 g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := aux_lem_7525 S
  obtain ⟨aux_sym_5632, I, hI, -⟩ := U.aux_sym_3696 F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := aux_lem_426 T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, aux_iff_lem_504 (val _ f c hf)]
  exact aux_lem_23262 S ▸ h F E hr _ χ S aux_sym_5632 inj' ((iff_of_place_finset_lem_2 T S fun w O hO =>
    ((U.aux_sym_952 F P w O hO).1 j I pos hx hI).trans (U.aux_sym_10226 F _ n _ χ I w inj' mem)).1 good)

theorem aux_lem_20553 (aux_sym_8186 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (h0 : 0 ≤ ε) (h : numberFieldPolyFinrankDef_30 n r ε B) :
    numberFieldPolyFinrankDef_21 n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := aux_lem_7525 S
  have sep := (((U.aux_sym_5083 F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (iff_of_place_finset_lem_2 T S fun w O hO => (U.aux_sym_952 F P w O hO).2 u f hu).1 good
  have le := (aux_sym_8186.1 F {w | ¬ AuxNs6688 f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (aux_lem_23262 S ▸ ?_)
  gcongr

theorem number_field_finrank_le_of_poly_lem (h : numberFieldPolyFinrankDef_21 n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ AuxNs6688 f w}.Finite) :
    diffHeight_2 α / finrank F E ≤ a * primeSum_2 {w | ¬ AuxNs6688 f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.aux_sym_5083 F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((iff_of_place_finset_lem_2 T fin.toFinset fun w O hO => (U.aux_sym_952 F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← place_ideal_mem_of_finset_lem, Set.Finite.coe_toFinset] at this

omit T U in
theorem aux_decl_408 {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem aux_lem_1202 (aux_sym_8186 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (h₁ : aux_sym_7962.AuxNs4397) (h₂ : AuxNs2458) : auxDef_11699 := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, aux_sym_7269, le⟩ := H _
    have := number_field_finrank_le_of_poly_lem T U h (by simp) inj hf fin
    exact aux_sym_7269.not_gt (aux_decl_408 (B₁ := B) hc (aux_sym_8186.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, aux_sym_7269, small, le⟩ := H _
    have := number_field_finrank_le_of_poly_lem T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine aux_sym_7269.not_gt (aux_decl_408 (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(aux_sym_8186.1 F {w | ¬ AuxNs6688 f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem aux_lem_11365 (back : AuxNs1082.auxDef_14264) (aux_sym_6434 : numberFieldPlaceLaurentDef_6) (h : aux_sym_7962.AuxNs5070) : numberFieldDef_12 := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, aux_sym_5632, -, -, ⟨ne, aux_sym_6549, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.aux_decl_16 back pos aux_sym_5632
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.aux_sym_1868 F C x j I hx ne aux_sym_6549
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (aux_decl_323 T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.aux_sym_4408 F P.C).1 P.x
    obtain ⟨aux_sym_5632, I, hI, ne, aux_sym_6549, -⟩ := U.aux_sym_3696 F P j hx
    exact ⟨_, (iff_of_place_finset_lem_2 T ((aux_sym_6434 F _ _ pos aux_sym_5632).2 I ne aux_sym_6549).toFinset fun w O hO =>
      (U.aux_sym_952 F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end aux_sym_5167.AuxNs2369
