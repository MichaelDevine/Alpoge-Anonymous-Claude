import Proofs.Scheme.MeasureSchemeNumberFieldBijective

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal TensorProduct

structure AuxNs2194 : Prop extends AuxStruct41 where
  fld_1429 : numberFieldDerivationDef_2
  fld_676 : finrankAlgHomDef_3
  fld_1229 : finrankSubmoduleAlgHomDef_4
  fld_2364 : derivationDef_138
  lattice : AuxNs460
  index : AuxNs73
  wedge : auxDef_69
  gauge : AuxStruct2
  fld_300 : matrixDetRingHomDef_3
  points : AuxNs4750
  fld_505 : numberFieldFinrankDef_11
  aux_sym_5091 : submoduleDef_79

namespace AuxNs3242
section
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] {C : AuxNs2369 E}
  {C' : AuxNs2369 L} {p : C'.X ⟶ C.X} {d : Derivation E C.field C.field} {t : C.field}

theorem aux_lem_20466 (k : AuxStruct41) (hp : schemeAlgHomDef p) (ht : Transcendental E t) (hd : ∀ u, D E _ u = d u • D E _ t) :
    ∃ (_ : Algebra C.field C'.field) (_ : Algebra E C'.field) (_ : IsScalarTower E C.field C'.field)
      (_ : IsScalarTower E L C'.field) (d' : Derivation L C'.field C'.field),
      IntermediateField.adjoin L (Set.range (algebraMap C.field C'.field)) = ⊤ ∧
      (∀ a, d' (algebraMap C.field C'.field a) = algebraMap C.field C'.field (d a)) ∧
      (∀ u, D L _ u = d' u • D L _ (algebraMap C.field C'.field t)) ∧ d' (algebraMap C.field C'.field t) = 1 ∧
        Transcendental L (algebraMap C.field C'.field t) := by
  obtain ⟨i, hi1, aux_sym_3241, -⟩ := k.fld_113 E L C C' p hp
  let a1 : Algebra C.field C'.field := i.toAlgebra
  let a2 : Algebra E C'.field := ((algebraMap L C'.field).comp (algebraMap E L)).toAlgebra
  have a3 : IsScalarTower E C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have aux_sym_6438 : IsScalarTower E L C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have h := ((k.fld_39 E C.field L C'.field (k.aux_sym_4681 E C).1 inferInstance aux_sym_3241).2.2 t ht).1
  obtain ⟨d', h1, h2, -⟩ := Scheme.AuxNs2892 k.toAuxStruct70 L C' _ h
  refine ⟨a1, a2, a3, aux_sym_6438, d', aux_sym_3241, fun a => ?_, h2, h1, h⟩
  let δ : Derivation E C.field C'.field := (d'.restrictScalars E).compAlgebraMap C.field
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  exact key.trans (by rw [show δ t = 1 from h1, Algebra.smul_def, mul_one])

theorem aux_decl_44 (k : AuxNs2194) (hp : schemeAlgHomDef p) {m : ℕ} (hm : 0 < m) {h : ℝ} (hV : auxDef_6386 C' m (finrank E L * h)) :
    auxDef_6386 C m h := by
  obtain ⟨t, ht, -⟩ := (k.aux_sym_4681 E C).1.1
  obtain ⟨d, d1, d2, -⟩ := Scheme.AuxNs2892 k.toAuxStruct70 E C t ht
  obtain ⟨_, _, _, _, d', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := aux_lem_20466 k.toAuxStruct41 hp ht d2
  exact (k.fld_1429 E C d t m h ht d1 d2 hm).2 (k.fld_676 E _ (k.aux_sym_4681 E C).1 d t m ht d1 d2 hm L _ d' e1 e2 aux_sym_7858 h
    ((k.fld_1429 L C' d' _ m _ aux_sym_6595 aux_sym_755 aux_sym_7858 hm).1 hV))

end

section
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  {C : AuxNs2369 F} {C' : AuxNs2369 E} {C'' : AuxNs2369 L}

theorem aux_eq_lem_10155 : spec (algebraMap E L) ≫ spec (algebraMap F E) = spec (algebraMap F L) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem comp {p : C'.X ⟶ C.X} {q : C''.X ⟶ C'.X} (hp : schemeAlgHomDef p) (hq : schemeAlgHomDef q) : 
    schemeAlgHomDef (q ≫ p) := by
  have h := IsPullback.paste_horiz hq hp
  rwa [aux_eq_lem_10155] at h

theorem aux_sym_37 {p : C'.X ⟶ C.X} {r : C''.X ⟶ C.X} (hp : schemeAlgHomDef p) (hr : schemeAlgHomDef r) :
    ∃ q : C''.X ⟶ C'.X, schemeAlgHomDef q :=
  ⟨_, IsPullback.of_right' (h₂₁ := spec (algebraMap E L)) (by rwa [aux_eq_lem_10155]) hp⟩

end

theorem aux_decl_428 (F E L : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra E M) (_ : Algebra L M)
      (_ : Algebra F M), IsScalarTower F E M ∧ IsScalarTower F L M := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (E ⊗[F] L)
  let _ := Ideal.Quotient.field I
  let a : Algebra L (E ⊗[F] L ⧸ I) :=
    ((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
  have : Module.Finite E (E ⊗[F] L ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ E I).toLinearMap (Ideal.Quotient.mkₐ_surjective E I)
  exact ⟨E ⊗[F] L ⧸ I, inferInstance, NumberField.of_module_finite E _, inferInstance, a, inferInstance, inferInstance,
    .of_algebraMap_eq fun x => (((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).commutes x).symm⟩

theorem aux_sym_196 (E : Type) [Field E] [NumberField E] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
    (i : L), i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure E) two_pos
  have : FiniteDimensional E (IntermediateField.adjoin E {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  exact ⟨IntermediateField.adjoin E {i}, inferInstance, NumberField.of_module_finite E _, inferInstance,
    IntermediateField.AdjoinSimple.gen E i, Subtype.ext hi⟩

theorem aux_eq_lem_6499 (k : AuxNs2194) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {C : AuxNs2369 F} {C' : AuxNs2369 E} {p : C'.X ⟶ C.X} (hp : schemeAlgHomDef p)
    {d : Derivation E C'.field C'.field} {t : C'.field} {m n : ℕ} {M : Submodule (𝓞 E) C'.field} {s : Fin n → C'.field}
    (ht : Transcendental E t) (d1 : d t = 1) (d2 : ∀ u, D E _ u = d u • D E _ t) (hm : 0 < m) (hA : auxDef_11317 d)
    (hM : (M : Set C'.field) = aux_decl_422 d m) (hs : AuxNs146 d m s) (hs' : ∀ j, s j ∈ M) :
    aux_sym_327 C m = auxDef_13243 M m s t / finrank F E := by
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  refine IsLeast.csInf_eq ⟨fun L _ _ _ aux_sym_5538 aux_sym_1102 hL => ?_, fun h hh => ?_⟩
  · obtain ⟨N, _, _, _, _, _, _, _⟩ := aux_decl_428 F E L
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.aux_sym_9413 E N C'
    obtain ⟨r, hr⟩ := aux_sym_37 hL (comp hp hq)
    obtain ⟨_, _, _, _, d', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := aux_lem_20466 k.toAuxStruct41 hq ht d2
    refine aux_decl_44 k hr hm ((k.fld_1429 N C'' d' _ m _ aux_sym_6595 aux_sym_755 aux_sym_7858 hm).2 ?_)
    convert (k.fld_1229 E _ (k.aux_sym_4681 E C').1 d t m ht d1 d2 hm N _ d' e1 e2 aux_sym_7858 hA M n s hM hs hs').1 using 1
    have h1 : (finrank F L : ℝ) * finrank L N = finrank F E * finrank E N := by
      exact_mod_cast (finrank_mul_finrank F L N).trans (finrank_mul_finrank F E N).symm
    rw [← mul_assoc, mul_comm (finrank L N : ℝ), h1]
    field_simp
  · obtain ⟨N, _, _, _, hi⟩ := aux_sym_196 E
    let _ : Algebra F N := ((algebraMap E N).comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.aux_sym_9413 E N C'
    obtain ⟨_, _, _, _, d', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := aux_lem_20466 k.toAuxStruct41 hq ht d2
    have h1 := (k.fld_1229 E _ (k.aux_sym_4681 E C').1 d t m ht d1 d2 hm N _ d' e1 e2 aux_sym_7858 hA M n s hM hs hs').2 hi _
      ((k.fld_1429 N C'' d' _ m _ aux_sym_6595 aux_sym_755 aux_sym_7858 hm).1 (hh N C'' _ (comp hp hq)))
    rw [← finrank_mul_finrank F E N, Nat.cast_mul, mul_comm (finrank F E : ℝ), mul_assoc] at h1
    exact (div_le_iff₀' pos).2 (le_of_mul_le_mul_left h1 (Nat.cast_pos.2 finrank_pos))

variable {E : Type} [Field E] [NumberField E] {C : AuxNs2369 E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {m : ℕ}

theorem derivation_submodule_iff_lem (k : AuxNs2194) (hf : AuxNs6188 C f i) (hm : 0 < m) {t : C.field} (ht : Transcendental E t) :
    ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field) (e : M ≃ₗ[𝓞 E] auxDef_6 C f i m), d t = 1 ∧
      (∀ u, D E _ u = d u • D E _ t) ∧ auxDef_11317 d ∧ (M : Set C.field) = aux_decl_422 d m ∧ M.FG ∧
      (∀ φ, aux_sym_8954 d m φ ↔ φ ∈ Submodule.span E (M : Set C.field)) ∧ ∀ φ, (e φ).1 = φ.1 • aux_decl_196 E m (D E _ t) := by
  obtain ⟨d, d1, d2, -⟩ := Scheme.AuxNs2892 k.toAuxStruct70 E C t ht
  obtain ⟨hA, hH⟩ := k.fld_2364 E C 𝒳 f i m hf hm d t ht d1 d2
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946⟩ := k.lattice E _ (k.aux_sym_4681 E C).1 d t m ht d1 d2 hm hA
  let g : C.field ≃ₗ[𝓞 E] ⨂[C.field]^m Ω[C.field⁄E] := (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton C.field _ (aux_decl_196 E m (D E _ t))) (AuxNs1481.aux_lem_472 C k.toAuxStruct41 ht m)).restrictScalars _
  refine ⟨d, M, g.ofSubmodules M _ ?_, d1, d2, hA, m1, aux_sym_1112, aux_sym_9946, fun _ => rfl⟩
  ext ω
  obtain ⟨φ, rfl⟩ := g.surjective ω
  rw [Submodule.mem_map_equiv, g.symm_apply_apply, ← SetLike.mem_coe, m1]
  exact (hH φ).symm

theorem aux_eq_lem_13513 {R V N : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {M : Submodule R V} (e : M ≃ₗ[R] N) {n : ℕ} (s : Fin n → M) :
    index M (fun j => (s j).1) = Nat.card (N ⧸ Submodule.span R (.range fun j => e (s j))) := by
  have h : (Submodule.span R (.range fun j => (s j).1)).submoduleOf M = Submodule.span R (.range s) := by
    rw [Submodule.submoduleOf, show (fun j => (s j).1) = M.subtype ∘ s from rfl, Set.range_comp, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective M.injective_subtype]
  refine Eq.trans (b := Nat.card (M ⧸ (Submodule.span R (.range fun j => (s j).1)).submoduleOf M)) rfl ?_
  rw [h]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_span, ← Set.range_comp]; rfl)).toEquiv

theorem aux_sym_288 (k : AuxNs2194) (hf : AuxNs6188 C f i) (hm : 0 < m) {n : ℕ} {ξ : Fin n → auxDef_6 C f i m} {s : Fin n → C.field}
    {t : C.field} (h : AuxNs564 C f i m ξ s t) : ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field),
      d t = 1 ∧ (∀ u, D E _ u = d u • D E _ t) ∧ auxDef_11317 d ∧ (M : Set C.field) = aux_decl_422 d m ∧ AuxNs146 d m s ∧
      (∀ j, s j ∈ M) ∧ index M s ≠ 0 ∧ submoduleCardDef_3 (𝓞 E) ξ = index M s ∧
        index M s = Nat.card (auxDef_6 C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) := by
  obtain ⟨d, M, e, d1, d2, hA, m1, aux_sym_1112, aux_sym_9946, he⟩ := derivation_submodule_iff_lem k hf hm h.coordinate
  obtain ⟨r, rfl⟩ : ∃ r : Fin n → M, ξ = fun j => e (r j) := ⟨fun j => e.symm (ξ j), by simp⟩
  obtain rfl : s = fun j => (r j).1 := funext fun j =>
    (AuxNs1481.aux_lem_472 C k.toAuxStruct41 h.coordinate m).1 ((h.eq j).symm.trans (he _))
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 aux_sym_1112
  have : Module.Finite (𝓞 E) (auxDef_6 C f i m) := .equiv e
  have : IsTorsionFree (𝓞 E) (auxDef_6 C f i m) := e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)
  have r1 : LinearIndependent (𝓞 E) r := LinearIndependent.of_comp e.toLinearMap h.independent
  have r2 : LinearIndependent E fun j => (r j).1 :=
    (LinearIndependent.iff_fractionRing (𝓞 E) E).1 (r1.map' M.subtype M.ker_subtype)
  have aux_sym_1252 : (M : Set C.field) ⊆ Submodule.span E (.range fun j => (r j).1) := fun φ hφ => by_contra fun hn => by
    have h1 := (LinearIndependent.iff_fractionRing (𝓞 E) E).2 (linearIndependent_finCons.2 ⟨r2, hn⟩)
    have h2 : LinearIndependent (𝓞 E) (Fin.cons ⟨φ, hφ⟩ r : Fin (n + 1) → M) :=
      .of_comp M.subtype (by rwa [Fin.comp_cons])
    simpa [e.finrank_eq, h.rank] using h2.fintype_card_le_finrank
  refine ⟨d, M, d1, d2, hA, m1, ⟨r2, fun φ => (aux_sym_9946 φ).trans ⟨fun hφ => Submodule.span_le.2 aux_sym_1252 hφ,
    fun hφ => Submodule.span_mono ?_ hφ⟩⟩, fun j => (r j).2, (k.index E _ M n _ aux_sym_1112 r2 (fun j => (r j).2) aux_sym_1252).1,
    (k.wedge E _ n _ h.rank h.independent).trans (aux_eq_lem_13513 e r).symm, aux_eq_lem_13513 e r⟩
  rintro _ ⟨j, rfl⟩
  exact (r j).2

theorem aux_lem_503 (k : AuxNs2194) (hm : 0 < m) {n : ℕ} {s : Fin n → C.field} {t : C.field} (ht : Transcendental E t)
    (σ : E →+* ℂ) (hg : aux_decl_937 m (integralRingHomComplexDef_2 σ m s t)) {a : ℝ≥0} (ha : 0 < a) :
    matrixDetRingHomDef_11 C a σ m s t = a ^ (n * m / 2 : ℝ) * matrixDetComplexDef_13 m (integralRingHomComplexDef_2 σ m s t) := by
  rw [← (k.fld_300 m n _ hm hg).2.2.1 a ha]
  simp only [matrixDetRingHomDef_11, matrixDetComplexDef_13, k.points E C a σ m n s t _ ht]

end AuxNs3242
open AuxNs3242

theorem AuxNs3242 (k : AuxNs2194) : finrankLogNnrealDef_2 := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf m n ξ s t a hm h ha
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', -, hw, -⟩ := aux_sym_288 k hf hm h
  have hg := fun σ => (k.gauge E _ (k.aux_sym_4681 E C').1 d t m h.coordinate d1 d2 hm σ n s).2.2 hs
  have h1 : ∀ σ, Real.log (matrixDetRingHomDef_11 C' a σ m s t).toReal =
      n * m / 2 * Real.log a + Real.log (matrixDetComplexDef_13 m (integralRingHomComplexDef_2 σ m s t)).toReal := fun σ => by
    have h2 := k.fld_300 m n _ hm (hg σ)
    have h3 : (0 : ℝ) < a := ha
    rw [aux_lem_503 k hm h.coordinate σ (hg σ) ha, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (Real.rpow_pos_of_pos h3 _).ne' (ENNReal.toReal_pos h2.1.ne' h2.2.1.ne).ne', Real.log_rpow h3]
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  rw [aux_eq_lem_6499 k hp h.coordinate d1 d2 hm hA hM hs hs', schemeNumberFieldRingHomDef_2, auxDef_13243, hw]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  rw [← finrank_mul_finrank ℚ F E, Nat.cast_mul]
  field_simp
  ring

theorem aux_lem_23156 (k : AuxNs2194) : finrankSubmoduleLogDef := by
  intro E _ _ C 𝒳 f i m hf hm
  refine ⟨fun t ht => ?_, fun n ξ s t a h ha => ?_⟩
  · obtain ⟨d, M, e, -, -, -, -, aux_sym_1112, -, he⟩ := derivation_submodule_iff_lem k hf hm ht
    have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 aux_sym_1112
    obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := M) le_rfl
    exact ⟨_, fun j => e (r j), fun j => r j, e.finrank_eq.symm, hr.map' e.toLinearMap e.ker, ht, fun j => he _⟩
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', h0, hw, hc⟩ := aux_sym_288 k hf hm h
  have hg := fun σ => k.gauge E _ (k.aux_sym_4681 E C).1 d t m h.coordinate d1 d2 hm σ n s
  have a0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  refine ⟨hw ▸ h0, hw.trans hc, fun σ => ?_, fun σ c => ?_, fun aux_sym_444 s' t' h' => ?_⟩
  · have h1 := (hg σ).2.2 hs
    have h2 := k.fld_300 m n _ hm h1
    rw [aux_lem_503 k hm h.coordinate σ h1 ha]
    refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 a0) ENNReal.coe_ne_top).ne' h2.1.ne',
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) h2.2.1, fun c hc => ?_⟩
    rw [k.points E C a σ m n s t _ h.coordinate]
    exact ⟨ENNReal.mul_pos a0 (h1.pos c hc).ne', ENNReal.mul_lt_top ENNReal.coe_lt_top (h1.finite c)⟩
  · rw [k.points E C a σ m n s t _ h.coordinate, (hg σ).1, k.fld_464]
  · have hp : schemeAlgHomDef (𝟙 C.X) := by
      simpa [AuxNs2369.schemeAlgHomDef] using IsPullback.id_horiz C.hom
    simpa using (AuxNs3242 k E E C C _ 𝒳 f i hp hf m n aux_sym_444 s' t' 1 hm h' one_pos).symm.trans
      (AuxNs3242 k E E C C _ 𝒳 f i hp hf m n ξ s t a hm h ha)

theorem aux_lem_5574 (k : AuxNs2194) : finrankDef_70 := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf hg
  rw [← ((k.aux_sym_9413 F E C).2 C' p hp).1] at hg ⊢
  have h : ∀ m, 0 < m → finrank (𝓞 E) (auxDef_6 C' f i m) = finrank E (C'.submoduleIInfDef_2 ∅ m) := fun m hm => by
    obtain ⟨t, ht, -⟩ := (k.aux_sym_4681 E C').1.1
    obtain ⟨n, ξ, s, h⟩ := (aux_lem_23156 k E C' 𝒳 f i m hf hm).1 t ht
    obtain ⟨d, M, d1, -, -, -, hs, -⟩ := aux_sym_288 k hf hm h
    rw [h.rank, ← (AuxNs1481.aux_iff_lem_1084 C' k.toAuxStruct41 ht d1 m s).2 hs.2, finrank_span_eq_card, Fintype.card_fin]
    exact hs.1.map' ((LinearMap.toSpanSingleton C'.field _ (aux_decl_196 E m (D E _ t))).restrictScalars E)
      (LinearMap.ker_eq_bot.2 (AuxNs1481.aux_lem_472 C' k.toAuxStruct41 ht m).1)
  exact ⟨(h 1 one_pos).trans (k.fld_505 E C' hg).1, fun m hm => (h m (by omega)).trans ((k.fld_505 E C' hg).2 m hm)⟩

end aux_sym_5167.AuxNs6225.aux_sym_956
