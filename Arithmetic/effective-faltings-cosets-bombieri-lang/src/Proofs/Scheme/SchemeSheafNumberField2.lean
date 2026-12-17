module
public import Proofs.NumberField.NumberFieldValuationDerivation2

@[expose] public section

namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory aux_sym_5167.V.aux_sym_956

section Scheme
variable {X : Scheme.{0}} [IsIntegral X]

noncomputable def aux_sym_5398 (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem aux_iff_lem_2026 {x : X} {f : X.functionField} : f ∈ aux_sym_5398 x ↔ AuxNs1037 x f := Iff.rfl

theorem alg_hom_injective_lem_6 (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem aux_sym_8540 (f : X.functionField) : AuxNs1037 (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem aux_mem_lem_2726 {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩

theorem aux_mem_lem_2562 {x : X} {f : X.functionField} (hf : AuxNs1037 x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, AuxNs1037 y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩

omit [IsIntegral X] in
theorem aux_mem_lem_2780 {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem aux_iff_lem_1551 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : AuxNs1037 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := aux_mem_lem_2780 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

theorem aux_sym_9764 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, AuxNs1037 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra aux_sym_8036
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I aux_sym_8036
      obtain ⟨s, hs, hsy⟩ := (aux_iff_lem_1551 hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (aux_mem_lem_2780 hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

end Scheme

namespace AuxNs4790
variable {k : Type} [Field k] {V : AuxNs4790 k} {x : V.X} {f g : V.K}

theorem alg_hom_lem_211 (x : V.X) (c : k) : AuxNs1037 x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩

theorem aux_lem_21044 {s : Set V.K} (hs : ∀ y ∈ s, AuxNs1037 x y) (hf : f ∈ Algebra.adjoin k s) :
    AuxNs1037 x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact alg_hom_lem_211 x c
  | add _ _ _ _ ha hb => exact (aux_sym_5398 x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (aux_sym_5398 x).mul_mem ha hb

theorem alg_hom_iff_lem_8 {a : V.X.presheaf.stalk x} : AuxNs5534 x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (alg_hom_injective_lem_6 x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩

theorem AuxNs5534.mul (hf : AuxNs5534 x f) (hg : AuxNs5534 x g) : AuxNs5534 x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (aux_sym_5398 x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (aux_sym_5398 x).mul_mem hf.2.2 hg.2.2⟩

theorem AuxNs5534.aux_decl_130 (hf : AuxNs5534 x f) : AuxNs5534 x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩

theorem AuxNs84.aux_ne_zero_lem_859 (D : V.AuxNs84) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])

namespace AuxStruct13
variable {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F)

theorem aux_sym_1622 (a : V.X.presheaf.stalk P.pt) : P.aux_sym_42 (algebraMap _ V.K a) = P.eval a :=
  (alg_hom_injective_lem_6 P.pt).extend_apply _ _ a

theorem aux_lem_450 (c : k) : P.aux_sym_42 (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := alg_hom_lem_211 P.pt c
  rw [← ha, aux_sym_1622, P.eval_const c a ha]

theorem aux_lem_4782 (hf : AuxNs1037 P.pt f) (hg : AuxNs1037 P.pt g) : P.aux_sym_42 (f + g) = P.aux_sym_42 f + P.aux_sym_42 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, aux_sym_1622, aux_sym_1622, aux_sym_1622, map_add]

theorem aux_lem_10141 (hf : AuxNs1037 P.pt f) (hg : AuxNs1037 P.pt g) : P.aux_sym_42 (f * g) = P.aux_sym_42 f * P.aux_sym_42 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, aux_sym_1622, aux_sym_1622, aux_sym_1622, map_mul]

theorem aux_sym_6882 : P.aux_sym_42 f ≠ 0 ↔ AuxNs5534 P.pt f := by
  by_cases hf : AuxNs1037 P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [aux_sym_1622, alg_hom_iff_lem_8, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩

theorem aux_eq_lem_3603 (hf : AuxNs5534 P.pt f) : P.aux_sym_42 f⁻¹ = (P.aux_sym_42 f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.aux_lem_10141 hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), aux_lem_450, map_one]
end AuxStruct13
end AuxNs4790

theorem AuxNs711.aux_mem_lem_2063 {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : AuxNs711 O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb

end aux_sym_5167.AuxNs416
