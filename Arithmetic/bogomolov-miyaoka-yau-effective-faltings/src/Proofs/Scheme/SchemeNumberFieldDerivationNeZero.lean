import Proofs.Scheme.SchemeSheafNumberFieldEq4
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldBijective
import Proofs.Scheme.SchemeSheafNumberField14
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq2

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential AuxNs2369 TopologicalSpace
open scoped TensorProduct

namespace AuxNs3596

theorem aux_lem_345 {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {R : Type} [CommRing R] [Algebra R 𝒳.functionField]
    (d : Derivation R 𝒳.functionField 𝒳.functionField) {w} (hw : d w ≠ 0) {U : 𝒳.Opens} (hU : IsAffineOpen U)
    (g : genericPoint 𝒳 ∈ U) : ∃ a, d (𝒳.presheaf.germ U _ g a) ≠ 0 := by
  by_contra hn
  push Not at hn
  have : Nonempty U := ⟨⟨_, g⟩⟩
  have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
  obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) w
  have hpq' : (𝒳.presheaf.germ U _ g p : 𝒳.functionField) / 𝒳.presheaf.germ U _ g q = w := hpq
  apply hw
  rw [← hpq', Derivation.leibniz_div, hn, hn, smul_zero, smul_zero, sub_self, smul_zero]

theorem aux_lem_121 {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {y : 𝒳} {a : 𝒳.functionField} (ha : AuxNs5534 y a) (n : ℕ) :
    AuxNs5534 y (a ^ n) := ⟨pow_ne_zero n ha.1, pow_mem ha.2.1 n, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

variable {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E]
  {C : AuxNs2369 E} [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}} [IsIntegral 𝒳]
  {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳}

theorem aux_lem_461 (aux_sym_6199 : AuxStruct41) (hI : Integral) (hM : AuxNs6188 C f i) : ∃ (t : C.field) (e : 𝒳.functionField ≃+* C.field)
    (L : Ω[𝒳.functionField⁄Base f] →ₗ[𝒳.functionField] 𝒳.functionField), Transcendental E t ∧
    i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = aux_decl_105 C i U h a) ∧
    (∃ a, D (Base f) 𝒳.functionField a ≠ 0) ∧ (∀ U θ, IsNodalChart2 f U θ → L θ ≠ 0) ∧
      ∀ U h ϑ, auxDef_2470 C f i U h ϑ ↔ ∃ θ, IsNodalChart2 f U θ ∧ ϑ = e (L θ) • D E _ t := by
  obtain ⟨_, e, hg, hc, hr, -⟩ := hI E A C 𝒳 f i hM
  obtain ⟨t, ht, -⟩ := (aux_sym_6199.aux_sym_4681 E C).1.1
  obtain ⟨d, h1, hD, -⟩ := Scheme.AuxNs2892 aux_sym_6199.toAuxStruct70 E C t ht
  have kill : ∀ r : Base f, d (e (algebraMap (Base f) 𝒳.functionField r)) = 0 := fun r => by
    obtain ⟨x, y, hxy⟩ := AuxNs4878.alg_hom_eq_lem_391 f r
    rw [hxy, map_div₀, hc, hc, IsScalarTower.algebraMap_apply A E C.field, IsScalarTower.algebraMap_apply A E C.field,
      ← map_div₀, Derivation.map_algebraMap]
  let D' : Derivation (Base f) 𝒳.functionField 𝒳.functionField :=
    { toFun := fun u => e.symm (d (e u))
      map_add' := fun a b => by simp
      map_smul' := fun r u => by
        simp only [Algebra.smul_def, map_mul, Derivation.leibniz, kill, add_zero,
          RingHom.id_apply, RingEquiv.symm_apply_apply, Algebra.algebraMap_self,
          mul_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by simp [Derivation.leibniz, smul_eq_mul] }
  have hD' : ∀ u, e (D' u) = d (e u) := fun u => e.apply_symm_apply _
  have hw : D' (e.symm t) ≠ 0 := fun h => by
    have := hD' (e.symm t)
    rw [h, map_zero, e.apply_symm_apply, h1] at this
    exact zero_ne_one this
  have hL : ∀ (u c : 𝒳.functionField) θ, D (Base f) 𝒳.functionField u = c • θ →
      D' u = c * D'.liftKaehlerDifferential θ := fun u c θ h => by
    rw [← D'.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨t, e, D'.liftKaehlerDifferential, ht, hg, hr, ⟨e.symm t, fun h => hw ?_⟩, ?_, fun U h ϑ => ⟨?_, ?_⟩⟩
  · rw [← D'.liftKaehlerDifferential_comp_D, h, map_zero]
  · rintro U θ ⟨V, h, g, hU, hV, δ, -, -, hδ⟩
    obtain ⟨a, ha⟩ := aux_lem_345 D' hw hU g
    rw [hL _ _ _ (hδ a)] at ha
    exact right_ne_zero_of_mul ha
  · rintro ⟨δ, hδ, aux_sym_4395⟩
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨θ, hθ, H⟩ := AuxNs4878.eq_of_scheme_lem_268 U aux_sym_6199.cramer f g hδ
    obtain ⟨-, -, hU, -⟩ := hδ
    obtain ⟨a, ha⟩ := aux_lem_345 D' hw hU g
    have h2 := aux_sym_4395 a
    rw [hL _ _ _ (H a)] at ha
    rw [hD, ← hr U g h, ← hr U g h, ← hD', hL _ _ _ (H a), map_mul, mul_smul] at h2
    exact ⟨θ, hθ, (smul_right_injective _ (by simpa using left_ne_zero_of_mul ha) h2).symm⟩
  · rintro ⟨θ, ⟨V, h', g, hU, hV, δ, h2, h3, hδ⟩, rfl⟩
    refine ⟨δ, ⟨V, h', hU, hV, δ, fun _ => rfl, h2, h3⟩, fun a => ?_⟩
    rw [hD, ← hr U g h, ← hr U g h, ← hD', hL _ _ _ (hδ a), map_mul, mul_smul]

theorem aux_sym_356 (aux_sym_6199 : AuxStruct41) (hI : Integral) (hM : AuxNs6188 C f i) {U θ} (h : IsNodalChart2 f U θ) : θ ≠ 0 := by
  obtain ⟨t, e, L, -, -, -, -, hL, -⟩ := aux_lem_461 aux_sym_6199 hI hM
  rintro rfl
  exact hL U 0 h (map_zero L)

theorem aux_decl_135 (aux_sym_6199 : AuxStruct41) (hI : Integral) (hC : auxDef_266) (hM : AuxNs6188 C f i) : ∃ (U : 𝒳 → 𝒳.Opens)
    (ω : Ω[𝒳.functionField⁄Base f]) (c : 𝒳 → 𝒳.functionField), ∀ y, y ∈ U y ∧ IsNodalChart2 f (U y) (c y • ω) ∧
      ∀ z ∈ U y, AuxNs5534 z (c y / c z) := by
  obtain ⟨t, e, L, -, -, -, hex, -⟩ := aux_lem_461 aux_sym_6199 hI hM
  choose U δ hy hU using hM.nodes
  have g : ∀ y, genericPoint 𝒳 ∈ U y := fun y =>
    ((genericPoint_spec 𝒳).mem_open_set_iff (U y).isOpen).mpr ⟨y, trivial, hy y⟩
  choose θ hθ _ using fun y => AuxNs4878.eq_of_scheme_lem_268 (U y) aux_sym_6199.cramer f (g y) (hU y)
  choose c hc0 hc using fun y => hC _ 𝒳 f _ _ _ _ _ (hθ y) (hθ (genericPoint 𝒳)) (g y) (g _) hex
  refine ⟨U, θ (genericPoint 𝒳), c, fun y => ⟨hy y, hc y ▸ hθ y, fun z hz => ?_⟩⟩
  obtain ⟨v, aux_sym_6589, h⟩ := hC _ 𝒳 f _ _ _ _ z (hθ y) (hθ z) hz (hy z) hex
  rw [hc y, hc z, smul_smul] at h
  have h2 : c y = v * c z := smul_left_injective _ (aux_sym_356 aux_sym_6199 hI hM (hθ _)) h
  rwa [h2, mul_div_cancel_right₀ _ (hc0 z).1]

theorem aux_sym_7363 (aux_sym_6199 : AuxStruct41) (hI : Integral) (hC : auxDef_266) (hM : AuxNs6188 C f i) {U : 𝒳 → 𝒳.Opens}
    {ω : Ω[𝒳.functionField⁄Base f]} {c : 𝒳 → 𝒳.functionField} (H : ∀ y, y ∈ U y ∧ IsNodalChart2 f (U y) (c y • ω)) :
    schemeDef_130 c ↔ aux_decl_355 C f i := by
  obtain ⟨t, e, L, ht, hg, hr, hex, hL, hG⟩ := aux_lem_461 aux_sym_6199 hI hM
  have h0 : ∀ y, c y ≠ 0 ∧ L ω ≠ 0 := fun y => by
    have := hL _ _ (H y).2
    rwa [map_smul, smul_eq_mul, mul_ne_zero_iff] at this
  have hκ := (h0 (genericPoint 𝒳)).2
  have hω : ω ≠ 0 := fun h => hκ (by rw [h, map_zero])
  have key : ∀ (n : ℕ) (s : 𝒳.functionField) (W : 𝒳.Opens),
      (∀ z, s / c z ^ n ∈ aux_sym_5398 z ∧ (z ∈ W ↔ AuxNs5534 z (s / c z ^ n))) ↔ ∀ U h ϑ, auxDef_2470 C f i U h ϑ →
        ∃ a, e (s * L ω ^ n) • aux_decl_196 E n (D E _ t) = aux_decl_105 C i U h a • aux_decl_196 E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a := by
    intro n s W
    constructor
    · intro hs V h ϑ hV
      obtain ⟨θ, hθ, rfl⟩ := (hG _ _ _).mp hV
      have g : genericPoint 𝒳 ∈ V := hg ▸ h
      obtain ⟨u₀, h_step_22970, hu⟩ := hC _ 𝒳 f _ _ _ _ _ hθ (H _).2 g (H _).1 hex
      rw [smul_smul] at hu
      have hu0 := mul_ne_zero h_step_22970.1 (h0 (genericPoint 𝒳)).1
      generalize u₀ * c (genericPoint 𝒳) = u at hu hu0
      have hz : ∀ z ∈ V, ∃ v, AuxNs5534 z v ∧ s / u ^ n = s / c z ^ n * v := fun z hz => by
        obtain ⟨v, aux_sym_6589, h'⟩ := hC _ 𝒳 f _ _ _ _ z hθ (H z).2 hz (H z).1 hex
        rw [hu, smul_smul] at h'
        have h2 : u = v * c z := smul_left_injective _ hω h'
        exact ⟨(v ^ n)⁻¹, AuxNs6748.aux_lem_15727 (aux_lem_121 aux_sym_6589 n), by rw [h2, mul_pow]; ring⟩
      obtain ⟨_, a, ha⟩ := ((aux_sym_6199.sections A 𝒳 f V g).2.1 (s / u ^ n)).mpr fun z hzV => by
        obtain ⟨v, aux_sym_6589, h'⟩ := hz z hzV
        rw [h']
        exact mul_mem (hs z).1 aux_sym_6589.2.1
      refine ⟨a, ?_, ?_⟩
      · rw [AuxNs2544.aux_eq_lem_3543, smul_smul, ← hr V g h, ha, hu, map_smul, smul_eq_mul, ← map_pow e, ← map_mul e,
          mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hu0)]
      · ext z
        change z ∈ V ∧ z ∈ W ↔ z ∈ 𝒳.basicOpen a
        refine (and_congr_right fun hzV => ?_).trans (and_iff_right_of_imp fun h => 𝒳.basicOpen_le a h)
        obtain ⟨v, aux_sym_6589, h'⟩ := hz z hzV
        rw [(hs z).2, ← ((aux_sym_6199.aux_sym_6782 𝒳).2.2 V g a z hzV).2, ha, h']
        refine ⟨fun h => AuxNs6748.aux_lem_133 h aux_sym_6589, fun h => ?_⟩
        have := AuxNs6748.aux_lem_133 h (AuxNs6748.aux_lem_15727 aux_sym_6589)
        rwa [mul_inv_cancel_right₀ aux_sym_6589.1] at this
    · intro hs z
      have g : genericPoint 𝒳 ∈ U z :=
        ((genericPoint_spec 𝒳).mem_open_set_iff (U z).isOpen).mpr ⟨z, trivial, (H z).1⟩
      have h : genericPoint C.X ∈ i ⁻¹ᵁ U z := by
        change i (genericPoint C.X) ∈ U z
        rwa [hg]
      obtain ⟨a, ha, hW⟩ := hs _ h _ ((hG _ _ _).mpr ⟨_, (H z).2, rfl⟩)
      rw [AuxNs2544.aux_eq_lem_3543, smul_smul, ← hr _ g h, ← map_pow e, ← map_mul e] at ha
      have h2 := e.injective ((AuxNs2544.aux_lem_472 aux_sym_6199 ht n).1 ha)
      rw [map_smul, smul_eq_mul, mul_pow, ← mul_assoc] at h2
      rw [mul_right_cancel₀ (pow_ne_zero n hκ) h2, mul_div_cancel_right₀ _ (pow_ne_zero n (h0 z).1)]
      have h3 := (aux_sym_6199.aux_sym_6782 𝒳).2.2 _ g a z (H z).1
      refine ⟨h3.1, ?_⟩
      rw [h3.2, ← hW]
      exact (and_iff_right (H z).1).symm
  constructor
  · intro ha
    refine ⟨hM, fun y => ?_⟩
    obtain ⟨n, hn, s, W, h1, h2, h3⟩ := ha y
    exact ⟨n, hn, _, W, h1, h2, (key n s W).mp h3⟩
  · rintro ⟨-, ha⟩ y
    obtain ⟨n, hn, η, W, h1, h2, h3⟩ := ha y
    obtain ⟨φ, rfl⟩ := (AuxNs2544.aux_lem_472 aux_sym_6199 ht n).2 η
    refine ⟨n, hn, e.symm φ / L ω ^ n, W, h1, h2, (key n _ W).mpr ?_⟩
    rwa [div_mul_cancel₀ _ (pow_ne_zero n hκ), e.apply_symm_apply]

end AuxNs3596

end aux_sym_5167.AuxNs6225.aux_sym_956
