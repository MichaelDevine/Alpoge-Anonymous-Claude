module
public import Proofs.General.AuxDefs20
public import Proofs.Scheme.SchemeMvpolyRingHomLe
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain AuxNs4886 Topology

namespace AuxNs5202

theorem eq_of_scheme_lem_122 {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] {x y : X} (h : x ⤳ y)
    (e : f x = f y) : x = y := by
  haveI : DiscreteTopology (f ⁻¹' {f y}) := (f.isDiscrete_preimage_singleton (f y)).to_subtype
  have hs : (⟨x, e⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val hs.eq

theorem lt_of_scheme_lem_5 (hD : schemeCompactDef_2) {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] (h : X ⟶ Spec (.of R)) [LocallyOfFiniteType h] [QuasiCompact h] :
    TopologicalSpace.NoetherianSpace X ∧ topologicalKrullDim X < ⊤ := by
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  exact ⟨inferInstance, hD X R h inferInstance inferInstance⟩

theorem eq_of_scheme_lem_126 (hPG : continuousDef_11) {X : Scheme.{0}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) (g : X ⟶ X)
    (hg : ∀ x y, x ⤳ y → g x = g y → x = y) : g (genericPoint X) = genericPoint X := by
  obtain ⟨x, m, hm, hx, hmax⟩ := hPG X g g.continuous hX hg
  obtain rfl : genericPoint X = x := hmax _ (genericPoint_specializes x)
  have key : ∀ k, g^[k + 1] (genericPoint X) = genericPoint X → g (genericPoint X) = genericPoint X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rw [Function.iterate_succ_apply] at hk
      have := (genericPoint_specializes (g (genericPoint X))).map (g.continuous.iterate (k + 1))
      rw [hk] at this
      exact (this.antisymm (genericPoint_specializes _)).eq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k hx

variable {X : Scheme.{0}} [IsIntegral X]

def auxDef_548 (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) : X.functionField ⟶ X.functionField :=
  X.presheaf.stalkSpecializes (by rw [hg] : g (genericPoint X) ⤳ genericPoint X) ≫ g.stalkMap (genericPoint X)

theorem aux_eq_lem_6001 (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) (V : X.Opens) [Nonempty V]
    [Nonempty (g ⁻¹ᵁ V)] (t : Γ(X, V)) :
    auxDef_548 g hg (X.germToFunctionField V t) = X.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have e : X.germToFunctionField V ≫ auxDef_548 g hg = g.app V ≫ X.germToFunctionField (g ⁻¹ᵁ V) := by
    simp only [Scheme.germToFunctionField, auxDef_548]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  have := congrArg (fun q => q t) e
  simpa only [CommRingCat.comp_apply] using this

theorem of_ring_hom_alg_hom_lem_11 {K : Type} [Field K] {A : AuxNs6036 K} {P : A.aux_decl_252 (algebraMap K A.auxDef_212)}
    (hP : auxDef_6025 P (RingHom.id _)) (N : ℕ)
    (hg : (𝟙 A.toOver ^ N).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    auxDef_6025 (N • P) (auxDef_548 (𝟙 A.toOver ^ N).left hg).hom := by
  unfold auxDef_6025 at hP ⊢
  have e1 : Additive.toMul (N • P) = Additive.toMul P ≫ 𝟙 A.toOver ^ N := by
    rw [MonObj.comp_pow, Category.comp_id]; rfl
  rw [e1, Over.comp_left, hP]
  simp [auxDef_548, Spec.map_comp, Category.assoc]

theorem of_alg_hom_lem_10 (hPL : aux_decl_999) {K : Type} [Field K] {A : AuxNs6036 K} {a b : ℕ}
    {φ ψ : A.auxDef_212 →ₐ[K] A.auxDef_212} (ha : ringHomAlgHomDef_72 A a φ) (hb : ringHomAlgHomDef_72 A b ψ) :
    ringHomAlgHomDef_72 A (a * b) (φ * ψ) := by
  obtain ⟨P, hP, h_step_42067⟩ := ha
  obtain ⟨Q, hQ, h_step_53993⟩ := hb
  have L := hPL K A.auxDef_212 A (algebraMap K _)
  obtain rfl : Q = P := (L.1 _ (RingHom.id_comp _)).unique hQ hP
  have hφ : (φ : A.auxDef_212 →+* A.auxDef_212).comp (algebraMap K _) = algebraMap K _ := φ.comp_algebraMap
  have h1 := (L.2.2.2 A.auxDef_212 φ (algebraMap K _) hφ).2 _ _ hQ
  have h2 := (L.2.2.2 A.auxDef_212 φ (algebraMap K _) hφ).2 _ _ h_step_53993
  rw [RingHom.comp_id] at h1
  have e : A.schemeRingHomDef_20 (φ : A.auxDef_212 →+* A.auxDef_212) hφ Q = a • Q := (L.1 _ hφ).unique h1 h_step_42067
  rw [map_nsmul, e, smul_smul, mul_comm b a] at h2
  exact ⟨Q, hQ, h2⟩

theorem of_alg_hom_lem_54 (hPL : aux_decl_999) {K : Type} [Field K] {A : AuxNs6036 K} {n : ℕ}
    {φ : A.auxDef_212 →ₐ[K] A.auxDef_212} (h : ringHomAlgHomDef_72 A n φ) (k : ℕ) : ringHomAlgHomDef_72 A (n ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    obtain ⟨P, hP, -⟩ := h
    exact ⟨P, hP, by rw [pow_zero, one_smul]; exact hP⟩
  | succ k ih => rw [pow_succ', pow_succ']; exact of_alg_hom_lem_10 hPL h ih

theorem aux_mem_lem_1333 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L}
    (𝒩 : AuxNs4412 A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.aux_sym_7162 ≫ f = g ≫ 𝒩.aux_sym_7162) {y : 𝒩.left}
    {x : A.auxDef_212} (hx : x ∈ 𝒩.aux_sym_5398 (f y)) : auxDef_548 g hg x ∈ 𝒩.aux_sym_5398 y := by
  obtain ⟨U, hU, aux_sym_8036, s, rfl⟩ := hx
  have gen : ∀ V : 𝒩.left.Opens, Nonempty (𝒩.aux_sym_7162 ⁻¹ᵁ V) → 𝒩.aux_sym_7162 (genericPoint _) ∈ V := fun V h =>
    ((genericPoint_spec _).mem_open_set_iff (𝒩.aux_sym_7162 ⁻¹ᵁ V).isOpen).mpr (by simpa using h)
  have pt : f (𝒩.aux_sym_7162 (genericPoint A.toOver.left)) = 𝒩.aux_sym_7162 (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hg]
  have hne' : Nonempty (𝒩.aux_sym_7162 ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [pt] using gen U aux_sym_8036⟩⟩
  haveI := aux_sym_8036
  haveI : Nonempty (g ⁻¹ᵁ (𝒩.aux_sym_7162 ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [hg] using gen U aux_sym_8036⟩⟩
  refine ⟨f ⁻¹ᵁ U, hU, hne', f.app U s, ?_⟩
  rw [aux_eq_lem_6001]
  have key : ∀ (a b : A.toOver.left ⟶ 𝒩.left) (_ : a = b) (ha : genericPoint _ ∈ a ⁻¹ᵁ U)
      (hb : genericPoint _ ∈ b ⁻¹ᵁ U), A.toOver.left.presheaf.germ (a ⁻¹ᵁ U) _ ha (a.app U s) =
        A.toOver.left.presheaf.germ (b ⁻¹ᵁ U) _ hb (b.app U s) := by
    rintro a _ rfl _ _; rfl
  exact key (g ≫ 𝒩.aux_sym_7162) (𝒩.aux_sym_7162 ≫ f) e.symm _ _

theorem mem_of_alg_hom_lem_33 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L}
    (𝒩 : AuxNs4412 A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.aux_sym_7162 ≫ f = g ≫ 𝒩.aux_sym_7162)
    (φ : A.auxDef_212 →ₐ[L] A.auxDef_212) (hφ : ∀ x, φ x = auxDef_548 g hg x) (k : ℕ) :
    ∀ {y : 𝒩.left} {x : A.auxDef_212}, x ∈ 𝒩.aux_sym_5398 (f^[k] y) → (φ ^ k) x ∈ 𝒩.aux_sym_5398 y := by
  induction k with
  | zero => intro y x hx; simpa using hx
  | succ k ih =>
    intro y x hx
    rw [Function.iterate_succ_apply] at hx
    rw [pow_succ', AlgHom.mul_apply, hφ]
    exact aux_mem_lem_1333 𝒩 f g hg e (ih hx)

theorem iff_of_number_field_alg_hom_lem_2 {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 K)) (O : Subalgebra (𝓞 K) F) (hO : IsSmoothPlaceInternal K O)
    (hw : ∀ c : K, algebraMap K F c ∈ O ↔ w.valuation K c ≤ 1) (φ : F →ₐ[K] F) (h : ∀ x ∈ O, φ x ∈ O) (x : F) :
    φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, h x⟩
  by_cases x0 : x = 0
  · rw [x0]; exact O.zero_mem
  obtain ⟨c, c0, h1, h2⟩ := AuxNs6285.aux_lem_21183 K F w O hO hw x x0
  have h_step_5013 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr c0
  have hc : algebraMap K F c ∈ O := by
    have := O.mul_mem hx (h _ h2)
    rwa [← map_mul, mul_div_cancel₀ _ x0, AlgHom.commutes] at this
  have : x = algebraMap K F c * (x / algebraMap K F c) := by field_simp
  rw [this]
  exact O.mul_mem hc h1

theorem lt_of_scheme_lem_13 (hPG : continuousDef_11) {X S : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ X)
    [LocallyQuasiFinite f] (hf : f ≫ p = p) [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤)
    (s : S) (hs : IsClosed ({s} : Set S)) (aux_sym_8036 : ∃ x, p x = s) :
    ∃ (z : X) (m : ℕ), p z = s ∧ 0 < m ∧ f^[m] z = z ∧ ∀ y, y ⤳ z → p y = p z → y = z := by
  have hY : IsClosed (p ⁻¹' {s}) := hs.preimage p.continuous
  haveI : QuasiSober (p ⁻¹' {s}) := hY.isClosedEmbedding_subtypeVal.quasiSober
  have h_step_47080 : ∀ y, p (f y) = p y := fun y => by rw [← Scheme.Hom.comp_apply, hf]
  obtain ⟨z₀, hz₀⟩ := aux_sym_8036
  haveI : Nonempty (p ⁻¹' {s}) := ⟨⟨z₀, hz₀⟩⟩
  let aux_sym_4598 : p ⁻¹' {s} → p ⁻¹' {s} := fun y => ⟨f y, (h_step_47080 y).trans y.2⟩
  obtain ⟨⟨z, hz⟩, m, hm, hper, hmax⟩ := hPG (p ⁻¹' {s}) aux_sym_4598
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((topologicalKrullDim_subspace_le _ _).trans_lt hX)
    (fun x y hxy e => Subtype.ext (eq_of_scheme_lem_122 f (hxy.map continuous_subtype_val) (congrArg Subtype.val e)))
  have iter : ∀ k (y : p ⁻¹' {s}), (aux_sym_4598^[k] y).1 = f^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨z, m, hz, hm, by rw [← iter m ⟨z, hz⟩, hper], fun y hy e => ?_⟩
  exact congrArg Subtype.val (hmax ⟨y, e.trans hz⟩ (IsInducing.subtypeVal.specializes_iff.mp hy))

theorem alg_hom_eq_lem_380 (hPL : aux_decl_999) {K : Type} [Field K] (A : AuxNs6036 K) (n : ℕ)
    (hξ : (𝟙 A.toOver ^ n).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    ∃ φ : A.auxDef_212 →ₐ[K] A.auxDef_212, ringHomAlgHomDef_72 A n φ ∧ ∀ x, φ x = auxDef_548 _ hξ x := by
  obtain ⟨P, hP, -⟩ := (hPL K A.auxDef_212 A (algebraMap K _)).1 (RingHom.id _) (RingHom.id_comp _)
  have h_step_43576 := of_ring_hom_alg_hom_lem_11 hP n hξ
  have hcomp := ((hPL K A.auxDef_212 A (algebraMap K _)).2.1 _ _ h_step_43576).1
  refine ⟨{ (auxDef_548 _ hξ).hom with commutes' := fun c => congrArg (· c) hcomp }, ⟨P, hP, h_step_43576⟩, fun _ => rfl⟩

end AuxNs5202

open AuxNs5202 in
public theorem aux_lem_31042 : auxDef_13610 := by
  intro _ hPL hPG h_step_10666 K _ _ A 𝒩 w n hn hss
  have hD : schemeCompactDef_2 := aux_lem_3860
  obtain ⟨f, hqf, hf, hgen⟩ := hss.2 n hn
  haveI := hqf
  haveI : IsPreimmersion 𝒩.aux_sym_7162 := MorphismProperty.of_isPullback (P := @IsPreimmersion) 𝒩.isPullback.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K)))
  have aux_sym_3351 : ∀ x, f (𝒩.aux_sym_7162 x) = 𝒩.aux_sym_7162 ((𝟙 A.toOver ^ n).left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hgen, Scheme.Hom.comp_apply]
  obtain ⟨hAN, aux_sym_1012⟩ := lt_of_scheme_lem_5 hD A.toOver.hom
  haveI := hAN
  have hξ : (𝟙 A.toOver ^ n).left (genericPoint _) = genericPoint _ :=
    eq_of_scheme_lem_126 hPG aux_sym_1012 _ fun x y hxy e => 𝒩.aux_sym_7162.isEmbedding.injective
      (eq_of_scheme_lem_122 f (hxy.map 𝒩.aux_sym_7162.continuous) (by rw [aux_sym_3351, aux_sym_3351, e]))
  haveI := 𝒩.smooth
  haveI := 𝒩.fld_16
  obtain ⟨h_step_34582, h_step_37235⟩ := lt_of_scheme_lem_5 hD 𝒩.hom
  haveI := h_step_34582
  obtain ⟨z, m, hzs, hm, hzf, hmax⟩ := lt_of_scheme_lem_13 hPG 𝒩.hom f hf h_step_37235
    (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 K))
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (w.isPrime.isMaximal w.ne_bot)) (hss.1.surj _)
  obtain ⟨O, hO, aux_sym_4595, aux_sym_1515⟩ := h_step_10666 K A 𝒩 w z (by rw [hzs]) hmax
  obtain ⟨φ, hmul, hφ⟩ := alg_hom_eq_lem_380 hPL A n hξ
  have maps : ∀ x ∈ O, (φ ^ m) x ∈ O := by
    intro x hx
    have hx' : x ∈ 𝒩.aux_sym_5398 (f^[m] z) := by rw [hzf, hO]; exact hx
    have := mem_of_alg_hom_lem_33 𝒩 f _ hξ hgen φ hφ m hx'
    rw [hO] at this
    exact this
  exact ⟨z, O, m, φ ^ m, hm, hO, aux_sym_4595, aux_sym_1515, of_alg_hom_lem_54 hPL hmul m, iff_of_number_field_alg_hom_lem_2 w O aux_sym_4595 aux_sym_1515 _ maps⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
