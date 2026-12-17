import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs2063

open AlgebraicGeometry CategoryTheory

theorem aux_lem_15696 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (aux_sym_6589 : v ∈ P)
    (hinv : v ≠ 0 → v⁻¹ ∉ P) : P.valuation v < 1 := by
  by_cases h0 : v = 0
  · subst h0; simp
  rcases lt_or_eq_of_le ((P.valuation_le_one_iff v).2 aux_sym_6589) with h | h
  · exact h
  · exfalso; apply hinv h0
    rw [← P.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem aux_lem_65 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (aux_sym_6589 : v ∈ P)
    (hinv : v⁻¹ ∈ P) (h0 : v ≠ 0) : P.valuation v = 1 := by
  have hu : IsUnit (⟨v, aux_sym_6589⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨v⁻¹, hinv⟩ : P) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (P.valuation_eq_one_iff _).1 hu

def small {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K)
    (T : Set (ValuationSubring K)) : Ideal B where
  carrier := {f | ∀ P ∈ T, (B : Set K) ⊆ P → P.valuation f.1 < 1}
  add_mem' {a b} ha hb P hP h_step_35973 := by
    show P.valuation (a.1 + b.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt (ha P hP h_step_35973) (hb P hP h_step_35973))
  zero_mem' P _ _ := by simp
  smul_mem' c a ha P hP h_step_35973 := by
    show P.valuation (c.1 * a.1) < 1
    have h1 : P.valuation c.1 ≤ 1 := (P.valuation_le_one_iff _).2 (h_step_35973 c.2)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) (ha P hP h_step_35973)

theorem aux_mem_lem_2128 {X Z : Scheme.{0}} (z : Z ⟶ X) (U : X.Opens) (w : Z) (hw : z w ∈ U)
    (a : Γ(X, U)) (ha : z.app U a = 0) :
    X.presheaf.germ U (z w) hw a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (z w)) := by
  intro hu
  have := hu.map (z.stalkMap w).hom
  rw [Scheme.Hom.germ_stalkMap_apply, ha, map_zero] at this
  exact not_isUnit_zero this

theorem aux_lem_27281 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x : X} (h : x ∈ U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, h⟩

theorem aux_lem_40 {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}} [IsIntegral X]
    (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (h_step_49234 : (B : Set K) = e '' aux_decl_58 U) {s : X.functionField} (hs : s ∈ aux_decl_58 U) :
    e s ∈ B := by
  show e s ∈ (B : Set K)
  rw [h_step_49234]
  exact ⟨s, hs, rfl⟩

theorem eq_of_scheme_lem_360 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R))
    [IsProper t] (hC : AuxNs4442) (hS : auxDef_208) {U : X.Opens} (hU : IsAffineOpen U)
    (hg : genericPoint X ∈ U) (W : ValuationSubring X.functionField) (hW : aux_decl_58 U ⊆ W) :
    ∃ x ∈ U, AuxNs4911 W (aux_sym_5398 x) ∧ ∀ x', AuxNs4911 W (aux_sym_5398 x') → x' = x := by
  obtain ⟨x, hxU, hx⟩ := ((hS R X t U hg).2.2 hU).2 W hW
  obtain ⟨x0, -, hu⟩ := hC R X t W (fun a => hW ((hS R X t U hg).1 a))
  exact ⟨x, hxU, hx, fun x' h' => (hu x' h').trans (hu x hx).symm⟩

theorem aux_lem_1528 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K)
    (P : ValuationSubring K) (y : X) (hP : (P : Set K) = e '' aux_sym_5398 y) :
    AuxNs4911 (P.comap e.toRingHom) (aux_sym_5398 y) := by
  have h1 : ∀ f, f ∈ P.comap e.toRingHom ↔ f ∈ aux_sym_5398 y := by
    intro f
    rw [ValuationSubring.mem_comap]
    show e f ∈ (P : Set K) ↔ _
    rw [hP]
    exact ⟨fun ⟨g, hg, hgf⟩ => e.injective hgf ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  refine ⟨fun f hf => (h1 f).2 hf, fun f hf aux_sym_6589 => (h1 _).1 ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, aux_sym_6589, inv_one]

theorem aux_sym_4975 {R K : Type} [CommRing R] [Field K] [Algebra R K] {X Z : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
    (e : X.functionField ≃+* K) (he : ∀ a, e (aux_sym_391 t a) = algebraMap R K a) (hC : AuxNs4442)
    (hS : auxDef_208) {U : X.Opens} (hU : IsAffineOpen U) (hg : genericPoint X ∈ U)
    (B : Subalgebra R K) (h_step_49234 : (B : Set K) = e '' aux_decl_58 U) :
    Algebra.FormallyUnramified R
      (B ⧸ small B {P | ∃ y ∈ Set.range z, (P : Set K) = e '' aux_sym_5398 y}) := by
  set T := {P : ValuationSubring K | ∃ y ∈ Set.range z, (P : Set K) = e '' aux_sym_5398 y}
  have hV : IsAffineOpen (z ⁻¹ᵁ U) := hU.preimage z
  let φ : R →+* Γ(X, U) :=
    (t.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let ψ : Γ(X, U) →+* Γ(Z, z ⁻¹ᵁ U) := (z.app U).hom
  have hψ : Function.Surjective ψ := z.app_surjective U hU
  have hfu : (ψ.comp φ).FormallyUnramified := by
    have h1 := Etale.etale_appLE (z ≫ t) (isAffineOpen_top (Spec (.of R))) hV
      (fun _ _ => trivial)
    have h2 : ψ.comp (t.appLE ⊤ U (fun _ _ => trivial)).hom =
        ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE z t ⊤ U (z ⁻¹ᵁ U) (fun _ _ => trivial) le_rfl,
        Scheme.Hom.appLE_eq_app]
      rfl
    have h3 : ψ.comp φ = ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom := by
      rw [← h2]; rfl
    rw [h3]
    refine RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective ?_)
      h1.formallyUnramified
    exact Function.RightInverse.surjective (g := (Scheme.ΓSpecIso (.of R)).hom.hom)
      (fun x => by simp)
  let α : Γ(X, U) →+* B := (e.toRingHom.comp (X.presheaf.germ U _ hg).hom).codRestrict B
    (fun a => aux_lem_40 e h_step_49234 ⟨hg, a, rfl⟩)
  have hα : Function.Surjective α := by
    rintro ⟨b, hb⟩
    have : b ∈ e '' aux_decl_58 U := by rw [← h_step_49234]; exact hb
    obtain ⟨s, ⟨h, a, rfl⟩, rfl⟩ := this
    exact ⟨a, rfl⟩
  have aux_sym_5181 : RingHom.ker ψ ≤ RingHom.ker ((Ideal.Quotient.mk (small B T)).comp α) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rintro P ⟨_, ⟨w, rfl⟩, hP⟩ h_step_35973
    have hW : aux_decl_58 U ⊆ P.comap e.toRingHom := fun s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]; exact h_step_35973 (aux_lem_40 e h_step_49234 hs)
    obtain ⟨x, hxU, -, hu⟩ := eq_of_scheme_lem_360 t hC hS hU hg _ hW
    have hy : z w ∈ U := (hu _ (aux_lem_1528 e P _ hP)) ▸ hxU
    have hm := aux_mem_lem_2128 z U w hy a ha
    set s := X.presheaf.germ U (z w) hy a
    have : Nonempty U := ⟨⟨_, hg⟩⟩
    have hs : e (algebraMap _ X.functionField s) = (α a).1 := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hy a]
      rfl
    rw [← hs]
    apply aux_lem_15696
    · show _ ∈ (P : Set K)
      rw [hP]
      exact ⟨_, RingHom.mem_range.2 ⟨s, rfl⟩, rfl⟩
    · intro h0 h_step_41242
      have : (e (algebraMap _ X.functionField s))⁻¹ ∈ (P : Set K) := h_step_41242
      rw [hP] at this
      obtain ⟨g, hg', aux_sym_1561⟩ := this
      obtain ⟨s', rfl⟩ := RingHom.mem_range.1 hg'
      have h1 : algebraMap (X.presheaf.stalk (z w)) X.functionField (s * s') =
          algebraMap (X.presheaf.stalk (z w)) X.functionField 1 := by
        apply e.injective
        rw [map_mul, map_mul, aux_sym_1561, map_one, map_one, mul_inv_cancel₀ h0]
      have h2 := IsFractionRing.injective (X.presheaf.stalk (z w)) X.functionField h1
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsUnit.of_mul_eq_one s' h2)
  let g := ψ.liftOfSurjective hψ ⟨(Ideal.Quotient.mk (small B T)).comp α, aux_sym_5181⟩
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := hα b
    exact ⟨ψ a, by simp [g, RingHom.liftOfSurjective_comp_apply]⟩
  have key : g.comp (ψ.comp φ) = algebraMap R (B ⧸ small B T) := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    simp only [g, RingHom.liftOfSurjective_comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    show e (X.presheaf.germ U _ hg (φ r)) = algebraMap R K r
    rw [← he]
    congr 1
    simp only [φ, aux_sym_391, Scheme.Hom.appLE, RingHom.comp_apply, CommRingCat.hom_comp]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.formallyUnramified_algebraMap, ← key]
  exact RingHom.FormallyUnramified.comp hfu (RingHom.FormallyUnramified.of_surjective hgs)

end AuxNs2063

theorem AuxNs2063 : auxDef_10274 := by
  intro hB R K _ _ _ X Z _ t _ _ z _ _ e he
  classical
  have hS := hB.sections' R X t
  have hE := hB.aux_sym_434 R K X t e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ genericPoint X ∈ U ∧
    (c.1 : Set K) = e '' aux_decl_58 U ∧ AuxStruct170 c.1 c.2}, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro c ⟨U, -, -, -, h⟩
    exact h
  · intro W hW
    obtain ⟨x, hx, -⟩ := hB.aux_sym_2001 R X t (W.comap e.toRingHom) (fun a => by
      rw [ValuationSubring.mem_comap]
      show e _ ∈ W
      rw [he]
      exact hW a)
    obtain ⟨U, B, y, hxU, hU, h_step_49234, hch⟩ := hE x
    have hg := AuxNs2063.aux_lem_27281 hxU
    refine ⟨(B, y), ⟨U, hU, hg, h_step_49234, hch⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' aux_decl_58 U := by rw [← h_step_49234]; exact hb
    obtain ⟨s, hs, rfl⟩ := hb'
    have h1 := hx.1 (((hS U hg).2.1 s).1 hs x hxU)
    rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
    exact h1
  · intro W c hc c' hc' h_step_37944 h_step_40228 b hb
    obtain ⟨U, hU, hg, h_step_49234, -⟩ := hc
    obtain ⟨U', hU', hg', h_step_55550, -⟩ := hc'
    have sub : ∀ {V : X.Opens} {B : Subalgebra R K}, (B : Set K) = e '' aux_decl_58 V →
        (B : Set K) ⊆ W → aux_decl_58 V ⊆ W.comap e.toRingHom := fun h_step_36524 h_step_41714 s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]
      exact h_step_41714 (AuxNs2063.aux_lem_40 e h_step_36524 hs)
    obtain ⟨x, hxU, hx, -⟩ :=
      AuxNs2063.eq_of_scheme_lem_360 t hB.aux_sym_2001 hB.sections' hU hg _ (sub h_step_49234 h_step_37944)
    obtain ⟨x', h_step_10222, hx', hu'⟩ :=
      AuxNs2063.eq_of_scheme_lem_360 t hB.aux_sym_2001 hB.sections' hU' hg' _ (sub h_step_55550 h_step_40228)
    have h_step_3955 : x ∈ U' := (hu' x hx) ▸ h_step_10222
    have hb2 : b ∈ e '' aux_decl_58 U' := by rw [← h_step_55550]; exact hb
    obtain ⟨s', hs', rfl⟩ := hb2
    have h_step_52445 := ((hS U' hg').2.1 s').1 hs' x h_step_3955
    obtain ⟨s, hs, hs0, hsi, hss⟩ := ((hS U hg).2.2 hU).1 x hxU s' h_step_52445
    refine ⟨e s, AuxNs2063.aux_lem_40 e h_step_49234 hs, ?_, ?_⟩
    · apply AuxNs2063.aux_lem_65
      · exact h_step_37944 (AuxNs2063.aux_lem_40 e h_step_49234 hs)
      · have h1 := hx.1 hsi
        rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
        simpa using h1
      · simpa using hs0
    · rw [← map_mul]
      exact AuxNs2063.aux_lem_40 e h_step_49234 hss
  · rintro c ⟨U, hU, hg, h_step_49234, -⟩
    exact ⟨AuxNs2063.small c.1 _, fun f hf P hP h_step_48520 => hf P hP h_step_48520,
      AuxNs2063.aux_sym_4975 t z e he hB.aux_sym_2001 hB.sections' hU hg c.1 h_step_49234⟩

end aux_sym_5167.AuxNs2369
