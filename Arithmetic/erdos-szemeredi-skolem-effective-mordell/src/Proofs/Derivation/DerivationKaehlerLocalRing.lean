import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5866

section
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def aux_decl_310 (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem aux_sym_8109 (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    aux_decl_310 (K := K) d b s = aux_decl_310 d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold aux_decl_310
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def ext (d : Derivation O B B) (x : K) : K :=
  aux_decl_310 d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem alg_hom_eq_of_derivation_lem_38 (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = aux_decl_310 d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact aux_sym_8109 d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem aux_sym_4111 (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem aux_eq_lem_2460 (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := aux_sym_4111 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := aux_sym_4111 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, alg_hom_eq_of_derivation_lem_38 d _ _ (mul_ne_zero hs ht), alg_hom_eq_of_derivation_lem_38 d _ _ hs, alg_hom_eq_of_derivation_lem_38 d _ _ ht]
  unfold aux_decl_310
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_289 (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := aux_sym_4111 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := aux_sym_4111 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, alg_hom_eq_of_derivation_lem_38 d _ _ (mul_ne_zero hs ht), alg_hom_eq_of_derivation_lem_38 d _ _ hs, alg_hom_eq_of_derivation_lem_38 d _ _ ht]
  unfold aux_decl_310
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem aux_lem_14575 (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := alg_hom_eq_of_derivation_lem_38 (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold aux_decl_310; simp

end

end AuxNs5866

namespace AuxNs5866

theorem mem_of_derivation_lem_45 {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have aux_sym_2891 : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem aux_sym_2891 (sub_mem h2 (mul_mem hf h1))

theorem aux_eq_lem_1204 {L N : Type} [Field L] [AddCommGroup N] [Module L N] (aux_sym_4596 : L → N)
    (hD : ∀ x y, aux_sym_4596 (x * y) = x • aux_sym_4596 y + y • aux_sym_4596 x) (ω : N) (s f aux_sym_4711 aux_sym_3724 h_step_36941 : L) (hs : s ≠ 0)
    (h1 : aux_sym_4596 (s * f) = h_step_36941 • ω) (h2 : aux_sym_4596 s = aux_sym_4711 • ω) (h3 : h_step_36941 = s * aux_sym_3724 + f * aux_sym_4711) :
    aux_sym_4596 f = aux_sym_3724 • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem alg_hom_eq_zero_of_derivation_subalgebra_lem (M : AuxNs400) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have aux_sym_2439 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have h_step_40234 : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact aux_sym_2439 ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, alg_hom_eq_of_derivation_lem_38 d _ _ h_step_40234]; unfold aux_decl_310; simp

def auxDef_3681 (M : AuxNs400) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := aux_eq_lem_2460 d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, eq_of_derivation_lem_289, alg_hom_eq_zero_of_derivation_subalgebra_lem]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := alg_hom_eq_zero_of_derivation_subalgebra_lem M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [eq_of_derivation_lem_289]; rfl

theorem aux_sym_9348 (M : AuxNs400) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (h_step_35973 : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ auxDef_3681 M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with h_step_24134
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [h_step_24134, ← map_inv₀]; exact hP _
  have aux_sym_4104 : auxDef_3681 M B d (a • x) ∈ P := by
    have h : auxDef_3681 M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := aux_lem_14575 d ⟨_, hx⟩
    rw [h]; exact h_step_35973 (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (h_step_35973 hx)
  · have e2 : auxDef_3681 M B d x = u⁻¹ * auxDef_3681 M B d (a • x) := by
      have h_step_29665 : auxDef_3681 M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_step_29665, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui aux_sym_4104

end AuxNs5866

theorem AuxNs5866 : auxDef_9446 := by
  intro h_step_24275 hCF hComp hCA h_step_17875 M Γ z c hc h_step_5169 hz
  obtain ⟨h_step_43002, h_step_31160, het⟩ := M.atlas.aux_sym_7565 c hc
  have := h_step_43002
  obtain ⟨d, aux_sym_1538, h_step_45764⟩ := hCF M.O c.1 ⟨c.2, h_step_31160⟩ het
  set δ := AuxNs5866.auxDef_3681 M c.1 d with h_step_52427
  have h_step_49986 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    AuxNs5866.aux_lem_14575 d ⟨x, hx⟩
  have h_step_55748 : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [h_step_49986 x hx]; exact (d _).2
  have h_step_1962 : δ z.1 = 1 := by rw [hz, h_step_49986 _ h_step_31160, aux_sym_1538]; rfl
  have h_step_31048 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have h_step_41356 : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (h_step_45764 b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [h_step_49986 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := AuxNs5866.aux_sym_4111 (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine AuxNs5866.aux_eq_lem_1204 (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (h_step_41356 s) ?_
    · rw [e]; exact h_step_41356 b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP h_step_35973 f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := h_step_24275 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.fld_1644
      hA.fraction
    have h_step_14678 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (AuxNs5866.aux_sym_9348 M c.1 d P hP h_step_35973 x a ha hax).1
    obtain ⟨s, hs, aux_sym_6589, aux_sym_9274⟩ := (hW P h_step_14678).1 f hf
    obtain ⟨a, ha, aux_sym_10975⟩ := (hmem s).1 hs
    obtain ⟨a', ha', h_step_50455⟩ := (hmem (s * f)).1 aux_sym_9274
    exact AuxNs5866.mem_of_derivation_lem_45 δ P f s hf aux_sym_6589 (AuxNs5866.aux_sym_9348 M c.1 d P hP h_step_35973 s a ha aux_sym_10975).2
      (AuxNs5866.aux_sym_9348 M c.1 d P hP h_step_35973 _ a' ha' h_step_50455).2
  have h_step_32086 := ((h_step_17875 M Γ).2.2.2.2 c hc h_step_5169).1
  have h_step_29830 : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, aux_sym_6589, aux_sym_9274⟩ := h_step_32086 f hf
    exact AuxNs5866.mem_of_derivation_lem_45 δ Γ.V f s hf aux_sym_6589 (h_step_5169 (h_step_55748 s hs)) (h_step_5169 (h_step_55748 _ aux_sym_9274))
  have h_step_22640 := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.aux_sym_1139).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (h_step_17875 M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (h_step_29830 _ hg))) hx1
  let h_step_28473 : Γ.V → Γ.V := fun f => ⟨δ f.1, h_step_29830 f.1 f.2⟩
  have h_step_40688 : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (h_step_28473 f) = Γ.ρ (h_step_28473 g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : h_step_28473 f - h_step_28473 g = ⟨δ (f - g).1, h_step_29830 _ (f - g).2⟩ := Subtype.ext (by simp [h_step_28473, map_sub])
    rw [e, h_step_22640]; exact hlt _ (f - g).2 ((h_step_22640 _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (h_step_28473 (Function.surjInv Γ.aux_sym_1139 y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (h_step_28473 f) := fun f => h_step_40688 _ _ (Function.surjInv_eq Γ.aux_sym_1139 _)
  have h_step_31199 : ∀ f g, h_step_28473 (f + g) = h_step_28473 f + h_step_28473 g := fun f g => Subtype.ext (by simp [h_step_28473])
  have h_step_21279 : ∀ f g, h_step_28473 (f * g) = f * h_step_28473 g + g * h_step_28473 f := fun f g =>
    Subtype.ext (by simp [h_step_28473, Derivation.leibniz])
  have h_step_21180 : h_step_28473 1 = 0 := Subtype.ext (by simp [h_step_28473])
  have h_step_28599 : ∀ a : M.O, h_step_28473 ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [h_step_28473, h_step_31048])
  let aux_sym_5214 : Derivation M.auxDef_206 Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.aux_sym_1139 x
        obtain ⟨g, rfl⟩ := Γ.aux_sym_1139 y
        rw [← map_add, hr, hr, hr, h_step_31199, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.aux_sym_1139 x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, h_step_21279, h_step_28599, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, h_step_21180, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.aux_sym_1139 x
        obtain ⟨g, rfl⟩ := Γ.aux_sym_1139 y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, h_step_21279, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, h_step_5169 h_step_31160⟩ := Subtype.ext hz
  have h_step_52327 : aux_sym_5214 (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : h_step_28473 z = 1 := Subtype.ext (by simp [h_step_28473, h_step_1962])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := aux_sym_5214.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, h_step_52327] at e
    exact one_ne_zero e.symm
  have h_step_27821 : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ ⟨x, h_step_5169 hx⟩) =
      Γ.ρ (h_step_28473 ⟨x, h_step_5169 hx⟩) • KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, h_step_5169 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.auxDef_206 Γ.L).comp (algebraMap M.O M.auxDef_206)).toAlgebra
    have : IsScalarTower M.O M.auxDef_206 Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.auxDef_206 c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.auxDef_206 c.1 Γ.L) (h_step_45764 ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (h_step_28473 ⟨x, h_step_5169 hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (h_step_49986 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨h_step_28473 f, rfl, ?_⟩
    obtain ⟨s, hs, aux_sym_6589, aux_sym_9274⟩ := h_step_32086 f.1 f.2
    have hS : Γ.ρ ⟨s, h_step_5169 hs⟩ ≠ 0 := by rw [Ne, h_step_22640]; simp [aux_sym_6589]
    refine AuxNs5866.aux_eq_lem_1204 (KaehlerDifferential.D M.auxDef_206 Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, h_step_5169 hs⟩) (Γ.ρ f) (Γ.ρ (h_step_28473 ⟨s, h_step_5169 hs⟩))
      (Γ.ρ (h_step_28473 f)) (Γ.ρ (h_step_28473 ⟨s * f.1, h_step_5169 aux_sym_9274⟩)) hS ?_ (h_step_27821 s hs) ?_
    · rw [← map_mul]; exact h_step_27821 _ aux_sym_9274
    · rw [← map_mul, ← map_mul, ← map_add, ← h_step_21279]; rfl
  exact ⟨δ, h_step_1962, hK, h3, h4, h5⟩

end aux_sym_5167.AuxNs2369
