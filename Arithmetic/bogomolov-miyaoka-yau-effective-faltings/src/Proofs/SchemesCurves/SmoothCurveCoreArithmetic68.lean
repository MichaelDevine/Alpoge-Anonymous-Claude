import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs830

section
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def coreArithmeticDef_68 (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem schemes_curves_prop_lem_1224 (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    coreArithmeticDef_68 (K := K) d b s = coreArithmeticDef_68 d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold coreArithmeticDef_68
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def ext (d : Derivation O B B) (x : K) : K :=
  coreArithmeticDef_68 d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem schemes_curves_eq_lem_3964 (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = coreArithmeticDef_68 d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact schemes_curves_prop_lem_1224 d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem mvpoly_poly_exists_lem_126 (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem convex_measure_mem_lem_96 (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := mvpoly_poly_exists_lem_126 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := mvpoly_poly_exists_lem_126 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, schemes_curves_eq_lem_3964 d _ _ (mul_ne_zero hs ht), schemes_curves_eq_lem_3964 d _ _ hs, schemes_curves_eq_lem_3964 d _ _ ht]
  unfold coreArithmeticDef_68
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem schemes_curves_eq_lem_1622 (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := mvpoly_poly_exists_lem_126 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := mvpoly_poly_exists_lem_126 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, schemes_curves_eq_lem_3964 d _ _ (mul_ne_zero hs ht), schemes_curves_eq_lem_3964 d _ _ hs, schemes_curves_eq_lem_3964 d _ _ ht]
  unfold coreArithmeticDef_68
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem schemes_curves_eq_lem_1782 (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := schemes_curves_eq_lem_3964 (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold coreArithmeticDef_68; simp

end

end SchemesCurvesNs830

namespace SchemesCurvesNs830

theorem schemes_curves_mem_of_val_lem_2 {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have sum_eq_lem_636 : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem sum_eq_lem_636 (sub_mem h2 (mul_mem hf h1))

theorem schemes_curves_eq_lem_270 {L N : Type} [Field L] [AddCommGroup N] [Module L N] (complexAnalyticDef_62 : L → N)
    (hD : ∀ x y, complexAnalyticDef_62 (x * y) = x • complexAnalyticDef_62 y + y • complexAnalyticDef_62 x) (ω : N) (s f core_arithmetic_eq_lem_10620 polynomial_rings_prop_lem_664 h_step_hyp_41868 : L) (hs : s ≠ 0)
    (h1 : complexAnalyticDef_62 (s * f) = h_step_hyp_41868 • ω) (h2 : complexAnalyticDef_62 s = core_arithmetic_eq_lem_10620 • ω) (h3 : h_step_hyp_41868 = s * polynomial_rings_prop_lem_664 + f * core_arithmetic_eq_lem_10620) :
    complexAnalyticDef_62 f = polynomial_rings_prop_lem_664 • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem schemes_curves_eq_zero_lem_104 (M : ArtinGaloisNs80) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have h_step_hyp_45578 : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact polynomial_rings_eq_lem_1442 ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, schemes_curves_eq_lem_3964 d _ _ h_step_hyp_45578]; unfold coreArithmeticDef_68; simp

def prodDef_38 (M : ArtinGaloisNs80) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := convex_measure_mem_lem_96 d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, schemes_curves_eq_lem_1622, schemes_curves_eq_zero_lem_104]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := schemes_curves_eq_zero_lem_104 M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [schemes_curves_eq_lem_1622]; rfl

theorem matrixDef_808 (M : ArtinGaloisNs80) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (h_step_hyp_40716 : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ prodDef_38 M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with h_step_hyp_27284
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [h_step_hyp_27284, ← map_inv₀]; exact hP _
  have val_fld_2436 : prodDef_38 M B d (a • x) ∈ P := by
    have h : prodDef_38 M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := schemes_curves_eq_lem_1782 d ⟨_, hx⟩
    rw [h]; exact h_step_hyp_40716 (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (h_step_hyp_40716 hx)
  · have e2 : prodDef_38 M B d x = u⁻¹ * prodDef_38 M B d (a • x) := by
      have h_le_hyp_8266 : prodDef_38 M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_le_hyp_8266, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui val_fld_2436

end SchemesCurvesNs830

theorem SchemesCurvesNs830 : IsPolynomialRingsEqPred1104 := by
  intro h_step_hyp_27448 hCF hComp hCA h_step_hyp_20206 M Γ z c hc h_mem_hyp_452 hz
  obtain ⟨h_eq_hyp_7502, h_step_hyp_35344, het⟩ := M.atlas.artin_galois_eq_lem_7100 c hc
  have := h_eq_hyp_7502
  obtain ⟨d, core_arithmetic_eq_lem_3242, h_le_hyp_12744⟩ := hCF M.O c.1 ⟨c.2, h_step_hyp_35344⟩ het
  set δ := SchemesCurvesNs830.prodDef_38 M c.1 d with h_step_hyp_59250
  have h_step_hyp_56482 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    SchemesCurvesNs830.schemes_curves_eq_lem_1782 d ⟨x, hx⟩
  have h_mem_hyp_4350 : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [h_step_hyp_56482 x hx]; exact (d _).2
  have h_ne_zero_hyp_66 : δ z.1 = 1 := by rw [hz, h_step_hyp_56482 _ h_step_hyp_35344, core_arithmetic_eq_lem_3242]; rfl
  have h_mem_hyp_2402 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have h_step_hyp_46810 : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (h_le_hyp_12744 b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [h_step_hyp_56482 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := SchemesCurvesNs830.mvpoly_poly_exists_lem_126 (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine SchemesCurvesNs830.schemes_curves_eq_lem_270 (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (h_step_hyp_46810 s) ?_
    · rw [e]; exact h_step_hyp_46810 b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP h_step_hyp_40716 f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := h_step_hyp_27448 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.val_fld_3698
      hA.fraction
    have h_eq_hyp_2550 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (SchemesCurvesNs830.matrixDef_808 M c.1 d P hP h_step_hyp_40716 x a ha hax).1
    obtain ⟨s, hs, core_arithmetic_eq_lem_15176, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := (hW P h_eq_hyp_2550).1 f hf
    obtain ⟨a, ha, convex_measure_prop_lem_1812⟩ := (hmem s).1 hs
    obtain ⟨a', ha', h_step_hyp_57008⟩ := (hmem (s * f)).1 polynomial_rings_eq_of_mvpoly_poly_lem_1140
    exact SchemesCurvesNs830.schemes_curves_mem_of_val_lem_2 δ P f s hf core_arithmetic_eq_lem_15176 (SchemesCurvesNs830.matrixDef_808 M c.1 d P hP h_step_hyp_40716 s a ha convex_measure_prop_lem_1812).2
      (SchemesCurvesNs830.matrixDef_808 M c.1 d P hP h_step_hyp_40716 _ a' ha' h_step_hyp_57008).2
  have h_cont_hyp_150 := ((h_step_hyp_20206 M Γ).2.2.2.2 c hc h_mem_hyp_452).1
  have h_exp_le_hyp_62 : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, core_arithmetic_eq_lem_15176, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := h_cont_hyp_150 f hf
    exact SchemesCurvesNs830.schemes_curves_mem_of_val_lem_2 δ Γ.V f s hf core_arithmetic_eq_lem_15176 (h_mem_hyp_452 (h_mem_hyp_4350 s hs)) (h_mem_hyp_452 (h_mem_hyp_4350 _ polynomial_rings_eq_of_mvpoly_poly_lem_1140))
  have h_lt_hyp_894 := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.combinatorics_graph_eq_lem_462).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (h_step_hyp_20206 M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (h_exp_le_hyp_62 _ hg))) hx1
  let h_step_hyp_32296 : Γ.V → Γ.V := fun f => ⟨δ f.1, h_exp_le_hyp_62 f.1 f.2⟩
  have h_deriv_hyp_20 : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (h_step_hyp_32296 f) = Γ.ρ (h_step_hyp_32296 g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : h_step_hyp_32296 f - h_step_hyp_32296 g = ⟨δ (f - g).1, h_exp_le_hyp_62 _ (f - g).2⟩ := Subtype.ext (by simp [h_step_hyp_32296, map_sub])
    rw [e, h_lt_hyp_894]; exact hlt _ (f - g).2 ((h_lt_hyp_894 _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (h_step_hyp_32296 (Function.surjInv Γ.combinatorics_graph_eq_lem_462 y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (h_step_hyp_32296 f) := fun f => h_deriv_hyp_20 _ _ (Function.surjInv_eq Γ.combinatorics_graph_eq_lem_462 _)
  have h_step_hyp_35392 : ∀ f g, h_step_hyp_32296 (f + g) = h_step_hyp_32296 f + h_step_hyp_32296 g := fun f g => Subtype.ext (by simp [h_step_hyp_32296])
  have h_step_hyp_24010 : ∀ f g, h_step_hyp_32296 (f * g) = f * h_step_hyp_32296 g + g * h_step_hyp_32296 f := fun f g =>
    Subtype.ext (by simp [h_step_hyp_32296, Derivation.leibniz])
  have h_step_hyp_23898 : h_step_hyp_32296 1 = 0 := Subtype.ext (by simp [h_step_hyp_32296])
  have h_step_hyp_32448 : ∀ a : M.O, h_step_hyp_32296 ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [h_step_hyp_32296, h_mem_hyp_2402])
  let matrixLinearDef_724 : Derivation M.PolynomialRingsStruct14 Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.combinatorics_graph_eq_lem_462 x
        obtain ⟨g, rfl⟩ := Γ.combinatorics_graph_eq_lem_462 y
        rw [← map_add, hr, hr, hr, h_step_hyp_35392, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.combinatorics_graph_eq_lem_462 x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, h_step_hyp_24010, h_step_hyp_32448, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, h_step_hyp_23898, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.combinatorics_graph_eq_lem_462 x
        obtain ⟨g, rfl⟩ := Γ.combinatorics_graph_eq_lem_462 y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, h_step_hyp_24010, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, h_mem_hyp_452 h_step_hyp_35344⟩ := Subtype.ext hz
  have h_step_hyp_59136 : matrixLinearDef_724 (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : h_step_hyp_32296 z = 1 := Subtype.ext (by simp [h_step_hyp_32296, h_ne_zero_hyp_66])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := matrixLinearDef_724.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, h_step_hyp_59136] at e
    exact one_ne_zero e.symm
  have h_log_hyp_276 : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ ⟨x, h_mem_hyp_452 hx⟩) =
      Γ.ρ (h_step_hyp_32296 ⟨x, h_mem_hyp_452 hx⟩) • KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, h_mem_hyp_452 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.PolynomialRingsStruct14 Γ.L).comp (algebraMap M.O M.PolynomialRingsStruct14)).toAlgebra
    have : IsScalarTower M.O M.PolynomialRingsStruct14 Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.PolynomialRingsStruct14 c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.PolynomialRingsStruct14 c.1 Γ.L) (h_le_hyp_12744 ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (h_step_hyp_32296 ⟨x, h_mem_hyp_452 hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (h_step_hyp_56482 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨h_step_hyp_32296 f, rfl, ?_⟩
    obtain ⟨s, hs, core_arithmetic_eq_lem_15176, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := h_cont_hyp_150 f.1 f.2
    have hS : Γ.ρ ⟨s, h_mem_hyp_452 hs⟩ ≠ 0 := by rw [Ne, h_lt_hyp_894]; simp [core_arithmetic_eq_lem_15176]
    refine SchemesCurvesNs830.schemes_curves_eq_lem_270 (KaehlerDifferential.D M.PolynomialRingsStruct14 Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, h_mem_hyp_452 hs⟩) (Γ.ρ f) (Γ.ρ (h_step_hyp_32296 ⟨s, h_mem_hyp_452 hs⟩))
      (Γ.ρ (h_step_hyp_32296 f)) (Γ.ρ (h_step_hyp_32296 ⟨s * f.1, h_mem_hyp_452 polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩)) hS ?_ (h_log_hyp_276 s hs) ?_
    · rw [← map_mul]; exact h_log_hyp_276 _ polynomial_rings_eq_of_mvpoly_poly_lem_1140
    · rw [← map_mul, ← map_mul, ← map_add, ← h_step_hyp_24010]; rfl
  exact ⟨δ, h_ne_zero_hyp_66, hK, h3, h4, h5⟩

end Arithmetic2.SmoothCurve
