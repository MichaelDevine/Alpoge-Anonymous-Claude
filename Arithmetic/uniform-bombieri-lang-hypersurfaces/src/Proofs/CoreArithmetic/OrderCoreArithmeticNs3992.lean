import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

section ArtinGaloisNs760

variable {B G : Type} [TopologicalSpace B] [Group G]

private def CoreArithmeticNs3992 (_ : CoreArithmeticStruct136) (K : B → B → G) (_ : IsCoreArithmeticNeZeroPred26 K) (F : Type) [MulAction G F] [Nonempty F] :
    Type := B × F

variable (hC : CoreArithmeticStruct136) (K : B → B → G) (hK : IsCoreArithmeticNeZeroPred26 K)

private def CoreArithmeticNs3992.mk {F : Type} [MulAction G F] [Nonempty F] (x : B) (f : F) : CoreArithmeticNs3992 hC K hK F := (x, f)

@[instance_reducible]
private def coreArithmeticDef_1214 (F : Type) [MulAction G F] [Nonempty F] : TopologicalSpace (CoreArithmeticNs3992 hC K hK F) :=
  Classical.choose (hC B G F K hK)

attribute [local instance] coreArithmeticDef_1214

private lemma core_arithmetic_eq_lem_11192 (F : Type) [MulAction G F] [Nonempty F] :
    IsCoveringMap (fun p : CoreArithmeticNs3992 hC K hK F => p.1) :=
  (Classical.choose_spec (hC B G F K hK)).1

private lemma core_arithmetic_eq_lem_25528 {F : Type} [MulAction G F] [Nonempty F] (p : CoreArithmeticNs3992 hC K hK F) :
    𝓝 p = map (fun x => CoreArithmeticNs3992.mk hC K hK x (K p.1 x • p.2)) (𝓝 p.1) :=
  (Classical.choose_spec (hC B G F K hK)).2 p.1 p.2

private lemma core_arithmetic_eq_of_cont_lem_16 {F F' : Type} [MulAction G F] [Nonempty F] [MulAction G F'] [Nonempty F']
    (h : F → F') (hh : ∀ (g : G) f, h (g • f) = g • h f) :
    Continuous fun p : CoreArithmeticNs3992 hC K hK F => CoreArithmeticNs3992.mk hC K hK p.1 (h p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  rw [core_arithmetic_eq_lem_25528, core_arithmetic_eq_lem_25528, tendsto_map'_iff]
  exact tendsto_map.congr fun x => (congrArg (Prod.mk x) (hh _ _)).symm

@[instance_reducible]
private def coreArithmeticDef_2048 : MulAction G (CoreArithmeticNs3992 hC K hK G) where
  smul g p := (p.1, p.2 * g⁻¹)
  one_smul p := by
    show (p.1, p.2 * 1⁻¹) = p
    simp only [inv_one, mul_one]
    rfl
  mul_smul g g' p := by
    show (p.1, p.2 * (g * g')⁻¹) = (p.1, p.2 * g'⁻¹ * g⁻¹)
    simp [mul_inv_rev, mul_assoc]

attribute [local instance] coreArithmeticDef_2048

end ArtinGaloisNs760

private abbrev InjAbsStruct4 (n : ℕ) : Type := {y : Space2 n // Function.Injective y}

private lemma inj_abs_eq_lem_2 (n : ℕ) : IsOpen {y : Space2 n | Function.Injective y} := by
  have h : {y : Space2 n | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

attribute [local instance] coreArithmeticDef_1214 coreArithmeticDef_2048

variable {n : ℕ} (hC : CoreArithmeticStruct136) (B : CoreArithmeticStruct6 n) (K : InjAbsStruct4 n → InjAbsStruct4 n → B.G)
  (hK : IsCoreArithmeticNeZeroPred26 K)

private def coreArithmeticDef_1284 (j : ℕ) : MatrixLinearNs654 n where
  E := CoreArithmeticNs3992 hC K hK (B.G ⧸ B.N j)
  q p := p.1.1
  deg := (B.N j).index
  deg_pos := Nat.pos_of_ne_zero (B.residual.1 j).2.index_ne_zero
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (inj_abs_eq_lem_2 n) (fun p => p.1.2)
    (core_arithmetic_eq_lem_11192 hC K hK _)
  card y hy := by
    have := (B.residual.1 j).2
    have h : (fun p : CoreArithmeticNs3992 hC K hK (B.G ⧸ B.N j) => p.1.1) ⁻¹' {y} =
        range (fun f : B.G ⧸ B.N j => CoreArithmeticNs3992.mk hC K hK ⟨y, hy⟩ f) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (Subtype.ext hp.symm) rfl⟩
      · rintro ⟨f, rfl⟩
        rfl
    have hinj : Function.Injective fun f : B.G ⧸ B.N j => CoreArithmeticNs3992.mk hC K hK ⟨y, hy⟩ f :=
      fun f f' h => congrArg Prod.snd h
    rw [h, hinj.encard_range, ENat.card_eq_coe_natCard]
    rfl

private lemma inj_abs_eq_lem_20 :
    MatrixLinearNs54 B.G (fun p : CoreArithmeticNs3992 hC K hK B.G => p.1.1) {y : Space2 n | Function.Injective y} where
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (inj_abs_eq_lem_2 n) (fun p => p.1.2)
    (core_arithmetic_eq_lem_11192 hC K hK _)
  cont g := core_arithmetic_eq_of_cont_lem_16 hC K hK (fun f => f * g⁻¹) fun k f => mul_assoc k f g⁻¹
  inv _ _ := rfl
  surj x hx := ⟨CoreArithmeticNs3992.mk hC K hK ⟨x, hx⟩ 1, rfl⟩
  trans z z' _ h_step_hyp_37254 := by
    have h1 : z'.1 = z.1 := Subtype.ext h_step_hyp_37254
    refine ⟨z'.2⁻¹ * z.2, Prod.ext h1.symm ?_, fun g hg => ?_⟩
    · show z.2 * (z'.2⁻¹ * z.2)⁻¹ = z'.2
      group
    · have h2 : z.2 * g⁻¹ = z'.2 := congrArg Prod.snd hg
      rw [← h2]
      group

private def coreArithmeticDef_2222 (hb : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ b : InjAbsStruct4 n × ℝ → B.T, (∀ x, CoreArithmeticNs82 S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧
      ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))) : ConvexMeasureNs1960 n where
  G := B.G
  E := CoreArithmeticNs3992 hC K hK B.G
  q p := p.1.1
  principal := inj_abs_eq_lem_20 hC B K hK
  N := B.N
  residual := B.residual
  F := coreArithmeticDef_1284 hC B K hK
  r j p := CoreArithmeticNs3992.mk hC K hK p.1 (p.2 : B.G ⧸ B.N j)
  quotient j := by
    refine ⟨core_arithmetic_eq_of_cont_lem_16 hC K hK (QuotientGroup.mk : B.G → B.G ⧸ B.N j) fun _ _ => rfl,
      fun p => ?_, fun _ => rfl, fun g e he => ?_⟩
    · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective p.2
      exact ⟨CoreArithmeticNs3992.mk hC K hK p.1 f, Prod.ext rfl hf⟩
    · have h : ((e.2 * g⁻¹ : B.G) : B.G ⧸ B.N j) = (e.2 : B.G ⧸ B.N j) := congrArg Prod.snd he
      rw [QuotientGroup.eq] at h
      simpa [mul_assoc] using h
  T := B.T
  t₀ := B.low ∅
  c := B.c
  val_fld_2056 := B.val_fld_2056
  matrix_eq_lem_1508 := B.matrix_eq_lem_1508
  fix S hS hS' := by
    obtain ⟨b, hloc, hper⟩ := hb S hS hS'
    refine ⟨fun p => p.1.2⁻¹ • b (p.1.1, p.2), fun x _ hsep => ?_, fun g e φ => ?_, fun e φ t => ?_⟩
    · have mvpoly_poly_coeff_eq_lem_106 : map (fun y => CoreArithmeticNs3992.mk hC K hK y (K x.1.1 y • x.1.2)) (𝓝 x.1.1) ×ˢ 𝓝 x.2 =
          map (Prod.map (fun y => CoreArithmeticNs3992.mk hC K hK y (K x.1.1 y • x.1.2)) id) (𝓝 x.1.1 ×ˢ 𝓝 x.2) := by
        rw [← Filter.prod_map_map_eq', Filter.map_id]
      rw [nhds_prod_eq, core_arithmetic_eq_lem_25528, mvpoly_poly_coeff_eq_lem_106, eventually_map, ← nhds_prod_eq]
      filter_upwards [hloc (x.1.1, x.2) hsep] with p hp
      show (K x.1.1 p.1 * x.1.2)⁻¹ • b (p.1, p.2) = x.1.2⁻¹ • b (x.1.1, x.2)
      rw [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    · show (e.2 * g⁻¹)⁻¹ • b (e.1, φ) = g • e.2⁻¹ • b (e.1, φ)
      rw [mul_inv_rev, inv_inv, mul_smul]
    · show B.c t (e.2⁻¹ • b (e.1, φ + 2 * Real.pi)) = B.c t (e.2⁻¹ • b (e.1, φ)) + 1
      rw [hper, ← B.val_exists_lem_30, B.prop_fld_238]

theorem polynomial_rings_eq_lem_3178 : WittSubspaceNs382 := by
  intro hB hC hK d
  obtain ⟨B⟩ := hB d
  obtain ⟨K, hKc, h_le_hyp_9416⟩ := hK (d + 2) B
  exact ⟨coreArithmeticDef_2222 hC B K hKc h_le_hyp_9416⟩

end Arithmetic2.MilnorWood.Order
