import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

section AuxNs1830

variable {B G : Type} [TopologicalSpace B] [Group G]

private def AuxNs6868 (_ : nhdsDef_3) (K : B → B → G) (_ : auxDef_7880 K) (F : Type) [MulAction G F] [Nonempty F] :
    Type := B × F

variable (hC : nhdsDef_3) (K : B → B → G) (hK : auxDef_7880 K)

private def AuxNs6868.mk {F : Type} [MulAction G F] [Nonempty F] (x : B) (f : F) : AuxNs6868 hC K hK F := (x, f)

@[instance_reducible]
private def auxDef_5858 (F : Type) [MulAction G F] [Nonempty F] : TopologicalSpace (AuxNs6868 hC K hK F) :=
  Classical.choose (hC B G F K hK)

attribute [local instance] auxDef_5858

private lemma aux_lem_14497 (F : Type) [MulAction G F] [Nonempty F] :
    IsCoveringMap (fun p : AuxNs6868 hC K hK F => p.1) :=
  (Classical.choose_spec (hC B G F K hK)).1

private lemma nhds_eq_lem_5 {F : Type} [MulAction G F] [Nonempty F] (p : AuxNs6868 hC K hK F) :
    𝓝 p = map (fun x => AuxNs6868.mk hC K hK x (K p.1 x • p.2)) (𝓝 p.1) :=
  (Classical.choose_spec (hC B G F K hK)).2 p.1 p.2

private lemma continuous_lem_175 {F F' : Type} [MulAction G F] [Nonempty F] [MulAction G F'] [Nonempty F']
    (h : F → F') (hh : ∀ (g : G) f, h (g • f) = g • h f) :
    Continuous fun p : AuxNs6868 hC K hK F => AuxNs6868.mk hC K hK p.1 (h p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  rw [nhds_eq_lem_5, nhds_eq_lem_5, tendsto_map'_iff]
  exact tendsto_map.congr fun x => (congrArg (Prod.mk x) (hh _ _)).symm

@[instance_reducible]
private def auxDef_9826 : MulAction G (AuxNs6868 hC K hK G) where
  smul g p := (p.1, p.2 * g⁻¹)
  one_smul p := by
    show (p.1, p.2 * 1⁻¹) = p
    simp only [inv_one, mul_one]
    rfl
  mul_smul g g' p := by
    show (p.1, p.2 * (g * g')⁻¹) = (p.1, p.2 * g'⁻¹ * g⁻¹)
    simp [mul_inv_rev, mul_assoc]

attribute [local instance] auxDef_9826

end AuxNs1830

private abbrev auxDef_10934 (n : ℕ) : Type := {y : AuxStruct22 n // Function.Injective y}

private lemma aux_injective_lem_43 (n : ℕ) : IsOpen {y : AuxStruct22 n | Function.Injective y} := by
  have h : {y : AuxStruct22 n | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

attribute [local instance] auxDef_5858 auxDef_9826

variable {n : ℕ} (hC : nhdsDef_3) (B : SubgroupFinsetStruct n) (K : auxDef_10934 n → auxDef_10934 n → B.G)
  (hK : auxDef_7880 K)

private def cardDef_70 (j : ℕ) : AuxNs1691 n where
  E := AuxNs6868 hC K hK (B.G ⧸ B.N j)
  q p := p.1.1
  deg := (B.N j).index
  deg_pos := Nat.pos_of_ne_zero (B.residual.1 j).2.index_ne_zero
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (aux_injective_lem_43 n) (fun p => p.1.2)
    (aux_lem_14497 hC K hK _)
  card y hy := by
    have := (B.residual.1 j).2
    have h : (fun p : AuxNs6868 hC K hK (B.G ⧸ B.N j) => p.1.1) ⁻¹' {y} =
        range (fun f : B.G ⧸ B.N j => AuxNs6868.mk hC K hK ⟨y, hy⟩ f) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (Subtype.ext hp.symm) rfl⟩
      · rintro ⟨f, rfl⟩
        rfl
    have hinj : Function.Injective fun f : B.G ⧸ B.N j => AuxNs6868.mk hC K hK ⟨y, hy⟩ f :=
      fun f f' h => congrArg Prod.snd h
    rw [h, hinj.encard_range, ENat.card_eq_coe_natCard]
    rfl

private lemma aux_injective_lem_210 :
    AuxNs186 B.G (fun p : AuxNs6868 hC K hK B.G => p.1.1) {y : AuxStruct22 n | Function.Injective y} where
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (aux_injective_lem_43 n) (fun p => p.1.2)
    (aux_lem_14497 hC K hK _)
  cont g := continuous_lem_175 hC K hK (fun f => f * g⁻¹) fun k f => mul_assoc k f g⁻¹
  inv _ _ := rfl
  surj x hx := ⟨AuxNs6868.mk hC K hK ⟨x, hx⟩ 1, rfl⟩
  trans z z' _ h_step_32892 := by
    have h1 : z'.1 = z.1 := Subtype.ext h_step_32892
    refine ⟨z'.2⁻¹ * z.2, Prod.ext h1.symm ?_, fun g hg => ?_⟩
    · show z.2 * (z'.2⁻¹ * z.2)⁻¹ = z'.2
      group
    · have h2 : z.2 * g⁻¹ = z'.2 := congrArg Prod.snd hg
      rw [← h2]
      group

private def subgroupEventuallyNhdsDef (hb : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ b : auxDef_10934 n × ℝ → B.T, (∀ x, AuxNs163 S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧
      ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))) : AuxNs6084 n where
  G := B.G
  E := AuxNs6868 hC K hK B.G
  q p := p.1.1
  principal := aux_injective_lem_210 hC B K hK
  N := B.N
  residual := B.residual
  F := cardDef_70 hC B K hK
  r j p := AuxNs6868.mk hC K hK p.1 (p.2 : B.G ⧸ B.N j)
  quotient j := by
    refine ⟨continuous_lem_175 hC K hK (QuotientGroup.mk : B.G → B.G ⧸ B.N j) fun _ _ => rfl,
      fun p => ?_, fun _ => rfl, fun g e he => ?_⟩
    · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective p.2
      exact ⟨AuxNs6868.mk hC K hK p.1 f, Prod.ext rfl hf⟩
    · have h : ((e.2 * g⁻¹ : B.G) : B.G ⧸ B.N j) = (e.2 : B.G ⧸ B.N j) := congrArg Prod.snd he
      rw [QuotientGroup.eq] at h
      simpa [mul_assoc] using h
  T := B.T
  t₀ := B.low ∅
  c := B.c
  fld_912 := B.fld_912
  aux_sym_5559 := B.aux_sym_5559
  fix S hS hS' := by
    obtain ⟨b, hloc, hper⟩ := hb S hS hS'
    refine ⟨fun p => p.1.2⁻¹ • b (p.1.1, p.2), fun x _ hsep => ?_, fun g e φ => ?_, fun e φ t => ?_⟩
    · have aux_sym_5060 : map (fun y => AuxNs6868.mk hC K hK y (K x.1.1 y • x.1.2)) (𝓝 x.1.1) ×ˢ 𝓝 x.2 =
          map (Prod.map (fun y => AuxNs6868.mk hC K hK y (K x.1.1 y • x.1.2)) id) (𝓝 x.1.1 ×ˢ 𝓝 x.2) := by
        rw [← Filter.prod_map_map_eq', Filter.map_id]
      rw [nhds_prod_eq, nhds_eq_lem_5, aux_sym_5060, eventually_map, ← nhds_prod_eq]
      filter_upwards [hloc (x.1.1, x.2) hsep] with p hp
      show (K x.1.1 p.1 * x.1.2)⁻¹ • b (p.1, p.2) = x.1.2⁻¹ • b (x.1.1, x.2)
      rw [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    · show (e.2 * g⁻¹)⁻¹ • b (e.1, φ) = g • e.2⁻¹ • b (e.1, φ)
      rw [mul_inv_rev, inv_inv, mul_smul]
    · show B.c t (e.2⁻¹ • b (e.1, φ + 2 * Real.pi)) = B.c t (e.2⁻¹ • b (e.1, φ)) + 1
      rw [hper, ← B.aux_sym_2165, B.fld_305]

theorem aux_lem_14322 : AuxNs2294 := by
  intro hB hC hK d
  obtain ⟨B⟩ := hB d
  obtain ⟨K, hKc, h_step_33515⟩ := hK (d + 2) B
  exact ⟨subgroupEventuallyNhdsDef hC B K hKc h_step_33515⟩

end aux_sym_5167.aux_sym_7962.Order
