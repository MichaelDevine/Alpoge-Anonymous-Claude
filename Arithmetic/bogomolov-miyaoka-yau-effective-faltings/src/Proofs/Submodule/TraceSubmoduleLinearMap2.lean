import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace TraceSubmoduleNs2

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def AuxNs1881 (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem AuxNs1881.aux_lem_454 {x y : Module.End k V} (hy : AuxNs1881 y) : AuxNs1881 (x * y) := by
  unfold AuxNs1881 at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem AuxNs1881.aux_lem_129 {x y : Module.End k V} (hx : AuxNs1881 x) : AuxNs1881 (x * y) := by
  unfold AuxNs1881 at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem AuxNs1881.add {x y : Module.End k V} (hx : AuxNs1881 x) (hy : AuxNs1881 y) :
    AuxNs1881 (x + y) := by
  unfold AuxNs1881 at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem AuxNs1881.aux_sym_191 {x : Module.End k V} (hx : AuxNs1881 x) : AuxNs1881 (-x) := by
  unfold AuxNs1881 at *
  rw [LinearMap.range_neg]
  exact hx

private theorem AuxNs1881.aux_sym_60 {x y : Module.End k V} (hx : AuxNs1881 x) (hy : AuxNs1881 y) :
    AuxNs1881 (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.aux_sym_191

private theorem of_submodule_lem_42 {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    AuxNs1881 (z * f * q) := by
  unfold AuxNs1881
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem trace_linear_map_eq_of_submodule_lem_5 (hT : traceSubmoduleLinearMapDef) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    traceLinearMapDef_3 x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem aux_eq_lem_14669 (hT : traceSubmoduleLinearMapDef) {x y : Module.End k V} (hx : AuxNs1881 x) (hy : AuxNs1881 y) :
    traceLinearMapDef_3 (x + y) = traceLinearMapDef_3 x + traceLinearMapDef_3 y := by
  unfold AuxNs1881 at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [trace_linear_map_eq_of_submodule_lem_5 hT _ hxy, trace_linear_map_eq_of_submodule_lem_5 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    trace_linear_map_eq_of_submodule_lem_5 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem aux_eq_lem_11873 (hT : traceSubmoduleLinearMapDef) {x : Module.End k V} (hx : AuxNs1881 x) :
    traceLinearMapDef_3 (-x) = -traceLinearMapDef_3 x := by
  unfold AuxNs1881 at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [trace_linear_map_eq_of_submodule_lem_5 hT _ hn, trace_linear_map_eq_of_submodule_lem_5 hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem aux_eq_lem_12723 (hT : traceSubmoduleLinearMapDef) {x y : Module.End k V} (hx : AuxNs1881 x) (hy : AuxNs1881 y) :
    traceLinearMapDef_3 (x - y) = traceLinearMapDef_3 x - traceLinearMapDef_3 y := by
  rw [sub_eq_add_neg, aux_eq_lem_14669 hT hx hy.aux_sym_191, aux_eq_lem_11873 hT hy, ← sub_eq_add_neg]

private theorem aux_eq_lem_302 (hT : traceSubmoduleLinearMapDef) {x y : Module.End k V} (hy : AuxNs1881 y) :
    traceLinearMapDef_3 (x * y) = traceLinearMapDef_3 (y * x) := by
  unfold AuxNs1881 at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [trace_linear_map_eq_of_submodule_lem_5 hT _ h1, trace_linear_map_eq_of_submodule_lem_5 hT _ h2]
  let Y : ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) →ₗ[k] ↥(LinearMap.range y) :=
    (y.domRestrict _).codRestrict _ (fun v => LinearMap.mem_range_self y v)
  let X : ↥(LinearMap.range y) →ₗ[k] ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) :=
    (x.domRestrict _).codRestrict _ (fun v => Submodule.mem_sup_right (Submodule.mem_map_of_mem v.2))
  have e1 : (x * y).restrict (p := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (q := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (fun v _ => h1 (LinearMap.mem_range_self (x * y) v)) = X ∘ₗ Y := rfl
  have e2 : (y * x).restrict (p := LinearMap.range y) (q := LinearMap.range y)
      (fun v _ => h2 (LinearMap.mem_range_self (y * x) v)) = Y ∘ₗ X := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

private theorem aux_eq_zero_lem_2163 (hT : traceSubmoduleLinearMapDef) {x y : Module.End k V}
    (h : AuxNs1881 x ∨ AuxNs1881 y) :
    AuxNs1881 (x * y - y * x) ∧ traceLinearMapDef_3 (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.aux_lem_129.aux_sym_60 hx.aux_lem_454, ?_⟩
    rw [aux_eq_lem_12723 hT hx.aux_lem_129 hx.aux_lem_454, aux_eq_lem_302 hT (x := y) hx, sub_self]
  · refine ⟨hy.aux_lem_454.aux_sym_60 hy.aux_lem_129, ?_⟩
    rw [aux_eq_lem_12723 hT hy.aux_lem_454 hy.aux_lem_129, aux_eq_lem_302 hT hy, sub_self]

private theorem eq_of_submodule_lem_54 (hT : traceSubmoduleLinearMapDef) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : AuxNs1881 (φ * p)) :
    linearMapDef_57 φ ∧ traceLinearMapDef_3 φ = traceLinearMapDef_3 (φ * p) := by
  unfold AuxNs1881 at hr
  have h_step_43301 : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have h_step_25830 : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (h_step_43301 u hu)]⟩
  have aux_sym_5406 : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 h_step_25830 hr aux_sym_5406
  refine ⟨h1, h2.trans ?_⟩
  rw [trace_linear_map_eq_of_submodule_lem_5 hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (h_step_43301 _ u.2)]

private theorem of_submodule_lem_10 {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have h_step_38701 : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have aux_sym_6653 : d = 0 := Submodule.disjoint_def.1 hD.disjoint d h_step_38701 hd
    subst aux_sym_6653
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have aux_sym_6589 : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : b ∈ A ⊓ B ⊔ X := by rw [hX.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.1 hb'
    have hxB : x ∈ B := by
      have : x = (c + x) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hb hc.2
    have : a + (c + x) + d = (a + c) + (x + d) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem _ ha hc.1)
      (Submodule.add_mem_sup ⟨hxB, hx⟩ hd)

private theorem eq_of_submodule_lem_15 (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ AuxNs1881 (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := of_submodule_lem_10 hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    of_submodule_lem_10 (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v aux_sym_6589 => Submodule.projection_apply_left hA ⟨v, aux_sym_6589⟩,
    Submodule.projection_apply_mem hB, fun v aux_sym_6589 => Submodule.projection_apply_left hB ⟨v, aux_sym_6589⟩, ?_⟩
  unfold AuxNs1881
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have aux_sym_6589 := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, aux_sym_7917⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, aux_sym_7917, aux_sym_6589]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have aux_sym_8993 : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have aux_sym_1515 : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, aux_sym_8993, htd]
    abel
  rw [aux_sym_1515]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem aux_eq_zero_lem_169 (hT : traceSubmoduleLinearMapDef) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (aux_sym_1552 : t * g * t = g * t)
    (hε : AuxNs1881 (e + t - 1)) :
    AuxNs1881 (e * f * e * g - e * g * e * f) ∧ traceLinearMapDef_3 (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have aux_sym_6647 : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, aux_sym_1552]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, aux_sym_6647, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := aux_eq_zero_lem_2163 hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.aux_lem_129)
  obtain ⟨r2, t2⟩ := aux_eq_zero_lem_2163 hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.aux_lem_129)
  obtain ⟨aux_sym_1252, aux_sym_9222⟩ := aux_eq_zero_lem_2163 hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.aux_lem_129)
  refine ⟨(r1.add r2.aux_lem_129).add aux_sym_1252, ?_⟩
  rw [aux_eq_lem_14669 hT (r1.add r2.aux_lem_129) aux_sym_1252, aux_eq_lem_14669 hT r1 r2.aux_lem_129, mul_neg_one,
    aux_eq_lem_11873 hT r2, t1, t2, aux_sym_9222]
  simp

private theorem aux_eq_lem_11681 (hT : traceSubmoduleLinearMapDef) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (aux_sym_7270 : AuxNs1881 ((p - e) * f * e)) (aux_sym_4448 : AuxNs1881 ((p - e) * g * e))
    (h_step_3547 : AuxNs1881 (e * f * e * g - e * g * e * f)) :
    traceLinearMapDef_3 ((p * f * p * g - p * g * p * f) * e) = traceLinearMapDef_3 (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have h_step_10810 : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have h_step_23067 : AuxNs1881 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    aux_sym_4448.aux_lem_454.aux_sym_60 aux_sym_4448.aux_lem_129
  have c1 : traceLinearMapDef_3 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [aux_eq_lem_12723 hT aux_sym_4448.aux_lem_454 aux_sym_4448.aux_lem_129, aux_eq_lem_302 hT aux_sym_4448,
      ← aux_eq_lem_302 hT (x := f * e) aux_sym_4448]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, h_step_10810]
    rw [h1, h2, aux_eq_lem_302 hT aux_sym_4448, sub_self]
  have h_step_29663 : AuxNs1881 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    aux_sym_7270.aux_lem_129.aux_sym_60 aux_sym_7270.aux_lem_454
  have c2 : traceLinearMapDef_3 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [aux_eq_lem_12723 hT aux_sym_7270.aux_lem_129 aux_sym_7270.aux_lem_454, aux_eq_lem_302 hT (x := e * g) aux_sym_7270,
      ← aux_eq_lem_302 hT (x := g * e) aux_sym_7270]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, h_step_10810]
    rw [h1, h2, aux_eq_lem_302 hT aux_sym_7270, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, h_step_10810]
  obtain ⟨h_step_54811, aux_sym_10146⟩ := aux_eq_zero_lem_2163 hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl aux_sym_7270)
  rw [← h3] at h_step_54811 aux_sym_10146
  have h_step_55913 : AuxNs1881 ((e * f * e * g - e * g * e * f) * e) := h_step_3547.aux_lem_129
  have c0 : traceLinearMapDef_3 ((e * f * e * g - e * g * e * f) * e) = traceLinearMapDef_3 (e * f * e * g - e * g * e * f) := by
    rw [← aux_eq_lem_302 hT h_step_3547]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, aux_eq_lem_14669 hT ((h_step_55913.add h_step_23067).add h_step_29663) h_step_54811, aux_eq_lem_14669 hT (h_step_55913.add h_step_23067) h_step_29663,
    aux_eq_lem_14669 hT h_step_55913 h_step_23067, c0, c1, c2, aux_sym_10146]
  simp

end TraceSubmoduleNs2

open TraceSubmoduleNs2 in
theorem aux_lem_18053 : auxDef_7486 := by
  intro hT k V _ _ _ A B p f g h_step_47421 hpid _ _ hfB hgB hfg h_step_40416 h_step_53399
  obtain ⟨aux_sym_7879, _, hfA⟩ := h_step_40416
  obtain ⟨aux_sym_5957, _, hgA⟩ := h_step_53399
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, h_step_39651, h_step_17795, h_step_20935, h_step_4651, hε⟩ := eq_of_submodule_lem_15 A B
  have hee : e * e = e := LinearMap.ext fun v => h_step_17795 _ (h_step_39651 v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (h_step_39651 v)
  have hep : e * p = p := LinearMap.ext fun v => h_step_17795 _ (h_step_47421 v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => h_step_4651 _ (hfB _ (h_step_20935 v))
  have aux_sym_1552 : t * g * t = g * t := LinearMap.ext fun v => h_step_4651 _ (hgB _ (h_step_20935 v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have aux_sym_5302 : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, h_step_17795 a ha, sub_self]
  have aux_sym_8801 : AuxNs1881 ((1 - p) * f * p) := of_submodule_lem_42 hkp h_step_47421 hfA
  have aux_sym_5923 : AuxNs1881 ((1 - p) * g * p) := of_submodule_lem_42 hkp h_step_47421 hgA
  have aux_sym_7270 : AuxNs1881 ((p - e) * f * e) := of_submodule_lem_42 aux_sym_5302 h_step_39651 hfA
  have aux_sym_4448 : AuxNs1881 ((p - e) * g * e) := of_submodule_lem_42 aux_sym_5302 h_step_39651 hgA
  have h_step_44971 : AuxNs1881 ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact aux_sym_8801.aux_lem_454.aux_sym_60 aux_sym_5923.aux_lem_454
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (h_step_47421 _) (h_step_47421 _)
  show linearMapDef_57 (p * f * p * g - p * g * p * f) ∧ traceLinearMapDef_3 (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, aux_sym_6778⟩ := eq_of_submodule_lem_54 hT hpid hφA h_step_44971
  refine ⟨hfin, ?_⟩
  have step : traceLinearMapDef_3 ((p * f * p * g - p * g * p * f) * p) =
      traceLinearMapDef_3 ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← aux_eq_lem_302 hT (x := e) h_step_44971]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨h_step_3547, aux_sym_6647⟩ := aux_eq_zero_lem_169 hT hfg' htf aux_sym_1552 hε
  rw [aux_sym_6778, step, aux_eq_lem_11681 hT hee hep aux_sym_7270 aux_sym_4448 h_step_3547, aux_sym_6647]

end aux_sym_5167.AuxNs6291
