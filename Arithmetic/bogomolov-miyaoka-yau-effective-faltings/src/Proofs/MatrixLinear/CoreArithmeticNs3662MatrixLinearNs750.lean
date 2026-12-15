import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace MatrixLinearNs2030

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def MatrixLinearNs750 (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem MatrixLinearNs750.polynomial_rings_eq_lem_82 {x y : Module.End k V} (hy : MatrixLinearNs750 y) : MatrixLinearNs750 (x * y) := by
  unfold MatrixLinearNs750 at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem MatrixLinearNs750.core_arithmetic_eq_lem_72 {x y : Module.End k V} (hx : MatrixLinearNs750 x) : MatrixLinearNs750 (x * y) := by
  unfold MatrixLinearNs750 at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem MatrixLinearNs750.add {x y : Module.End k V} (hx : MatrixLinearNs750 x) (hy : MatrixLinearNs750 y) :
    MatrixLinearNs750 (x + y) := by
  unfold MatrixLinearNs750 at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem MatrixLinearNs750.mvpoly_poly_eq_lem_14 {x : Module.End k V} (hx : MatrixLinearNs750 x) : MatrixLinearNs750 (-x) := by
  unfold MatrixLinearNs750 at *
  rw [LinearMap.range_neg]
  exact hx

private theorem MatrixLinearNs750.core_arithmetic_prop_lem_12 {x y : Module.End k V} (hx : MatrixLinearNs750 x) (hy : MatrixLinearNs750 y) :
    MatrixLinearNs750 (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.mvpoly_poly_eq_lem_14

private theorem matrix_linear_prop_of_submodule_lem_100 {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    MatrixLinearNs750 (z * f * q) := by
  unfold MatrixLinearNs750
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem matrix_linear_eq_of_submodule_lem_84 (hT : SubmoduleStruct26) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    artinGaloisDef_1542 x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem matrix_linear_eq_lem_12438 (hT : SubmoduleStruct26) {x y : Module.End k V} (hx : MatrixLinearNs750 x) (hy : MatrixLinearNs750 y) :
    artinGaloisDef_1542 (x + y) = artinGaloisDef_1542 x + artinGaloisDef_1542 y := by
  unfold MatrixLinearNs750 at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [matrix_linear_eq_of_submodule_lem_84 hT _ hxy, matrix_linear_eq_of_submodule_lem_84 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    matrix_linear_eq_of_submodule_lem_84 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem matrix_linear_eq_lem_10054 (hT : SubmoduleStruct26) {x : Module.End k V} (hx : MatrixLinearNs750 x) :
    artinGaloisDef_1542 (-x) = -artinGaloisDef_1542 x := by
  unfold MatrixLinearNs750 at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [matrix_linear_eq_of_submodule_lem_84 hT _ hn, matrix_linear_eq_of_submodule_lem_84 hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem matrix_linear_eq_lem_10820 (hT : SubmoduleStruct26) {x y : Module.End k V} (hx : MatrixLinearNs750 x) (hy : MatrixLinearNs750 y) :
    artinGaloisDef_1542 (x - y) = artinGaloisDef_1542 x - artinGaloisDef_1542 y := by
  rw [sub_eq_add_neg, matrix_linear_eq_lem_12438 hT hx hy.mvpoly_poly_eq_lem_14, matrix_linear_eq_lem_10054 hT hy, ← sub_eq_add_neg]

private theorem matrix_linear_eq_lem_234 (hT : SubmoduleStruct26) {x y : Module.End k V} (hy : MatrixLinearNs750 y) :
    artinGaloisDef_1542 (x * y) = artinGaloisDef_1542 (y * x) := by
  unfold MatrixLinearNs750 at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [matrix_linear_eq_of_submodule_lem_84 hT _ h1, matrix_linear_eq_of_submodule_lem_84 hT _ h2]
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

private theorem matrix_linear_eq_zero_lem_1718 (hT : SubmoduleStruct26) {x y : Module.End k V}
    (h : MatrixLinearNs750 x ∨ MatrixLinearNs750 y) :
    MatrixLinearNs750 (x * y - y * x) ∧ artinGaloisDef_1542 (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.core_arithmetic_eq_lem_72.core_arithmetic_prop_lem_12 hx.polynomial_rings_eq_lem_82, ?_⟩
    rw [matrix_linear_eq_lem_10820 hT hx.core_arithmetic_eq_lem_72 hx.polynomial_rings_eq_lem_82, matrix_linear_eq_lem_234 hT (x := y) hx, sub_self]
  · refine ⟨hy.polynomial_rings_eq_lem_82.core_arithmetic_prop_lem_12 hy.core_arithmetic_eq_lem_72, ?_⟩
    rw [matrix_linear_eq_lem_10820 hT hy.polynomial_rings_eq_lem_82 hy.core_arithmetic_eq_lem_72, matrix_linear_eq_lem_234 hT hy, sub_self]

private theorem matrix_linear_eq_of_submodule_lem_132 (hT : SubmoduleStruct26) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : MatrixLinearNs750 (φ * p)) :
    IsArtinGaloisExistsPred216 φ ∧ artinGaloisDef_1542 φ = artinGaloisDef_1542 (φ * p) := by
  unfold MatrixLinearNs750 at hr
  have h_mem_hyp_3324 : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have h_step_hyp_29238 : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (h_mem_hyp_3324 u hu)]⟩
  have deriv_coeff_nat_deg_le_lem_6 : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 h_step_hyp_29238 hr deriv_coeff_nat_deg_le_lem_6
  refine ⟨h1, h2.trans ?_⟩
  rw [matrix_linear_eq_of_submodule_lem_84 hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (h_mem_hyp_3324 _ u.2)]

private theorem matrix_linear_prop_of_submodule_lem_20 {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have h_mem_hyp_2990 : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have core_arithmetic_exists_lem_828 : d = 0 := Submodule.disjoint_def.1 hD.disjoint d h_mem_hyp_2990 hd
    subst core_arithmetic_exists_lem_828
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have core_arithmetic_eq_lem_15176 : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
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

private theorem matrix_linear_mem_of_submodule_lem_30 (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ MatrixLinearNs750 (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := matrix_linear_prop_of_submodule_lem_20 hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    matrix_linear_prop_of_submodule_lem_20 (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v core_arithmetic_eq_lem_15176 => Submodule.projection_apply_left hA ⟨v, core_arithmetic_eq_lem_15176⟩,
    Submodule.projection_apply_mem hB, fun v core_arithmetic_eq_lem_15176 => Submodule.projection_apply_left hB ⟨v, core_arithmetic_eq_lem_15176⟩, ?_⟩
  unfold MatrixLinearNs750
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have core_arithmetic_eq_lem_15176 := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, supp_coeff_le_of_mvpoly_poly_lem_80, core_arithmetic_eq_lem_15176]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have val_prod_le_lem_4 : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have zmodDef_48 : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, val_prod_le_lem_4, htd]
    abel
  rw [zmodDef_48]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem matrix_linear_eq_zero_lem_80 (hT : SubmoduleStruct26) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (core_arithmetic_eq_lem_3266 : t * g * t = g * t)
    (hε : MatrixLinearNs750 (e + t - 1)) :
    MatrixLinearNs750 (e * f * e * g - e * g * e * f) ∧ artinGaloisDef_1542 (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have witt_subspace_eq_zero_lem_174 : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, core_arithmetic_eq_lem_3266]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, witt_subspace_eq_zero_lem_174, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := matrix_linear_eq_zero_lem_1718 hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.core_arithmetic_eq_lem_72)
  obtain ⟨r2, t2⟩ := matrix_linear_eq_zero_lem_1718 hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.core_arithmetic_eq_lem_72)
  obtain ⟨matrix_linear_le_lem_238, matrix_linear_le_lem_2088⟩ := matrix_linear_eq_zero_lem_1718 hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.core_arithmetic_eq_lem_72)
  refine ⟨(r1.add r2.core_arithmetic_eq_lem_72).add matrix_linear_le_lem_238, ?_⟩
  rw [matrix_linear_eq_lem_12438 hT (r1.add r2.core_arithmetic_eq_lem_72) matrix_linear_le_lem_238, matrix_linear_eq_lem_12438 hT r1 r2.core_arithmetic_eq_lem_72, mul_neg_one,
    matrix_linear_eq_lem_10054 hT r2, t1, t2, matrix_linear_le_lem_2088]
  simp

private theorem matrix_linear_eq_lem_9894 (hT : SubmoduleStruct26) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (artin_galois_eq_lem_6832 : MatrixLinearNs750 ((p - e) * f * e)) (matrix_linear_eq_lem_5466 : MatrixLinearNs750 ((p - e) * g * e))
    (h_step_hyp_4032 : MatrixLinearNs750 (e * f * e * g - e * g * e * f)) :
    artinGaloisDef_1542 ((p * f * p * g - p * g * p * f) * e) = artinGaloisDef_1542 (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have h_lt_hyp_420 : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have h_step_hyp_26094 : MatrixLinearNs750 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    matrix_linear_eq_lem_5466.polynomial_rings_eq_lem_82.core_arithmetic_prop_lem_12 matrix_linear_eq_lem_5466.core_arithmetic_eq_lem_72
  have c1 : artinGaloisDef_1542 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [matrix_linear_eq_lem_10820 hT matrix_linear_eq_lem_5466.polynomial_rings_eq_lem_82 matrix_linear_eq_lem_5466.core_arithmetic_eq_lem_72, matrix_linear_eq_lem_234 hT matrix_linear_eq_lem_5466,
      ← matrix_linear_eq_lem_234 hT (x := f * e) matrix_linear_eq_lem_5466]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, h_lt_hyp_420]
    rw [h1, h2, matrix_linear_eq_lem_234 hT matrix_linear_eq_lem_5466, sub_self]
  have h_step_hyp_33680 : MatrixLinearNs750 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    artin_galois_eq_lem_6832.core_arithmetic_eq_lem_72.core_arithmetic_prop_lem_12 artin_galois_eq_lem_6832.polynomial_rings_eq_lem_82
  have c2 : artinGaloisDef_1542 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [matrix_linear_eq_lem_10820 hT artin_galois_eq_lem_6832.core_arithmetic_eq_lem_72 artin_galois_eq_lem_6832.polynomial_rings_eq_lem_82, matrix_linear_eq_lem_234 hT (x := e * g) artin_galois_eq_lem_6832,
      ← matrix_linear_eq_lem_234 hT (x := g * e) artin_galois_eq_lem_6832]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, h_lt_hyp_420]
    rw [h1, h2, matrix_linear_eq_lem_234 hT artin_galois_eq_lem_6832, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, h_lt_hyp_420]
  obtain ⟨h_eq_hyp_9602, matrix_linear_eq_lem_12938⟩ := matrix_linear_eq_zero_lem_1718 hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl artin_galois_eq_lem_6832)
  rw [← h3] at h_eq_hyp_9602 matrix_linear_eq_lem_12938
  have h_step_hyp_63134 : MatrixLinearNs750 ((e * f * e * g - e * g * e * f) * e) := h_step_hyp_4032.core_arithmetic_eq_lem_72
  have c0 : artinGaloisDef_1542 ((e * f * e * g - e * g * e * f) * e) = artinGaloisDef_1542 (e * f * e * g - e * g * e * f) := by
    rw [← matrix_linear_eq_lem_234 hT h_step_hyp_4032]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, matrix_linear_eq_lem_12438 hT ((h_step_hyp_63134.add h_step_hyp_26094).add h_step_hyp_33680) h_eq_hyp_9602, matrix_linear_eq_lem_12438 hT (h_step_hyp_63134.add h_step_hyp_26094) h_step_hyp_33680,
    matrix_linear_eq_lem_12438 hT h_step_hyp_63134 h_step_hyp_26094, c0, c1, c2, matrix_linear_eq_lem_12938]
  simp

end MatrixLinearNs2030

open MatrixLinearNs2030 in
theorem matrix_linear_eq_lem_7672 : IsArtinGaloisEqPred1140 := by
  intro hT k V _ _ _ A B p f g h_step_hyp_53576 hpid _ _ hfB hgB hfg h_eq_hyp_7034 h_nat_deg_le_hyp_114
  obtain ⟨CoreArithmeticNs2910, _, hfA⟩ := h_eq_hyp_7034
  obtain ⟨IsComplexAnalyticEqPred180, _, hgA⟩ := h_nat_deg_le_hyp_114
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, h_step_hyp_44916, h_step_hyp_20112, h_step_hyp_23630, h_step_hyp_5294, hε⟩ := matrix_linear_mem_of_submodule_lem_30 A B
  have hee : e * e = e := LinearMap.ext fun v => h_step_hyp_20112 _ (h_step_hyp_44916 v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (h_step_hyp_44916 v)
  have hep : e * p = p := LinearMap.ext fun v => h_step_hyp_20112 _ (h_step_hyp_53576 v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => h_step_hyp_5294 _ (hfB _ (h_step_hyp_23630 v))
  have core_arithmetic_eq_lem_3266 : t * g * t = g * t := LinearMap.ext fun v => h_step_hyp_5294 _ (hgB _ (h_step_hyp_23630 v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have abs_exists_lem_270 : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, h_step_hyp_20112 a ha, sub_self]
  have norm_le_lem_972 : MatrixLinearNs750 ((1 - p) * f * p) := matrix_linear_prop_of_submodule_lem_100 hkp h_step_hyp_53576 hfA
  have polynomial_rings_eq_lem_3886 : MatrixLinearNs750 ((1 - p) * g * p) := matrix_linear_prop_of_submodule_lem_100 hkp h_step_hyp_53576 hgA
  have artin_galois_eq_lem_6832 : MatrixLinearNs750 ((p - e) * f * e) := matrix_linear_prop_of_submodule_lem_100 abs_exists_lem_270 h_step_hyp_44916 hfA
  have matrix_linear_eq_lem_5466 : MatrixLinearNs750 ((p - e) * g * e) := matrix_linear_prop_of_submodule_lem_100 abs_exists_lem_270 h_step_hyp_44916 hgA
  have h_step_hyp_50786 : MatrixLinearNs750 ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact norm_le_lem_972.polynomial_rings_eq_lem_82.core_arithmetic_prop_lem_12 polynomial_rings_eq_lem_3886.polynomial_rings_eq_lem_82
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (h_step_hyp_53576 _) (h_step_hyp_53576 _)
  show IsArtinGaloisExistsPred216 (p * f * p * g - p * g * p * f) ∧ artinGaloisDef_1542 (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, matrix_linear_mem_lem_1702⟩ := matrix_linear_eq_of_submodule_lem_132 hT hpid hφA h_step_hyp_50786
  refine ⟨hfin, ?_⟩
  have step : artinGaloisDef_1542 ((p * f * p * g - p * g * p * f) * p) =
      artinGaloisDef_1542 ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← matrix_linear_eq_lem_234 hT (x := e) h_step_hyp_50786]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨h_step_hyp_4032, witt_subspace_eq_zero_lem_174⟩ := matrix_linear_eq_zero_lem_80 hT hfg' htf core_arithmetic_eq_lem_3266 hε
  rw [matrix_linear_mem_lem_1702, step, matrix_linear_eq_lem_9894 hT hee hep artin_galois_eq_lem_6832 matrix_linear_eq_lem_5466 h_step_hyp_4032, witt_subspace_eq_zero_lem_174]

end Arithmetic2.CoreArithmeticNs3662
