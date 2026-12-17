module
public import Proofs.Derivation.DerivationMatrixDet9

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def linearMapFinsetSumDef_7 (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem sum_eq_lem_421 [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem finrank_linear_map_lt_lem [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def aux_decl_52 {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu aux_sym_6589 := ⟨H.add_mem hu.1 aux_sym_6589.1, fun x hx => by simp [hu.2 x hx, aux_sym_6589.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem aux_sym_3634 {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ aux_decl_52 H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem le_of_submodule_linear_map_lem {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    aux_decl_52 H B ≤ H := fun _ hu => hu.1

theorem submodule_eq_lem_23 {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem eq_of_derivation_lem_616 (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem eq_of_derivation_lem_46 (f g : ι → K) (v h : Derivation ℚ K K) :
    aux_sym_6468 f g ⁅v, h⁆ = v (aux_sym_6468 f g h) - h (aux_sym_6468 f g v) + derivationSumDef_16 f g v h := by
  simp only [aux_sym_6468, derivationSumDef_16]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => eq_of_derivation_lem_616 (f i) (g i) v h

def derivationLinearMapDef_11 (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def linearMapDef_3 (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def derivationLinearMapDef_2 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := linearMapFinsetSumDef_7 g ∘ₗ derivationLinearMapDef_11 f

theorem eq_of_derivation_lem_357 (f g : ι → K) (v : Derivation ℚ K K) : derivationLinearMapDef_2 f g v = aux_sym_6468 f g v := rfl

def derivationLinearMapFinsetDef (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (derivationSumDef_16 f g)
    (fun v w h => by
      simp only [derivationSumDef_16, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [derivationSumDef_16, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [derivationSumDef_16, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [derivationSumDef_16, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem eq_of_derivation_lem_172 (f g : ι → K) (v h : Derivation ℚ K K) :
    derivationLinearMapFinsetDef f g v h = derivationSumDef_16 f g v h := rfl

theorem eq_of_derivation_lem_530 (f g : ι → K) (v h : Derivation ℚ K K) : derivationLinearMapFinsetDef f g h v = -derivationLinearMapFinsetDef f g v h := by
  simp only [eq_of_derivation_lem_172, derivationSumDef_16, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def derivationSubmoduleLinearMapDef_2 (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (derivationLinearMapDef_2 f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem iff_of_derivation_lem_19 {x : Derivation ℚ K K} : x ∈ derivationSubmoduleLinearMapDef_2 W f g ↔ x ∈ W ∧ aux_sym_6468 f g x = 0 := by
  simp [derivationSubmoduleLinearMapDef_2, Submodule.mem_inf, LinearMap.mem_ker, eq_of_derivation_lem_357]

theorem eq_of_derivation_lem_788 (bracket : derivationDef_72) {x y : Derivation ℚ K K} (hx : x ∈ derivationSubmoduleLinearMapDef_2 W f g)
    (hy : y ∈ derivationSubmoduleLinearMapDef_2 W f g) : aux_sym_6468 f g ⁅x, y⁆ = derivationLinearMapFinsetDef f g x y :=
  bracket K ι f g x y (iff_of_derivation_lem_19.1 hx).2 (iff_of_derivation_lem_19.1 hy).2

theorem mem_of_derivation_lem_56 (bracket : derivationDef_72) (hW : derivationSubmoduleDef W) {x y : Derivation ℚ K K}
    (hx : x ∈ derivationSubmoduleLinearMapDef_2 W f g) (hy : y ∈ derivationSubmoduleLinearMapDef_2 W f g) (hxy : derivationLinearMapFinsetDef f g x y = 0) :
    ⁅x, y⁆ ∈ derivationSubmoduleLinearMapDef_2 W f g :=
  iff_of_derivation_lem_19.2 ⟨hW x (iff_of_derivation_lem_19.1 hx).1 y (iff_of_derivation_lem_19.1 hy).1,
    by rw [eq_of_derivation_lem_788 bracket hx hy, hxy]⟩

theorem aux_lem_32671 (bracket : derivationDef_72) (hW : derivationSubmoduleDef W) :
    derivationSubmoduleDef (aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g)) := by
  intro u hu x hx
  rw [aux_sym_3634] at hu hx ⊢
  have h_step_54074 := mem_of_derivation_lem_56 bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨h_step_54074, fun y hy => ?_⟩
  have hxy := mem_of_derivation_lem_56 bracket hW hx.1 hy (hx.2 y hy)
  have huy := mem_of_derivation_lem_56 bracket hW hu.1 hy (hu.2 y hy)
  rw [← eq_of_derivation_lem_788 bracket h_step_54074 hy, lie_lie, ← eq_of_derivation_lem_357, map_sub, eq_of_derivation_lem_357,
    eq_of_derivation_lem_357, eq_of_derivation_lem_788 bracket hu.1 hxy, eq_of_derivation_lem_788 bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem eq_zero_of_derivation_lem_53 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, h_step_144, aux_sym_6589⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have h_step_738 : v ∈ derivationSubmoduleLinearMapDef_2 W f g := iff_of_derivation_lem_19.2 ⟨h_step_144, by
    simp only [aux_sym_6468, aux_sym_6589, sum_eq_lem_421, hi₀, mul_one, sub_self]⟩
  have h := (aux_sym_3634.1 hu).2 v h_step_738
  rw [eq_of_derivation_lem_172, derivationSumDef_16] at h
  simp only [hdu, aux_sym_6589, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, sum_eq_lem_421, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem finrank_card_lt_lem {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g)) ∧
      finrank K (aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g)) < Fintype.card ι := by
  classical
  let R := aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g)
  let S := LinearMap.ker (linearMapFinsetSumDef_7 g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (derivationLinearMapDef_11 f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (iff_of_derivation_lem_19.1 (aux_sym_3634.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivationLinearMapDef_11 f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (iff_of_derivation_lem_19.1 (aux_sym_3634.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, eq_zero_of_derivation_lem_53 hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (finrank_linear_map_lt_lem i₀ (by simp [linearMapFinsetSumDef_7, Pi.single_apply, hi₀]))⟩

theorem finrank_card_le_of_derivation_lem {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ derivationSubmoduleLinearMapDef_2 W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (linearMapFinsetSumDef_7 g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (derivationLinearMapDef_11 f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (iff_of_derivation_lem_19.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (linearMapDef_3 g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [linearMapDef_3, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivationLinearMapDef_11 f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : linearMapDef_3 g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (iff_of_derivation_lem_19.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := finrank_linear_map_lt_lem (φ := linearMapFinsetSumDef_7 g) i₀ (by simp [linearMapFinsetSumDef_7, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := finrank_linear_map_lt_lem (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem det_ne_zero_lem (bracket : derivationDef_72) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ derivationSubmoduleLinearMapDef_2 W f g)
    (hdisj : Disjoint (aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g)) C)
    (hsup : derivationSubmoduleLinearMapDef_2 W f g ≤ aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (h_step_26873 : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => aux_sym_6468 f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => h_step_26873 ▸ Submodule.subset_span (Set.mem_range_self a)
  intro aux_sym_6395
  obtain ⟨z, hz, h_step_52167⟩ := Matrix.exists_vecMul_eq_zero_iff.2 aux_sym_6395
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', derivationLinearMapFinsetDef f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * aux_sym_6468 f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun h_step_52167 a'
    calc derivationLinearMapFinsetDef f g (∑ a, z a • h a) (h a') = ∑ a, z a * derivationLinearMapFinsetDef f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * aux_sym_6468 f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [eq_of_derivation_lem_788 bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have h_step_35780 : C ≤ LinearMap.ker (derivationLinearMapFinsetDef f g (∑ a, z a • h a)) :=
    h_step_26873 ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f g) (derivationLinearMapFinsetDef f g) := by
    refine aux_sym_3634.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, eq_of_derivation_lem_530 f g r, (aux_sym_3634.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (h_step_35780 hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end aux_sym_5167.V.aux_sym_6479.aux_sym_66.System

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_5167.V.aux_sym_6479.aux_sym_66.System

theorem aux_lem_8848 : derivationDef_72 := by
  intro K ι _ _ _ f g v h aux_sym_6589 hh
  rw [eq_of_derivation_lem_46, aux_sym_6589, hh, map_zero, map_zero, sub_zero, zero_add]

theorem aux_lem_14748 : auxDef_5653 := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨h_step_20973, h_step_42775⟩ := finrank_card_lt_lem hi₀ hsurj hinj
  set H := derivationSubmoduleLinearMapDef_2 W f g
  set R := aux_decl_52 H (derivationLinearMapFinsetDef f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have h_step_34840 : C ≤ H := Submodule.map_subtype_le H q
  have h_step_2868 : R ≤ H := le_of_submodule_linear_map_lem H _
  have h_step_29359 : H ≤ W := fun x hx => (iff_of_derivation_lem_19.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, aux_sym_4921, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR aux_sym_4921
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨h_step_48911, h_step_2584⟩ := finrank_card_le_of_derivation_lem hi₀ hinj h_step_34840
  obtain ⟨e, h_step_39866, he⟩ := hsurj (Pi.single i₀ 1)
  have h_step_48508 : aux_sym_6468 f g e = 1 := by
    simp only [aux_sym_6468, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [aux_sym_6468] at h_step_48508
  let h_step_33566 := Module.finBasis K R
  let aux_sym_10347 := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => h_step_33566 a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => aux_sym_10347 a
  have hu : Submodule.span K (Set.range u) = R := submodule_eq_lem_23 h_step_33566
  have hw : Submodule.span K (Set.range w) = C := submodule_eq_lem_23 aux_sym_10347
  have h_step_7966 : ∀ a, u a ∈ R := fun a => (h_step_33566 a).2
  have h_step_22649 : ∀ a, w a ∈ C := fun a => (aux_sym_10347 a).2
  have h_step_34674 : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [h_step_2868 (h_step_7966 a), h_step_34840 (h_step_22649 a)]
  have h_step_19172 : LinearIndependent K u := h_step_33566.linearIndependent.map' R.subtype R.ker_subtype
  have h_step_13543 : LinearIndependent K w := aux_sym_10347.linearIndependent.map' C.subtype C.ker_subtype
  have h_step_18353 : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have h_step_55364 : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (iff_of_derivation_lem_19.1 (sup_le h_step_2868 h_step_34840 hx)).2
    rw [← eq_of_derivation_lem_357, map_smul, eq_of_derivation_lem_357, h_step_48508, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, h_step_42775, h_step_2584, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h_step_19172.sum_type h_step_13543 (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [h_step_18353, Set.range_const]
    exact h_step_55364
  · rw [Set.Sum.elim_range, Submodule.span_union, h_step_18353, Set.range_const]
    refine le_antisymm (sup_le (sup_le (h_step_2868.trans h_step_29359) (h_step_34840.trans h_step_29359))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 h_step_39866))) fun x hx => ?_
    have hxH : x - aux_sym_6468 f g x • e ∈ H := iff_of_derivation_lem_19.2 ⟨W.sub_mem hx (W.smul_mem _ h_step_39866), by
      rw [← eq_of_derivation_lem_357, map_sub, map_smul, eq_of_derivation_lem_357, eq_of_derivation_lem_357, h_step_48508, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨aux_sym_6468 f g x, rfl⟩ : aux_sym_6468 f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show derivationSubmoduleDef (Submodule.span K (Set.range u))
    rw [hu]
    exact aux_lem_32671 bracket hW
  · intro x
    exact (iff_of_derivation_lem_19.1 (h_step_34674 x)).2
  · show aux_sym_6468 f g e ≠ 0
    rw [h_step_48508]
    exact one_ne_zero
  · intro a x
    exact (eq_of_derivation_lem_788 bracket (h_step_2868 (h_step_7966 a)) (h_step_34674 x)).trans ((aux_sym_3634.1 (h_step_7966 a)).2 _ (h_step_34674 x))
  · exact det_ne_zero_lem bracket h_step_34840 hdisj hsup h_step_13543 hw

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
