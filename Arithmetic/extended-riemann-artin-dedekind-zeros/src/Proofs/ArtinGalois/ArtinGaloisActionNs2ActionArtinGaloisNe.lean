module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs3894
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisActionNs2

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {I : Type} [Fintype I]

variable (V : I → Submodule ℂ W) (hind : iSupIndep V) (htop : ⨆ i, V i = ⊤)

include hind htop in
theorem artin_galois_ne_lem_72 (i : I) :
    IsCompl (LinearMap.range (V i).subtype) (⨆ j, ⨆ (_ : j ≠ i), V j) := by
  rw [Submodule.range_subtype]
  refine ⟨hind i, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← htop]
  refine iSup_le fun j => ?_
  by_cases h : j = i
  · subst h
    exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)

noncomputable def proj (i : I) : W →ₗ[ℂ] V i :=
  LinearMap.linearProjOfIsCompl _ (V i).subtype (V i).injective_subtype
    (artin_galois_ne_lem_72 V hind htop i)

theorem artin_galois_eq_lem_5334 {i : I} {v : W} (core_arithmetic_eq_lem_15176 : v ∈ V i) : proj V hind htop i v = (⟨v, core_arithmetic_eq_lem_15176⟩ : V i) := by
  unfold proj
  exact LinearMap.linearProjOfIsCompl_apply_left (q := ⨆ j, ⨆ (_ : j ≠ i), V j)
    (i := (V i).subtype) (hi := (V i).injective_subtype) (h := artin_galois_ne_lem_72 V hind htop i)
    (x := ⟨v, core_arithmetic_eq_lem_15176⟩)

theorem artin_galois_eq_zero_lem_500 {i j : I} (hij : j ≠ i) {v : W} (core_arithmetic_eq_lem_15176 : v ∈ V j) :
    proj V hind htop i v = 0 := by
  unfold proj
  exact LinearMap.linearProjOfIsCompl_apply_right' (q := ⨆ j, ⨆ (_ : j ≠ i), V j)
    (i := (V i).subtype) (hi := (V i).injective_subtype) (h := artin_galois_ne_lem_72 V hind htop i)
    (x := v) (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hij core_arithmetic_eq_lem_15176))

theorem sum_eq_lem_1470 :
    ∑ i, (V i).subtype ∘ₗ proj V hind htop i = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.id_apply]
  have hw : w ∈ ⨆ i, V i := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction V
    (motive := fun w => (∑ i, (V i).subtype ∘ₗ proj V hind htop i) w = w) hw ?_ ?_ ?_
  · intro j v core_arithmetic_eq_lem_15176
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [artin_galois_eq_lem_5334 V hind htop core_arithmetic_eq_lem_15176]
    · intro i _ hij
      simp [artin_galois_eq_zero_lem_500 V hind htop (Ne.symm hij) core_arithmetic_eq_lem_15176]
    · simp
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy]

noncomputable def sumDef_30 (i : I) (f : W →ₗ[ℂ] W) : V i →ₗ[ℂ] V i :=
  proj V hind htop i ∘ₗ f ∘ₗ (V i).subtype

theorem sum_eq_lem_1802 (f : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W f = ∑ i, LinearMap.trace ℂ (V i) (sumDef_30 V hind htop i f) := by
  conv_lhs => rw [← LinearMap.comp_id f, ← sum_eq_lem_1470 V hind htop]
  rw [show f ∘ₗ ∑ i, (V i).subtype ∘ₗ proj V hind htop i =
      ∑ i, f ∘ₗ ((V i).subtype ∘ₗ proj V hind htop i) from
    LinearMap.ext fun w => by simp [LinearMap.sum_apply], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  rfl

section Action

variable [MulAction H I] (τ : Representation ℂ H W)
  (mvpoly_poly_coeff_eq_lem_106 : ∀ (g : H) (i : I), ∀ v ∈ V i, τ g v ∈ V (g • i))

include mvpoly_poly_coeff_eq_lem_106 in
theorem artin_galois_eq_zero_lem_546 {g : H} {i : I} (hg : g • i ≠ i) :
    sumDef_30 V hind htop i (τ g) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp [sumDef_30, artin_galois_eq_zero_lem_500 V hind htop hg (mvpoly_poly_coeff_eq_lem_106 g i v v.2)]

include mvpoly_poly_coeff_eq_lem_106 in
theorem artin_galois_eq_lem_8576 (x : H) (i : I) (w : W) :
    (proj V hind htop (x • i) (τ x w) : W) = τ x (proj V hind htop i w) := by
  have hw : w ∈ ⨆ j, V j := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction V (motive := fun w =>
    (proj V hind htop (x • i) (τ x w) : W) = τ x (proj V hind htop i w)) hw ?_ ?_ ?_
  · intro j v core_arithmetic_eq_lem_15176
    by_cases h : j = i
    · subst h
      rw [artin_galois_eq_lem_5334 V hind htop (mvpoly_poly_coeff_eq_lem_106 x j v core_arithmetic_eq_lem_15176), artin_galois_eq_lem_5334 V hind htop core_arithmetic_eq_lem_15176]
    · rw [artin_galois_eq_zero_lem_500 V hind htop (fun e => h (MulAction.injective x e)) (mvpoly_poly_coeff_eq_lem_106 x j v core_arithmetic_eq_lem_15176),
        artin_galois_eq_zero_lem_500 V hind htop h core_arithmetic_eq_lem_15176]
      simp
  · simp
  · intro a b ha hb
    simp only [map_add, Submodule.coe_add, ha, hb]

include mvpoly_poly_coeff_eq_lem_106 in
theorem artin_galois_eq_lem_8092 (x g : H) (i : I) :
    LinearMap.trace ℂ (V (x • i)) (sumDef_30 V hind htop (x • i) (τ g)) =
      LinearMap.trace ℂ (V i) (sumDef_30 V hind htop i (τ (x⁻¹ * g * x))) := by
  have hb : ∀ v ∈ V (x • i), τ x⁻¹ v ∈ V i := fun v core_arithmetic_eq_lem_15176 => by
    have := mvpoly_poly_coeff_eq_lem_106 x⁻¹ (x • i) v core_arithmetic_eq_lem_15176
    rwa [inv_smul_smul] at this
  set a : V i →ₗ[ℂ] V (x • i) := (τ x).restrict (mvpoly_poly_coeff_eq_lem_106 x i)
  set b : V (x • i) →ₗ[ℂ] V i := (τ x⁻¹).restrict hb
  have hba : b ∘ₗ a = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show τ x⁻¹ (τ x v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hc : sumDef_30 V hind htop (x • i) (τ g) =
      a ∘ₗ sumDef_30 V hind htop i (τ (x⁻¹ * g * x)) ∘ₗ b := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show (proj V hind htop (x • i) (τ g v) : W) =
      τ x (proj V hind htop i (τ (x⁻¹ * g * x) (τ x⁻¹ v)))
    rw [← artin_galois_eq_lem_8576 V hind htop τ mvpoly_poly_coeff_eq_lem_106]
    congr 2
    show τ g v = (τ x * τ (x⁻¹ * g * x) * τ x⁻¹) v
    rw [← map_mul, ← map_mul]
    congr 2
    group
  rw [hc, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hba,
    LinearMap.id_comp]

variable (i₀ : I)

include mvpoly_poly_coeff_eq_lem_106 in
theorem artin_galois_mem_lem_106 (s : MulAction.stabilizer H i₀) : ∀ v ∈ V i₀, τ s v ∈ V i₀ := by
  intro v core_arithmetic_eq_lem_15176
  have := mvpoly_poly_coeff_eq_lem_106 s i₀ v core_arithmetic_eq_lem_15176
  rwa [MulAction.mem_stabilizer_iff.mp s.2] at this

noncomputable def repDef_6 : Representation ℂ (MulAction.stabilizer H i₀) (V i₀) where
  toFun s := (τ s).restrict (artin_galois_mem_lem_106 V τ mvpoly_poly_coeff_eq_lem_106 i₀ s)
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp
  map_mul' s t := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp [Module.End.mul_apply]

theorem artin_galois_eq_lem_6164 (s : MulAction.stabilizer H i₀) :
    repDef_6 V τ mvpoly_poly_coeff_eq_lem_106 i₀ s = sumDef_30 V hind htop i₀ (τ s) := by
  refine LinearMap.ext fun v => ?_
  exact (artin_galois_eq_lem_5334 V hind htop (artin_galois_mem_lem_106 V τ mvpoly_poly_coeff_eq_lem_106 i₀ s v v.2)).symm

include hind htop in
theorem artin_galois_eq_lem_8644 (matrix_linear_mem_lem_1702 : ∀ i, ∃ x : H, x • i₀ = i) (g : H) :
    τ.character g = combinatorics_graph_prop_lem_596 (MulAction.stabilizer H i₀) (repDef_6 V τ mvpoly_poly_coeff_eq_lem_106 i₀).character g := by
  set S := MulAction.stabilizer H i₀
  set T : I → ℂ := fun i => LinearMap.trace ℂ (V i) (sumDef_30 V hind htop i (τ g))
  have hF : ∀ x : H, ∀ h : x⁻¹ * g * x ∈ S,
      (repDef_6 V τ mvpoly_poly_coeff_eq_lem_106 i₀).character ⟨_, h⟩ = T (x • i₀) := by
    intro x h
    show LinearMap.trace ℂ (V i₀) (repDef_6 V τ mvpoly_poly_coeff_eq_lem_106 i₀ ⟨x⁻¹ * g * x, h⟩) =
        LinearMap.trace ℂ (V (x • i₀)) (sumDef_30 V hind htop (x • i₀) (τ g))
    rw [artin_galois_eq_lem_6164 V hind htop, artin_galois_eq_lem_8092 V hind htop τ mvpoly_poly_coeff_eq_lem_106]
  have hF0 : ∀ x : H, x⁻¹ * g * x ∉ S → T (x • i₀) = 0 := by
    intro x h
    have hg : g • (x • i₀) ≠ x • i₀ := by
      intro e
      apply h
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, e, inv_smul_smul]
    simp only [T, artin_galois_eq_zero_lem_546 V hind htop τ mvpoly_poly_coeff_eq_lem_106 hg, map_zero]
  have hcard : ∀ i : I, (Finset.univ.filter fun x : H => x • i₀ = i).card = Nat.card S := by
    intro i
    obtain ⟨y, rfl⟩ := matrix_linear_mem_lem_1702 i
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x => ⟨y⁻¹ * x.1, by
          rw [MulAction.mem_stabilizer_iff, mul_smul, x.2, inv_smul_smul]⟩
        invFun := fun s => ⟨y * s.1, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun s => Subtype.ext (by simp) }
  have hsum : ∑ x : H, T (x • i₀) = (Nat.card S : ℂ) * ∑ i, T i := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : H => x • i₀), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => T i)
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, hcard, nsmul_eq_mul]
  have hS : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold combinatorics_graph_prop_lem_596
  trans (Nat.card S : ℂ)⁻¹ * ∑ x : H, T (x • i₀)
  · rw [hsum, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]
    exact sum_eq_lem_1802 V hind htop (τ g)
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    exacts [(hF x h).symm, hF0 x h]

include hind mvpoly_poly_coeff_eq_lem_106 in
theorem artin_galois_eq_lem_3056 (hirr : IsRepPropPred2 τ) (coeff_ne_zero_of_val_lem : ∀ i, V i ≠ ⊥) (i : I) :
    ∃ x : H, x • i₀ = i := by
  by_contra hx
  push_neg at hx
  set U := ⨆ x : H, V (x • i₀)
  have hinv : ∀ g : H, ∀ u ∈ U, τ g u ∈ U := by
    intro g u hu
    refine Submodule.iSup_induction _ (motive := fun u => τ g u ∈ U) hu ?_ ?_ ?_
    · intro x v core_arithmetic_eq_lem_15176
      have := mvpoly_poly_coeff_eq_lem_106 g (x • i₀) v core_arithmetic_eq_lem_15176
      rw [smul_smul] at this
      exact Submodule.mem_iSup_of_mem (g * x) this
    · simp
    · intro a b ha hb
      rw [map_add]
      exact U.add_mem ha hb
  have h1 : V i₀ ≤ U := by simpa using le_iSup (fun x : H => V (x • i₀)) 1
  have hU : U = ⊤ := by
    rcases hirr.2 U hinv with h | h
    · exact absurd (eq_bot_iff.mpr (h ▸ h1)) (coeff_ne_zero_of_val_lem i₀)
    · exact h
  have hle : U ≤ ⨆ j, ⨆ (_ : j ≠ i), V j :=
    iSup_le fun x => le_iSup₂_of_le (x • i₀) (hx x) le_rfl
  have hd := (hind i).mono_right hle
  rw [hU, disjoint_top] at hd
  exact coeff_ne_zero_of_val_lem i hd

end Action

end ArtinDedekindLSeries.ArtinGaloisActionNs2
