import Proofs.General.AuxLemmas1477
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe18
import Proofs.Matrix.MatrixFinrankSubmodule50
import Proofs.Matrix.MatrixTraceRingHom5
import Proofs.Matrix.MatrixSubmoduleLinIndepEq9
import Proofs.Padic.PadicMvpolyMatrixEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.Ab
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4958
open aux_sym_9078 (AuxNs196 toR aux_sym_345 aux_sym_822)
open E (AuxStruct297)
open AuxNs2111 (aux_sym_5908)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g : ℕ} {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g} {i : AuxNs196 g ℚ}

lemma eq_of_linear_map_lem_27 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (x : aux_sym_3583 D.n K) : (aux_sym_6249 ρ K x).map φ = ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp only [aux_sym_6249, Fintype.linearCombination_apply, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_smul,
    mul_comm (x _), ← Rat.smul_def, Function.comp_apply, mul_comm (φ _)]
lemma complex_lem_329 (h : Set.InjOn ρ U) : Set.InjOn (aux_sym_6249 ρ ℂ) (aux_sym_13 U) := fun x a z b e => sub_eq_zero.1 (funext fun j =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h (aux_lem_3956.1 (sub_mem a b) φ) U.zero_mem (by
    rw [← eq_of_linear_map_lem_27, map_sub, e, sub_self, map_zero, Matrix.map_zero _ (map_zero φ)])) j)
lemma mem_of_linear_map_lem_10 {W : aux_sym_9078.Lie g} {Y : AuxNs196 g ℝ} (h : Y ∈ aux_sym_9078.aux_sym_4713 W) (φ : ℝ →ₗ[ℚ] ℚ) : Y.map φ ∈ W := by
  induction h using Submodule.span_induction generalizing φ with
  | mem Y h =>
    obtain ⟨A, a, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => ((mul_comm _ _).trans ((φ.map_smul (A i j) 1).symm.trans
      (congrArg φ (Rat.smul_one_eq_cast ℝ _)))).symm) (W.smul_mem (φ 1) a)
  | zero => exact (Matrix.map_zero _ (map_zero φ)).symm ▸ W.zero_mem
  | add Y Z _ _ a b => exact (Matrix.map_add _ (map_add φ) Y Z).symm ▸ W.add_mem (a φ) (b φ)
  | smul c Y _ a => exact a (φ ∘ₗ LinearMap.mulLeft ℚ c)
lemma eq_of_linear_map_lem_40 {Y : AuxNs196 g ℝ} {w : AuxNs196 g ℚ} (h : Commute (toR w) Y) (φ : ℝ →ₗ[ℚ] ℚ) : w * Y.map φ = Y.map φ * w := Matrix.ext fun a b => by
  have := congrArg φ (congrFun (congrFun h.eq a) b)
  simp only [mul_apply, toR, map_apply, mul_comm (Y _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (φ _)] using this
lemma aux_eq_lem_4133 (a b : AuxNs196 g ℚ) : toR (a * b) = toR a * toR b := Matrix.map_mul (f := Rat.castHom ℝ)
lemma aux_lem_906 {w : AuxNs196 g ℚ} (h : ∀ u ∈ U, ρ u * w = w * ρ u) {x} (m : x ∈ aux_sym_4713 U) : Commute (toR w) (aux_sym_6249 ρ ℝ x) :=
  (aux_lem_31391 (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (toR w) ∘ₗ aux_sym_6249 ρ ℝ) (LinearMap.mulRight ℝ (toR w) ∘ₗ aux_sym_6249 ρ ℝ))).2 (fun u a => by
    change toR w * aux_sym_6249 ρ ℝ _ = aux_sym_6249 ρ ℝ _ * toR w
    rw [aux_eq_lem_11698, ← toR, ← aux_eq_lem_4133, ← aux_eq_lem_4133, h u a]) m
def aux_decl_375 (r : Real D U ρ y τ) : aux_sym_9078.Lie g := { U.map ρ with
  lie_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨_, r.1.1.2.1 a p b q, (r.2.2.2.1 a p).2 b q⟩ }
lemma aux_mem_lem_2494 (r : Real D U ρ y τ) {x} (m : x ∈ aux_sym_4713 U) : aux_sym_6249 ρ ℝ x ∈ aux_sym_9078.aux_sym_4713 (aux_decl_375 r) :=
  (aux_lem_31391 (W := (aux_sym_9078.aux_sym_4713 (aux_decl_375 r)).comap (aux_sym_6249 ρ ℝ))).2 (fun u a => Submodule.subset_span ⟨_, ⟨u, a, rfl⟩, (aux_eq_lem_11698 ρ u).symm⟩) m
lemma aux_eq_lem_11964 (r : Real D U ρ y τ) {x} (m : x ∈ aux_sym_4713 U) : aux_sym_822 τ * aux_sym_6249 ρ ℝ x - aux_sym_6249 ρ ℝ x * aux_sym_822 τ = (2 : ℝ) • aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨s, s1, s2⟩ := r.2.2.2.2
  obtain rfl : s = aux_sym_6249 ρ ℝ := LinearMap.ext fun x => (aux_lem_31391 (W := LinearMap.eqLocus s (aux_sym_6249 ρ ℝ))).2
    (fun u _ => (s1 u).trans (aux_eq_lem_11698 ρ u).symm) aux_lem_29828
  exact s2 x m
lemma aux_lem_27770 (l1 : aux_sym_9078.AuxNs382) (r : Real D U ρ y τ) : aux_sym_9078.AuxNs458 (aux_decl_375 r) τ := by
  have aux_sym_10648 := aux_sym_10238 r.1.1.2.2
  refine ⟨⟨r.2.1, ?_, ?_⟩, fun W h => ?_⟩
  · rintro _ ⟨a, p, rfl⟩
    exact (r.2.2.2.1 a p).1
  · rintro _ ⟨a, p, rfl⟩
    rw [toR, ← aux_eq_lem_11698, aux_eq_lem_11964 r (aux_sym_7515 p)]
    exact Submodule.smul_mem _ _ (aux_mem_lem_2494 r (aux_sym_10648 _ (aux_sym_7515 p)))
  rintro _ ⟨a, p, rfl⟩
  refine (r.1.2 (U ⊓ W.toSubmodule.comap ρ) (fun a p b q => ⟨r.1.1.2.1 a p.1 b q.1, show ρ _ ∈ W from
    ((r.2.2.2.1 a p.1).2 b q.1).symm ▸ W.lie_mem p.2 q.2⟩) (fun x m => aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 m.1 φ, show ρ _ ∈ W from
      eq_of_linear_map_lem_27 φ x ▸ mem_of_linear_map_lem_10 (h ⟨aux_mem_lem_2494 r m.1, ?_⟩) φ⟩) p).2
  have e1 := aux_eq_lem_11964 r m.1
  have e2 := congrArg ((2 : ℝ) • ·) (aux_eq_lem_11964 r (aux_sym_10648 _ m.1))
  have j := ((l1 g).1 τ r.2.1).1
  simp only [smul_sub, ← mul_smul_comm, ← smul_mul_assoc _ _ (aux_sym_822 τ), ← e1, aux_eq_lem_12914 r.1.1.1 m.2, map_neg] at e2
  change aux_sym_822 τ * aux_sym_6249 ρ ℝ x + aux_sym_6249 ρ ℝ x * aux_sym_822 τ = 0
  generalize aux_sym_822 τ = J, aux_sym_6249 ρ ℝ x = X at j e2
  have aux_sym_7858 : J * X * J = X := smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc X, j, neg_mul, one_mul, mul_neg, mul_one] at e2
    linear_combination (norm := module) -e2)
  rw [← congrArg (· * J) aux_sym_7858, mul_assoc, j, mul_neg, mul_one, add_neg_cancel]
lemma aux_le_lem_6702 (aux_sym_10256 : F.aux_sym_3740) (h : aux_sym_3254 y U ρ τ i) (d : D.aux_sym_1508 U = U) (m : U ≤ D.aux_decl_364 y) : aux_decl_375 h.re ≤ aux_sym_9078.aux_decl_364 τ := le_sInf fun W w => by
  have r := h.re
  obtain ⟨-, -, ⟨a, a1, a2⟩, aux_sym_6833, -⟩ := aux_sym_10256 D U y r.1.1
  let T := Subalgebra.centralizer ℚ (insert i (ρ '' U))
  let Z := T.toSubmodule ⊓ (Subalgebra.centralizer ℚ (T : Set (AuxNs196 g ℚ))).toSubmodule
  have cm : ∀ w, (∀ u ∈ U, ρ u * w = w * ρ u) → i * w = w * i → Commute (toR w) ((2⁻¹ : ℝ) • aux_sym_822 τ - aux_sym_6249 ρ ℝ a) := fun w p q =>
    ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h.aux_sym_822 a a1 a2) (by
      rintro _ (rfl | rfl)
      exacts [aux_lem_906 p a1, (aux_eq_lem_4133 _ _).symm.trans ((congrArg toR q.symm).trans (aux_eq_lem_4133 _ _))])).smul_right _).sub_right (aux_lem_906 p a1)
  have aux_sym_1028 : ∀ u ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ∀ v ∈ U ⊓ (W.toSubmodule ⊔ Z).comap ρ, ρ (ad D.L ℚ u *ᵥ v) ∈ W := fun u p v q => by
    obtain ⟨s, s1, z, aux_sym_7014, e⟩ := Submodule.mem_sup.1 p.2
    obtain ⟨t, t1, z', aux_sym_619, e'⟩ := Submodule.mem_sup.1 q.2
    have := W.lie_mem s1 t1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq e', sub_lie, lie_sub, lie_sub, show ⁅z, z'⁆ = 0 from sub_eq_zero.2 (aux_sym_619.2 z aux_sym_7014.1),
      show ⁅ρ u, z'⁆ = 0 from sub_eq_zero.2 (aux_sym_619.1 _ (.inr ⟨u, p.1, rfl⟩)), show ⁅z, ρ v⁆ = 0 from
        sub_eq_zero.2 (aux_sym_7014.1 _ (.inr ⟨v, q.1, rfl⟩)).symm, sub_zero, sub_zero, sub_zero] at this
    exact ((r.2.2.2.1 u p.1).2 v q.1).symm ▸ this
  have am : a ∈ aux_sym_4713 (U ⊓ (W.toSubmodule ⊔ Z).comap ρ) := aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 a1 φ, by
    change ρ _ ∈ W.toSubmodule ⊔ Z
    rw [← eq_of_linear_map_lem_27, ← sub_sub_cancel ((2⁻¹ : ℝ) • aux_sym_822 τ) (aux_sym_6249 ρ ℝ a), Matrix.map_sub _ (map_sub φ)]
    refine sub_mem (Submodule.mem_sup_left (mem_of_linear_map_lem_10 (Submodule.smul_mem _ _ w) φ)) (Submodule.mem_sup_right ⟨?_, fun w p =>
      eq_of_linear_map_lem_40 (cm w (fun u q => p _ (.inr ⟨u, q, rfl⟩)) (p i (.inl rfl))) φ⟩)
    rintro _ (rfl | ⟨u, q, rfl⟩)
    · exact eq_of_linear_map_lem_40 (cm _ (fun u q => (h.im.2.2 u q).symm) rfl) φ
    refine eq_of_linear_map_lem_40 (sub_eq_zero.1 ?_) φ
    have e1 := aux_eq_lem_11964 r (aux_sym_7515 q)
    have e2 : aux_sym_6249 ρ ℝ (ad D.L ℝ a *ᵥ aux_sym_8218 u) = aux_sym_6249 ρ ℝ a * toR (ρ u) - toR (ρ u) * aux_sym_6249 ρ ℝ a :=
      (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_6249 ρ ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (aux_sym_8218 u) ∘ₗ aux_sym_5248 D.L ℝ) ((LinearMap.mulRight ℝ (toR (ρ u)) -
        LinearMap.mulLeft ℝ (toR (ρ u))) ∘ₗ aux_sym_6249 ρ ℝ))).2 (fun v p => by
          change aux_sym_6249 ρ ℝ (ad D.L ℝ _ *ᵥ _) = aux_sym_6249 ρ ℝ _ * _ - _ * aux_sym_6249 ρ ℝ _
          rw [aux_eq_lem_7051, aux_eq_lem_11698, aux_eq_lem_11698, (r.2.2.2.1 v p).2 u q, ← toR, ← toR, ← aux_eq_lem_4133, ← aux_eq_lem_4133]
          exact Matrix.map_sub _ Rat.cast_sub _ _) a1
    rw [← sub_add_cancel y a, aux_sym_5935, add_mulVec, aux_eq_lem_10312, aux_iff_lem_1689.1 a2 _ (aux_sym_7515 q), neg_zero, zero_add, e2, aux_eq_lem_11698, ← toR] at e1
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := module) -(2⁻¹ : ℝ) • e1⟩
  have le := m.trans (sInf_le (a := U ⊓ (W.toSubmodule ⊔ Z).comap ρ ⊔ D.aux_sym_5619 U) ⟨fun x p x' q => by
    obtain ⟨u, u1, c, c1, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 q
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_iff_lem_1823.1 c2 u u1.1, aux_eq_lem_10312 c v, aux_iff_lem_1823.1 c1 v v1.1, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup ⟨r.1.1.2.1 u u1.1 v v1.1, Submodule.mem_sup_left (aux_sym_1028 u u1 v v1)⟩ (aux_sym_6833.2.1 c c1 c' c2), by
      rw [aux_eq_lem_6613, ← add_sub_cancel a y]; exact Submodule.add_mem_sup am a2⟩)
  rintro _ ⟨x, p, rfl⟩
  refine (d.ge.trans (Submodule.span_le (p := W.toSubmodule.comap ρ).2 ?_)) p
  rintro _ ⟨x, p, x', q, rfl⟩
  obtain ⟨u, u1, c, c1, e⟩ := Submodule.mem_sup.1 (le p)
  obtain ⟨v, v1, c', c2, rfl⟩ := Submodule.mem_sup.1 (le q)
  rw [mulVec_add, aux_iff_lem_1823.1 c2 x p, add_zero, ← e, aux_sym_5935, add_mulVec, aux_eq_lem_10312 c v, aux_iff_lem_1823.1 c1 v v1.1, neg_zero, add_zero]
  exact aux_sym_1028 u u1 v v1

lemma aux_decl_279 {κ : Type} [Fintype κ] [DecidableEq κ] (V : Submodule ℚ (κ → ℚ)) : ∃ P : Matrix κ κ ℤ,
    (∀ a, (fun k => ((P *ᵥ a) k : ℚ)) ∈ V) ∧ ∀ a : κ → ℤ, (fun k => (a k : ℚ)) ∈ V → P *ᵥ a = a := by
  let f := V.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft κ
  have : IsAddTorsionFree ((κ → ℚ) ⧸ V) := .of_module_rat _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun a => (Submodule.Quotient.mk_eq_zero V).1 (show f _ = 0 from ?_),
    fun a m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (map_sub f _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext ((Submodule.Quotient.mk_eq_zero V).2 m))).trans (map_zero s))
def aux_sym_10120 (R : Type) [CommRing R] (a : aux_sym_3583 n ℤ) : aux_sym_3583 n R := Int.castRingHom R ∘ a
lemma eq_of_ring_hom_lem_51 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : aux_sym_3583 n ℤ) : f ∘ aux_sym_10120 R a = aux_sym_10120 R' a :=
  funext fun _ => map_intCast f _
lemma complex_eq_lem_20 (a : aux_sym_3583 n ℤ) : aux_sym_135 (aux_sym_8218 (aux_sym_7755 a)) = aux_sym_10120 ℂ a := funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755, aux_sym_10120]
lemma complex_iff_of_submodule_lem {U : aux_sym_5898 n} {W : Submodule ℂ (aux_sym_3583 n ℂ)} : aux_sym_13 U ≤ W ↔ ∀ a, aux_sym_7755 a ∈ U → aux_sym_10120 ℂ a ∈ W :=
  ⟨fun h a m => h (Submodule.subset_span ⟨_, m, complex_eq_lem_20 a⟩), fun h => aux_lem_4604 fun x m => by
    obtain ⟨d, a, -, d0, e, -⟩ := aux_sym_2902.aux_lt_lem_566 x x
    have := h a (e ▸ U.smul_mem _ m)
    rwa [← complex_eq_lem_20, e, show aux_sym_135 (aux_sym_8218 ((d : ℚ) • x)) = (d : ℂ) • aux_sym_135 (aux_sym_8218 x) from funext fun i => by simp [aux_sym_135, aux_sym_8218],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this⟩

def aux_sym_2949 (k : AuxStruct297) : Subgroup aux_sym_5908 := ⟨⟨⟨{σ | ∀ a ∈ k, σ a = a}, fun {σ _} p q a m => (congrArg σ (q a m)).trans (p a m)⟩,
  fun _ _ => rfl⟩, fun {σ} p a m => σ.symm_apply_eq.2 (p a m).symm⟩
def AuxNs200 {k : AuxStruct297} (H : Subgroup (aux_sym_2949 k)) (k' : AuxStruct297) : Prop := FiniteDimensional ℚ k' ∧ ∀ σ : aux_sym_2949 k, σ.1 ∈ aux_sym_2949 k' → σ ∈ H
open Polynomial in
lemma finrank_le_of_subgroup_lem (f1 : aux_sym_2859.aux_sym_5369) {k k₁ : AuxStruct297} [FiniteDimensional ℚ k] {H : Subgroup (aux_sym_2949 k)} (h0 : H.index ≠ 0) (c : AuxNs200 H k₁) :
    ∃ k', k ≤ k' ∧ AuxNs200 H k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * H.index := by
  classical
  have := c.1
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ k₁
  have pr : ∀ σ : aux_sym_5908, σ a = a → σ ∈ aux_sym_2949 k₁ := fun σ e b m => by
    have : ∀ b ∈ IntermediateField.adjoin ℚ {a}, σ b.1 = b.1 := fun b m => by
      induction m using IntermediateField.adjoin_induction with
      | mem x h => exact h ▸ e
      | algebraMap x => simp
      | add x y _ _ p q => simp [p, q]
      | inv x _ p => simp [p]
      | mul x y _ _ p q => simp [p, q]
    exact this ⟨b, m⟩ (ha.ge trivial)
  obtain ⟨T, hT⟩ := (((minpoly ℚ a).rootSet_finite ℂ).subset (t := Set.range fun σ : H => σ.1.1 a) (by
    rintro _ ⟨σ, rfl⟩
    exact mem_rootSet.2 ⟨minpoly.ne_zero (.of_finite ℚ a), (aeval_algHom_apply (σ.1.1.toRingHom.toRatAlgHom.comp k₁.val) _ _).trans
      (by rw [minpoly.aeval, map_zero])⟩)).exists_finset
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ t ∈ T, (X - C t) := ⟨_, rfl⟩
  have fx : ∀ σ ∈ H, ∀ j, σ.1 (p.coeff j) = p.coeff j := fun σ m j => (coeff_map σ.1.toRingHom j).symm.trans (congrArg (coeff · j) (by
    have k : ∀ σ ∈ H, ∀ t ∈ T, σ.1 t ∈ T := fun σ m t q => ((hT t).1 q).elim fun s e => (hT _).2 ⟨(⟨σ, m⟩ : H) * s, congrArg σ.1 e⟩
    rw [hp, Polynomial.map_prod]
    exact Finset.prod_bij' (fun t _ => σ.1 t) (fun t _ => σ⁻¹.1 t) (k σ m) (k _ (inv_mem m)) (fun t _ => σ.1.symm_apply_apply t)
      (fun t _ => σ.1.apply_symm_apply t) fun t _ => by simp))
  have := Subgroup.fintypeOfIndexNeZero h0
  obtain ⟨k', f, le, d, m⟩ := f1 k _ (fun j : p.support => p.coeff j) (Finset.univ.image fun (q : aux_sym_2949 k ⧸ H) j => q.out.1 (p.coeff j))
    fun σ s => Finset.mem_image.2 ⟨(⟨σ, s⟩ : aux_sym_2949 k), Finset.mem_univ _, funext fun j => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, s⟩
      exact e ▸ congrArg σ (fx _ h.2 j)⟩
  refine ⟨k', le, ⟨f, fun σ s => ?_⟩, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm))⟩
  have e : p.map σ.1.toRingHom = p := Polynomial.ext fun j => (coeff_map _ j).trans (by
    by_cases z : j ∈ p.support
    exacts [s _ (m ⟨j, z⟩), by rw [notMem_support_iff.1 z, map_zero]])
  have r : ∀ z, p.eval z = 0 ↔ z ∈ T := fun z => by simp [hp, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  obtain ⟨h, e'⟩ := (hT _).1 ((r (σ.1 a)).1 (e ▸ (eval_map_apply σ.1.toRingHom _).trans (by rw [(r a).2 ((hT a).2 ⟨1, rfl⟩), map_zero])))
  exact (H.mul_mem_cancel_left (inv_mem h.2)).1 (c.2 _ (pr _ (h.1.1.symm_apply_eq.2 e'.symm)))

section
open aux_sym_9078 aux_sym_9078.aux_sym_7320
variable (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) {σ : aux_sym_5908} {v w : ℕ → AuxNs196 g ℤ}
include l1 aux_sym_1247
lemma aux_eq_lem_12341 (m : AuxNs1714 σ τ τ v) (m' : AuxNs1714 σ τ τ w) (c : AuxNs1940 3 (v 3) 1) (c' : AuxNs1940 3 (w 3) 1) {N : ℕ} (aux_sym_3759 : 0 < N) :
    aux_sym_3555 N (w N) = aux_sym_3555 N (v N) := by
  obtain ⟨β, b, ⟨d, A, B, d0, hA, hB, l⟩, e⟩ := AuxNs6879.aux_sym_6428 l1 aux_sym_1247 g σ τ τ τ v w 1 (one_mem _) m (by rwa [((aux_sym_1247 g).2.2.1 τ).1])
  obtain ⟨u, m₁, o⟩ := (AuxNs6879.aux_sym_5002 l1 g σ τ τ v m).1
  obtain rfl : A = (d : ℤ) • 1 := AuxNs6879.aux_sym_5009 (by rw [hA, AuxNs6879.aux_eq_lem_8133, aux_sym_345, Matrix.map_one _ rfl rfl, Int.cast_natCast])
  have o' : ∀ N, 0 < N → aux_sym_3555 N (u N) * aux_sym_3555 N (v N) = 1 := fun N p => by rw [← map_mul, aux_iff_lem_503.1 (o N p), map_one]
  choose B' e1 e2 using fun a b => aux_sym_2902.AuxNs4837.aux_decl_279 (f := fun N => (w N * u N) a b) (c := B a b) (fun N N' p q => aux_iff_lem_503.2 (by
    rw [map_mul, map_mul, aux_iff_lem_503.1 (m'.aux_sym_6375 N N' p q), aux_iff_lem_503.1 (m₁.aux_sym_6375 N N' p q)]) a b) (Nat.cast_ne_zero.2 d0.ne') fun N p =>
      (aux_iff_lem_503 (A := (d : ℤ) • (w N * u N))).2 (by
        rw [← smul_mul_assoc, ← mul_one (w N), ← mul_smul_comm, map_mul, aux_iff_lem_503.1 (l N p), map_mul, mul_assoc,
          mul_eq_one_comm.1 (o' N p), mul_one]) a b
  have aux_sym_7858 : ∀ N, 0 < N → aux_sym_3555 N (w N) = aux_sym_3555 N (of B') * aux_sym_3555 N (v N) := fun N p => by
    rw [← (aux_iff_lem_503 (A := w N * u N) (B := of B')).1 fun a b => e2 a b N p, map_mul, mul_assoc, o' N p, mul_one]
  have aux_sym_755 := aux_sym_7858 3 three_pos
  rw [aux_iff_lem_503.1 c, aux_iff_lem_503.1 c', ← map_mul, mul_one] at aux_sym_755
  choose T hT using aux_iff_lem_503.2 aux_sym_755.symm
  obtain rfl : β = aux_sym_345 (of B') := smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') (hB.symm.trans
    ((congrArg aux_sym_345 (Matrix.ext e1)).trans (AuxNs6879.aux_eq_lem_8133 d (of B'))))
  have aux_sym_6595 : toR (aux_sym_345 (of B')) = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun a b => by
    refine ((Rat.cast_intCast _).trans (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT a b)))).trans ?_
    simp [one_apply]
  have z := _root_.AuxNs383.aux_sym_4958.aux_lem_14144 ((l1 g).1 τ m.src).2.2.1 (of T) (by
    have k := congrArg toR (SymplecticGroup.mem_iff'.1 b)
    have k' := (AuxNs6879.aux_eq_lem_16387 aux_sym_1247 b m.src).2
    rw [aux_eq_lem_4133, aux_eq_lem_4133, show toR (J (Fin g) ℚ) = J (Fin g) ℝ from Matrix.ext (by
      rintro (a | a) (b | b) <;> simp [J, toR, one_apply, apply_ite (Rat.cast : ℚ → ℝ)])] at k
    rw [← e] at k'
    rw [← aux_sym_6595, aux_sym_9078.aux_sym_9137, neg_mul, mul_neg, mul_assoc, ← k', ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * aux_sym_822 τ)) k)
  rw [aux_sym_7858 N aux_sym_3759, show of B' = 1 from sub_eq_zero.1 (Matrix.ext fun a b => (hT a b).trans
    ((congrArg (_ * ·) (congrFun (congrFun z a) b)).trans (mul_zero _))), map_one, one_mul]
open IntermediateField in
lemma aux_mem_lem_705 (base : aux_sym_9078.auxDef_369) (a1 : auxDef_7294) (aux_sym_3338 : auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) {k : E.AuxStruct297} (o : Over k τ) {N : ℕ} (aux_sym_3759 : 0 < N) :
    ∃ k' : E.AuxStruct297, FiniteDimensional ℚ k' ∧ ∀ σ ∈ aux_sym_2949 k', ∃ v, AuxNs1714 σ τ τ v ∧ AuxNs1940 3 (v 3) 1 ∧ AuxNs1940 N (v N) 1 := by
  obtain ⟨M₀, h0, H⟩ := aux_lem_9112 (base g 1 one_pos) (aux_sym_10082 aux_sym_1247 base a1 (AuxNs6879.aux_sym_1992 l1 aux_sym_1247) aux_sym_3338 c2 g)
  have hM : 0 < 3 * N * M₀ := by positivity
  obtain ⟨⟨-, 𝒯, b⟩, aux_sym_8244⟩ := H _ hM (dvd_mul_left _ _)
  have d := dvd_mul_right (3 * N) M₀
  generalize 3 * N * M₀ = M at *
  obtain ⟨C, aux_sym_8421⟩ := aux_sym_1746 aux_sym_1247 aux_sym_3338 f1 b hM
  have := adjoin.finiteDimensional (((aux_lem_5273 hM).isIntegral (by positivity)).tower_top (A := ℚ))
  have := o.1
  obtain ⟨k₁, -, b, -⟩ := aux_sym_8421 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => (o.2 σ fun a m => s a (le_sup_right (b := k) m)).elim fun v x => ⟨τ, v, 1, x, Finset.mem_singleton.2 (by
      rw [(aux_sym_1247 g).1]; exact (congrArg (complexDef_601 · τ) (Matrix.map_one _ rfl rfl)).trans ((aux_sym_1247 g).2.2.1 τ).1)⟩
  refine ⟨k₁, b.2.1, fun σ s => (aux_sym_8244 τ k₁ σ b s).imp fun v x => ?_⟩
  have k := fun N d => aux_iff_lem_503.2 ((aux_iff_lem_503.1 (x.1.aux_sym_6375 N M hM d)).trans (aux_iff_lem_503.1 (aux_sym_7137 d x.2)))
  exact ⟨x.1, k _ ((dvd_mul_right _ _).trans d), k _ ((dvd_mul_left _ _).trans d)⟩
end

end aux_sym_6671.aux_sym_3199.Ab
