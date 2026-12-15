import Proofs.WittSubspace.CoreArithmeticNs12AbsEqPred40
import Proofs.MatrixLinear.CoreArithmeticNs12PrimeNeZeroPart2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)
open Matrix

namespace WittSubspaceNs1132

variable {p : ℕ} [Fact p.Prime]

def MatrixLinearNs2798 {B : Type} [Fintype B] (ν : B → ℕ) (x : B → WittSubspaceNs46 p) : WittSubspaceAbstractNs p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def WittSubspacePointsNs4 {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (WittSubspaceAbstractNs p))
    (M : Matrix B B (WittSubspaceNs46 p)) : Prop :=
  ∀ x : B → WittSubspaceNs46 p, MatrixLinearNs2798 ν x ∈ C → MatrixLinearNs2798 ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem witt_subspace_eq_zero_of_inj_lem (hν : ν.Injective) (x : B → WittSubspaceNs46 p) (b : B) : MatrixLinearNs2798 ν x (ν b) = x b := by
  rw [MatrixLinearNs2798, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem witt_subspace_eq_zero_lem_202 (x : B → WittSubspaceNs46 p) {l : ℕ} (hl : l ∉ Set.range ν) : MatrixLinearNs2798 ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem inj_eq_zero_lem_38 (x : B → WittSubspaceNs46 p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : MatrixLinearNs2798 ν x l = 0 :=
  witt_subspace_eq_zero_lem_202 x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem witt_subspace_eq_of_inj_lem_8 (hν : ν.Injective) {w : WittSubspaceAbstractNs p} {x : B → WittSubspaceNs46 p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = MatrixLinearNs2798 ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, witt_subspace_eq_zero_of_inj_lem hν]
  · rw [h' l hl, witt_subspace_eq_zero_lem_202 x hl]

theorem zmod_eq_lem_1102 {m : ℕ} (a : IsSubmoduleIffPred42 p m) (l : ℕ) : mvpolyPolyMvpolyDef_18 a l = ((a l).val : WittSubspaceNs46 p) := by
  simp [mvpolyPolyMvpolyDef_18]

theorem witt_subspace_eq_of_zmod_lem_20 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    mvpolyPolyMvpolyDef_18 (Finsupp.single l c) = Finsupp.single l (c.val : WittSubspaceNs46 p) := by
  ext k
  rw [zmod_eq_lem_1102]
  by_cases h : l = k <;> simp [h]

theorem witt_subspace_lt_lem_164 {m : ℕ} (l : ℕ) : mvpolyPolyMvpolyDef_18 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [witt_subspace_eq_of_zmod_lem_20, ZMod.val_one, Nat.cast_one]

theorem witt_subspace_eq_lem_236 {m : ℕ} (j : ℕ) (u : IsSubmoduleIffPred42 p m) (w : WittSubspaceAbstractNs p) :
    wittSubspaceDef_1040 (convexMeasureDef_476 j u) w = w + w j • mvpolyPolyMvpolyDef_18 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, mvpolyPolyMvpolyDef_18 ((convexMeasureDef_476 j u).1 (convexMeasureDef_40 l)) =
      Finsupp.single l 1 + if l = j then mvpolyPolyMvpolyDef_18 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [matrix_linear_eq_zero_lem_1020, ↓reduceIte]
      ext k
      rw [zmod_eq_lem_1102, Finsupp.add_apply, Finsupp.add_apply, zmod_eq_lem_1102]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [matrix_linear_eq_lem_5404 u hl, hl, ↓reduceIte, add_zero, witt_subspace_lt_lem_164]
  unfold wittSubspaceDef_1040
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem zmod_dvd_lem_18 {m : ℕ} (c : ℤ) :
    (p : WittSubspaceNs46 p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : WittSubspaceNs46 p) - (c : WittSubspaceNs46 p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (WittSubspaceNs46 p)).map_dvd h

omit [Fact p.Prime] in
theorem witt_subspace_lt_lem_26 {m j f : ℕ} {u : IsSubmoduleIffPred42 p m} (hu : u f = 0) : matrix_linear_eq_lem_120 (convexMeasureDef_476 j u) (hyp 1 f) = hyp 1 f :=
  submodule_eq_lem_230 fun v => by
    rw [zmod_iff_lem_72, zmod_iff_lem_72, matrix_linear_eq_lem_12624, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem witt_subspace_eq_lem_2410 [DecidableEq B] (a b : B) (c : WittSubspaceNs46 p) (x : B → WittSubspaceNs46 p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (WittSubspaceAbstractNs p)}

theorem witt_subspace_prop_of_matrix_inj_lem_4 (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittSubspaceAbstractNs p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.IsAbsEqPred2 (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (WittSubspaceNs46 p)} (hgh : ∀ a b, (p : WittSubspaceNs46 p) ^ (m + 1) ∣ g a b - h a b)
    (hg : WittSubspacePointsNs4 ν C g) :
    WittSubspacePointsNs4 ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => inj_eq_zero_lem_38 _ (hF f hf))
    (fun f hf => inj_eq_zero_lem_38 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [witt_subspace_eq_zero_of_inj_lem hν, witt_subspace_eq_zero_of_inj_lem hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [witt_subspace_eq_zero_lem_202 _ hl, witt_subspace_eq_zero_lem_202 _ hl, sub_zero]
    exact dvd_zero _

theorem witt_subspace_prop_of_inj_lem [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittSubspaceAbstractNs p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.IsAbsEqPred2 (m + 1) v' → v' ∈ C)
    (matrix_linear_mem_of_ideal_lem_42 : ∀ (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (convexMeasureDef_40 f) = convexMeasureDef_40 f ∧ matrix_linear_eq_lem_120 g (hyp 1 f) = hyp 1 f) → wittSubspaceDef_1040 g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : WittSubspacePointsNs4 ν C (transvection a b (c : WittSubspaceNs46 p)) := by
  intro x hx
  have coeff_ne_zero_of_val_lem : ν a ≠ ν b := hν.ne hab
  have h_mem_hyp_1406 : ∀ f ∈ F, MatrixLinearNs2798 ν x f = 0 := fun f hf => inj_eq_zero_lem_38 _ (hF f hf)
  have hm := matrix_linear_mem_of_ideal_lem_42 (convexMeasureDef_476 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_mem_hyp_1406 fun f hf =>
    ⟨matrix_linear_eq_lem_5404 _ (hF f hf b).symm, witt_subspace_lt_lem_26 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [witt_subspace_eq_lem_236, Finsupp.erase_single_ne coeff_ne_zero_of_val_lem.symm, witt_subspace_eq_of_zmod_lem_20, witt_subspace_eq_zero_of_inj_lem hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => inj_eq_zero_lem_38 _ (hF f hf))
      fun l => ?_
  · simp [h_mem_hyp_1406 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [witt_subspace_eq_zero_of_inj_lem hν, witt_subspace_eq_lem_2410, Finsupp.add_apply, witt_subspace_eq_zero_of_inj_lem hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : WittSubspaceNs46 p),
          ← mul_sub]
        exact (zmod_dvd_lem_18 c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, witt_subspace_eq_zero_lem_202 _ hl, witt_subspace_eq_zero_lem_202 _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem witt_teichmuller_prop_lem_2 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a) ∈ C) (a : B) (t : (AlgClosureLoc6 p)ˣ) :
    WittSubspacePointsNs4 ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : AlgClosureLoc6 p)))) := by
  intro x hx
  have hs := nat_deg_eq_of_mvpoly_poly_lem_12 (ν a) t _ hx (fun f hf => inj_eq_zero_lem_38 _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine witt_subspace_eq_of_inj_lem_8 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, witt_subspace_eq_zero_of_inj_lem hν, witt_subspace_eq_zero_of_inj_lem hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, witt_subspace_eq_zero_lem_202 _ hl]

end WittSubspaceNs1132

open WittSubspaceNs1132 in
theorem witt_subspace_eq_lem_3322 : WittSubspaceNs1132 := by
  intro h_step_hyp_36184 h_step_hyp_51402 p _ m F C hint hcong matrix_linear_mem_of_ideal_lem_42 nat_deg_eq_of_mvpoly_poly_lem_12 v core_arithmetic_eq_lem_15176 h_step_hyp_31844
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ matrix_linear_eq_of_mvpoly_poly_lem_12)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ matrix_linear_eq_of_mvpoly_poly_lem_12)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (h_step_hyp_31844 _ hf)
  let w : Matrix Unit v.support (WittSubspaceNs46 p) := fun _ l => v l
  have hw : IsFrame w := by
    obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ := core_arithmetic_eq_lem_15176
    rw [IsFrame, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨convexMeasureDef_642, Finsupp.mem_support_iff.2 h_ne_zero_hyp_608.ne_zero⟩
    exact (h_ne_zero_hyp_608.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, artin_galois_le_lem_3434⟩ := h_step_hyp_51402 p v.support Unit w hw
  have hQ := (h_step_hyp_36184 p (m + 1) (Option v.support) (WittSubspacePointsNs4 ν C)
    (fun a b c hab => witt_subspace_prop_of_inj_lem hν hF hcong matrix_linear_mem_of_ideal_lem_42 hab c)
        (fun a t => witt_teichmuller_prop_lem_2 hν hF nat_deg_eq_of_mvpoly_poly_lem_12 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => witt_subspace_prop_of_matrix_inj_lem_4 hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : MatrixLinearNs2798 ν (Pi.single r 1) ∈ C := by
    have hmem := hint (convexMeasureDef_40 (ν r)) ⟨matrixLinearDef_956 p m 0 (ν r), by simp [MatrixLinearNs370.matrix_linear_exists_lem, matrix_linear_exists_lem_1338]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [witt_subspace_lt_lem_164] at hmem
    convert hmem using 1
    symm
    refine witt_subspace_eq_of_inj_lem_8 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine witt_subspace_eq_of_inj_lem_8 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, matrix_linear_eq_of_mvpoly_poly_lem_12, r, (artin_galois_le_lem_3434 ()).1]
    · simp [ν, r, (artin_galois_le_lem_3434 ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs2758

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def absDef_250 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (L : IsSubmoduleIffPred42 p m → ConvexMeasureCellNs8 M) (D : ℕ) : IsSubmoduleIffPred42 p m → List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) →
    (TensorLiouvilleTellNs M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then absDef_250 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * absDef_250 L D
          (v + l.1) u

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem abs_eq_lem_1142 (D : ℕ) (v : IsSubmoduleIffPred42 p m) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : X.IsSuppAbsLePred D v u =
    absDef_250 X.convex_measure_le_lem_54 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [MatrixLinearNs850.IsSuppAbsLePred, absDef_250, ih]

theorem matrix_linear_eq_lem_13602 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ)
    (L : IsSubmoduleIffPred42 p m → ConvexMeasureCellNs8 M)
    (D : ℕ) (v : IsSubmoduleIffPred42 p m) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (absDef_250 L D v u) = absDef_250 (fun w => ConvexMeasureCellNs8.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [absDef_250]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_3018, ConvexMeasureCellNs8.convex_measure_eq_lem_3018, ih]

theorem matrix_linear_mem_lem_512 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (L L' : IsSubmoduleIffPred42 p m → ConvexMeasureCellNs8 M) (g : MatrixLinearNs806 p m)
    (P : AddSubmonoid (IsSubmoduleIffPred42 p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, absDef_250 L D v u = absDef_250 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v core_arithmetic_eq_lem_15176
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem core_arithmetic_eq_lem_15176 (hu l List.mem_cons_self)
    simp only [List.map_cons, absDef_250]
    split_ifs
    · exact ih v core_arithmetic_eq_lem_15176
    · rw [hL v core_arithmetic_eq_lem_15176, hL _ hl, ih _ hl, map_add]

theorem matrix_linear_eq_zero_lem_702 (g : MatrixLinearNs806 p m) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : witt_subspace_eq_lem_40 (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (witt_subspace_eq_lem_40 u) := by
  rw [witt_subspace_eq_lem_40, witt_subspace_eq_lem_40, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem matrix_linear_mem_lem_524 {P : AddSubmonoid (IsSubmoduleIffPred42 p m)} {u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    witt_subspace_eq_lem_40 u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem matrix_linear_eq_lem_6816 (D : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : X.tensorPower D u =
    convexMeasureDef_274 (X.IsSuppAbsLePred D 0 u) • (X.convex_measure_le_lem_54 (witt_subspace_eq_lem_40 u)).up := by
  have h := X.convex_measure_eq_lem_7040 D 0 u
  rwa [matrix_linear_eq_lem_3310, map_one, one_smul, zero_add] at h

theorem matrix_linear_eq_lem_10062 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (D : ℕ)
    (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    artin_galois_eq_lem_1890 hΦ (X.tensorPower D u) = convexMeasureDef_274 (absDef_250 (fun w => ConvexMeasureCellNs8.map hΦ (X.convex_measure_le_lem_54 w)) D 0 u) •
        (ConvexMeasureCellNs8.map hΦ (X.convex_measure_le_lem_54 (witt_subspace_eq_lem_40 u))).up := by
  rw [matrix_linear_eq_lem_6816, convex_measure_eq_lem_1438, abs_eq_lem_1142, matrix_linear_eq_lem_13602]
  rfl

theorem matrix_linear_eq_lem_2908 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (g : MatrixLinearNs806 p m)
    (x : Ω.F) :
    artin_galois_eq_lem_1890 hΦ (X.a g • x) = artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 g).comp hΦ) x :=
  FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_eq_lem_544 {M M' M'' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} {Ψ : M'.toCoreArithmeticNs170.Hom M''.toCoreArithmeticNs170}
    (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (hΨ : ConvexMeasureNs826.ConvexMeasureNs748 Ψ) (x : M.F) : artin_galois_eq_lem_1890 (hΦ.comp hΨ) x =
        artin_galois_eq_lem_1890 hΨ (artin_galois_eq_lem_1890 hΦ x) :=
  FilteredRingGrading.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_1238 {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) {w : IsSubmoduleIffPred42 p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have h_ne_zero_hyp_608 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne h_ne_zero_hyp_608 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem matrix_linear_eq_lem_6308 {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) : matrix_linear_eq_lem_120 s (hyp 1 0) = hyp 1 i := by
  rw [matrix_linear_iff_lem_60, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (convexMeasureDef_40 _) = convexMeasureDef_40 l
      rw [hs, Equiv.swap_apply_self]

theorem matrix_linear_eq_lem_12994 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (z : CoreArithmeticNs3798 p m → M.F)
    (hz : ∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = z N) {s : MatrixLinearNs806 p m} {i : ℕ} (hs : IsCoreArithmeticEqPred504 s i) {w : IsSubmoduleIffPred42 p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 s).comp hφ) (X.convex_measure_le_lem_54 w).up = z (coreArithmeticDef_62 (convexMeasureDef_40 i + w)) ∧
      artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 s).comp hφ) (X.convex_measure_le_lem_54 w).deriv_norm_integral_le_lem_2 = z (hyp 1 i) := by
  constructor
  · change artin_galois_eq_lem_1890 _ (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + w.erase 0))) = _
    rw [← matrix_linear_eq_lem_2908, X.matrix_linear_eq_lem_3236 s (.inl (Submodule.fg_span_singleton _)), submodule_eq_lem_10, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), matrix_linear_eq_lem_1238 hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change artin_galois_eq_lem_1890 _ (X.ζ (hyp 1 0)) = _
    rw [← matrix_linear_eq_lem_2908, X.matrix_linear_eq_lem_3236 s (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 0)), matrix_linear_eq_lem_6308 hs]
    exact hz _ (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 i))

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_3680 (ι : ℕ ↪ ℕ) (a b : IsSubmoduleIffPred42 p m) : polynomial_rings_iff_lem_218 ι (a + b) = polynomial_rings_iff_lem_218 ι a + polynomial_rings_iff_lem_218 ι b := by
  funext ω
  simp [polynomial_rings_iff_lem_218, MatrixLinearNs370.sum_eq_lem_32, Finsupp.sum_add_index', add_mul]

def matrixLinearDef_626 (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (IsSubmoduleIffPred42 p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι w) = polynomial_rings_iff_lem_218 ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, polynomial_rings_eq_lem_3548, h_step_hyp_24110, h_step_hyp_2386, ha⟩ ⟨matrix_linear_eq_lem_4104, bi, h_step_hyp_10638, h_step_hyp_24912, hb⟩
    refine ⟨by simp [a0, matrix_linear_eq_lem_4104], by simp [polynomial_rings_eq_lem_3548, bi], by simp [h_step_hyp_24110, h_step_hyp_10638], by simp [h_step_hyp_2386, h_step_hyp_24912], ?_⟩
    rw [map_add, matrix_linear_eq_lem_3680, matrix_linear_eq_lem_3680, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [polynomial_rings_iff_lem_218, MatrixLinearNs370.sum_eq_lem_32]

end MatrixLinearNs2758

open MatrixLinearNs2758 in
theorem matrix_linear_eq_lem_6350 : MatrixLinearNs2758 := by
  intro h_mem_hyp_2262 h_step_hyp_60464 p _ _ W _ D S U lam m hU hUI h_step_hyp_2238 ι Ω κ X φ hφ h_step_hyp_61474 h g s i E u hs matrix_linear_eq_zero_lem_1390 hu coreArithmeticDef_1336 hfix
  let K := (X.act.convex_measure_eq_lem_6806 s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ matrixLinearDef_626 h g ι i := hu
  have hL : ∀ w ∈ matrixLinearDef_626 h g ι i, ConvexMeasureCellNs8.map (K.comp (W.prop_fld_1460 h)) (X.convex_measure_le_lem_54 w) =
      ConvexMeasureCellNs8.map K (X.convex_measure_le_lem_54 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, core_arithmetic_eq_lem_15176⟩
    obtain ⟨up, deriv_norm_integral_le_lem_2⟩ := matrix_linear_eq_lem_12994 X hφ _ h_step_hyp_61474 hs h0 hi
    obtain ⟨up', h_le_hyp_9062⟩ := matrix_linear_eq_lem_12994 X hφ _ h_step_hyp_61474 hs hg0 hgi
    refine ConvexMeasureCellNs8.ext ?_ ?_
    · change artin_galois_eq_lem_1890 (K.comp (W.prop_fld_1460 h)) (X.convex_measure_le_lem_54 w).up = artin_galois_eq_lem_1890 K (X.convex_measure_le_lem_54 (g.1 w)).up
      rw [matrix_linear_eq_lem_544 K (W.prop_fld_1460 h), up, up']
      have e := h_step_hyp_60464 p W D S U lam m hU hUI h_step_hyp_2238 ι h (convexMeasureDef_40 i + w) (convexMeasureDef_40 i + g.1 w) (m + 1)
        (zmod_eq_lem_702 (l := i) (by simp [hi])) (zmod_eq_lem_702 (l := i) (by simp [hgi])) le_rfl
        (by rw [matrix_linear_eq_lem_3680, matrix_linear_eq_lem_3680, ← core_arithmetic_eq_lem_15176]; exact congrArg (· + convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι w)) coreArithmeticDef_1336)
      rwa [matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652] at e
    · change artin_galois_eq_lem_1890 (K.comp (W.prop_fld_1460 h)) (X.convex_measure_le_lem_54 w).deriv_norm_integral_le_lem_2 = artin_galois_eq_lem_1890 K (X.convex_measure_le_lem_54 (g.1 w)).deriv_norm_integral_le_lem_2
      rw [matrix_linear_eq_lem_544 K (W.prop_fld_1460 h), deriv_norm_integral_le_lem_2, h_le_hyp_9062]
      exact hfix _ (h_mem_hyp_2262 p W D S U lam m ι i hU hUI h_step_hyp_2238).2
  rw [matrix_linear_eq_lem_2908, matrix_linear_eq_lem_2908, show h • artin_galois_eq_lem_1890 K (X.tensorPower E u) = artin_galois_eq_lem_1890 (K.comp (W.prop_fld_1460 h)) (X.tensorPower E u) from
    FilteredRingGrading.ext (funext fun _ => rfl), matrix_linear_eq_lem_10062, matrix_linear_eq_lem_10062,
        matrix_linear_mem_lem_512 _ (fun w => ConvexMeasureCellNs8.map K (X.convex_measure_le_lem_54 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    matrix_linear_eq_zero_lem_702, hL _ (matrix_linear_mem_lem_524 hu')]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end
