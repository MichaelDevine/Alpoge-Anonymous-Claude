module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650WittSubspaceLtPart2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)
open Matrix

namespace WittSubspaceNs1132

variable {p : ℕ} [Fact p.Prime]

def MatrixLinearNs2798 {B : Type} [Fintype B] (ν : B → ℕ) (x : B → WittSubspaceNs46 p) : WittSubspaceAbstractNs p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def WittSubspacePointsNs4 {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (WittSubspaceAbstractNs p)) (M : Matrix B B (WittSubspaceNs46 p)) : Prop :=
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
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (WittSubspaceAbstractNs p)}

theorem witt_subspace_prop_of_matrix_inj_lem_4 (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittSubspaceAbstractNs p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.IsAbsEqPred2 (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (WittSubspaceNs46 p)} (hgh : ∀ a b, (p : WittSubspaceNs46 p) ^ (m + 1) ∣ g a b - h a b) (hg : WittSubspacePointsNs4 ν C g) :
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
    (hcong : ∀ v v' : WittSubspaceAbstractNs p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.IsAbsEqPred2 (m + 1) v' → v' ∈ C)
    (matrix_linear_mem_of_ideal_lem_42 : ∀ (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (convexMeasureDef_40 f) = convexMeasureDef_40 f ∧ matrix_linear_eq_lem_120 g (hyp 1 f) = hyp 1 f) → wittSubspaceDef_1040 g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : WittSubspacePointsNs4 ν C (transvection a b (c : WittSubspaceNs46 p)) := by
  intro x hx
  have coeff_ne_zero_of_val_lem : ν a ≠ ν b := hν.ne hab
  have h_mem_hyp_1406 : ∀ f ∈ F, MatrixLinearNs2798 ν x f = 0 := fun f hf => inj_eq_zero_lem_38 _ (hF f hf)
  have hm := matrix_linear_mem_of_ideal_lem_42 (convexMeasureDef_476 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx h_mem_hyp_1406 fun f hf =>
    ⟨matrix_linear_eq_lem_5404 _ (hF f hf b).symm, witt_subspace_lt_lem_26 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [witt_subspace_eq_lem_236, Finsupp.erase_single_ne coeff_ne_zero_of_val_lem.symm, witt_subspace_eq_of_zmod_lem_20, witt_subspace_eq_zero_of_inj_lem hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => inj_eq_zero_lem_38 _ (hF f hf)) fun l => ?_
  · simp [h_mem_hyp_1406 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [witt_subspace_eq_zero_of_inj_lem hν, witt_subspace_eq_lem_2410, Finsupp.add_apply, witt_subspace_eq_zero_of_inj_lem hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : WittSubspaceNs46 p),
          ← mul_sub]
        exact (zmod_dvd_lem_18 c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, witt_subspace_eq_zero_lem_202 _ hl, witt_subspace_eq_zero_lem_202 _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem witt_teichmuller_prop_lem_2 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a) ∈ C) (a : B) (t : (AlgClosureLoc6 p)ˣ) :
    WittSubspacePointsNs4 ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : AlgClosureLoc6 p)))) := by
  intro x hx
  have hs := nat_deg_eq_of_mvpoly_poly_lem_12 (ν a) t _ hx (fun f hf => inj_eq_zero_lem_38 _ (hF f hf)) fun h => hF _ h a rfl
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
    exact (h_ne_zero_hyp_608.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, artin_galois_le_lem_3434⟩ := h_step_hyp_51402 p v.support Unit w hw
  have hQ := (h_step_hyp_36184 p (m + 1) (Option v.support) (WittSubspacePointsNs4 ν C)
    (fun a b c hab => witt_subspace_prop_of_inj_lem hν hF hcong matrix_linear_mem_of_ideal_lem_42 hab c) (fun a t => witt_teichmuller_prop_lem_2 hν hF nat_deg_eq_of_mvpoly_poly_lem_12 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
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

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
