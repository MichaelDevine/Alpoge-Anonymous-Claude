import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6Part2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceRuleNs2
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coeff_eq_lem_122 {i : ℕ} (hi : i ≠ 0) {x y : WittSubspaceNs46 p} (h : (p : WittSubspaceNs46 p) ^ i ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul,
      sub_eq_zero] at e
  exact e

theorem zmod_ne_zero_of_coeff_lem {z : ℤ} (hz : ((z : WittSubspaceNs46 p)).coeff 0 ≠ 0) (N : ℕ) :
    IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : AlgClosureLoc6 p) ≠ 0 := by
    have e : ((z : WittSubspaceNs46 p)).coeff 0 = (z : AlgClosureLoc6 p) :=
        map_intCast (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)) z
    rwa [e] at hz
  rw [MatrixLinearNs370.prime_zmod_iff_lem_2, MatrixLinearNs370.zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p z).2 h0)

theorem sum_zmod_eq_lem_24 {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    MatrixLinearNs1134 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
        ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact IsConvexMeasureExistsPred82.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem matrix_eq_lem_2976 : IsFrame (1 : Matrix Unit Unit (WittSubspaceNs46 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrix_prop_of_coeff_lem_2 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittSubspaceNs46 p)
    (hr : (r a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittSubspaceNs46 p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittSubspaceNs46 p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab,
        ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : primeZmodDef_40 p} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

theorem matrix_sum_zmod_eq_lem_4 (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n)))
    (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittSubspaceNs46 p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d IsConvexMeasureExistsPred82 (sum_zmod_eq_lem_24 IsConvexMeasureExistsPred82 L ha) matrix_eq_lem_2976
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (sum_zmod_eq_lem_24 IsConvexMeasureExistsPred82 L ha)] at h
  rw [h]
  rfl

theorem matrix_eq_of_zmod_lem_16 (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (r s : A → WittSubspaceNs46 p) (hw : IsFrame (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) =
        ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i →
      (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ IsConvexMeasureExistsPred82 hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem matrix_eq_of_coeff_zmod_lem (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → WittSubspaceNs46 p) (hr : (r a).coeff 0 ≠ 0)
    (x : WittSubspaceNs46 p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : WittSubspaceNs46 p) ^ i * x) • Pi.single b 1)
        (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : WittSubspaceNs46 p) ^ i * x) • Pi.single b 1 : A → WittSubspaceNs46 p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have h_step_hyp_24042 : ∀ k, core_arithmetic_eq_of_matrix_lem_476 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold core_arithmetic_eq_of_matrix_lem_476
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.wittSubspaceDef_454 Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) IsConvexMeasureExistsPred82
      (matrix_prop_of_coeff_lem_2 hab r hr) h_step_hyp_24042
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : WittSubspaceNs46 p) ^ i * x) •
          (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : WittSubspaceNs46 p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← matrix_eq_of_zmod_lem_16 F IsConvexMeasureExistsPred82 _ _ (matrix_prop_of_coeff_lem_2 hab r hr), ← sh,
      matrix_eq_of_zmod_lem_16 F IsConvexMeasureExistsPred82 _ _ (matrix_prop_of_coeff_lem_2 hab _ hr')]

theorem matrix_eq_of_coeff_zmod_lem_2 (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (w : A → WittSubspaceNs46 p) (r : A → ℤ) {k₀ : A}
    (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : WittSubspaceNs46 p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : WittSubspaceNs46 p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : WittSubspaceNs46 p)).coeff 0 = (w k₀).coeff 0 := (coeff_eq_lem_122 hi (hwr k₀)).symm
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : WittSubspaceNs46 p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, h_step_hyp_27284⟩ : ∃ u : WittSubspaceNs46 p, u = (r k₀ : WittSubspaceNs46 p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [h_step_hyp_27284, mul_assoc, mul_comm v, core_arithmetic_eq_lem_15176, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : WittSubspaceNs46 p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : IsFrame (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) IsConvexMeasureExistsPred82 hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : WittSubspaceNs46 p) ^ i ∣ (r k : WittSubspaceNs46 p) - u * w k := by
    intro k
    have e : (r k : WittSubspaceNs46 p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * h_step_hyp_27284 + (-(w k)) * core_arithmetic_eq_lem_15176
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → WittSubspaceNs46 p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have h_coeff_ne_zero_hyp_34 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : WittSubspaceNs46 p) ^ i * x b) • Pi.single b 1)
          (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T h_step_hyp_6868 ih =>
      rw [Finset.sum_insert h_step_hyp_6868, add_left_comm, add_comm (((p : WittSubspaceNs46 p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : WittSubspaceNs46 p) ^ i * x b') • (Pi.single b' 1 : A → WittSubspaceNs46 p))
            k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [matrix_eq_of_coeff_zmod_lem F IsConvexMeasureExistsPred82 (Ne.symm hb) _
            (by rw [Pi.add_apply, zero, add_zero]; exact h_coeff_ne_zero_hyp_34) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem sum_zmod_eq_lem_26 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    MatrixLinearNs370.zmodZmodDef p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β,
        (L β : ZMod (p ^ j)) * MatrixLinearNs370.zmodZmodDef p j (Z β) := by
  simp only [MatrixLinearNs370.zmod_eq_lem_752 h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (U : Set ℝ) [W.IsDense]

theorem witt_subspace_eq_of_zmod_lem_18 (hγ : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U)) {m o : ℕ} (ho : o < m + 1) {L : towerBound → ZMod (p ^ (m + 1))}
    (hL : MatrixLinearNs1134 fun ω (_ : Unit) => L ω) :
    S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1) (fun _ : Unit => fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (L ω))
        (Pi.single ((), Fin.last o) 1) =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : MatrixLinearNs1134 fun ω (_ : Unit) => MatrixLinearNs370.zmodZmodDef p (o + 1) (L ω) :=
    core_arithmetic_eq_of_zmod_lem_28 hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.combinatorics_graph_eq_lem_618 hγ hL', S.combinatorics_graph_eq_lem_618 hγ hL, Fin.val_last]
  rw [← S.convex_measure_eq_zero_lem_166 (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end WittSubspaceRuleNs2

open WittSubspaceRuleNs2 in
theorem coeff_exists_lem_96 : WittSubspaceRuleNs2 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ val_fld_48 hξ h_step_hyp_30254 A _ _ Z w IsConvexMeasureExistsPred82 hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : WittSubspaceNs46 p)).coeff 0 ≠ 0 := by
    rwa [← coeff_eq_lem_122 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : MatrixLinearNs1134 fun ω α => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω) :=
    core_arithmetic_eq_of_zmod_lem_28 IsConvexMeasureExistsPred82 (k := fun _ => o + 1) fun _ => by omega
  have low := h_step_hyp_30254.1.1.congr (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) w
      (Matrix.of fun _ β => (r β : WittSubspaceNs46 p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (matrix_sum_zmod_eq_lem_4 h_step_hyp_30254.2 hZ' r (zmod_ne_zero_of_coeff_lem hrk o) _)
  have h2 := (matrix_eq_of_coeff_zmod_lem_2 hξ.2 IsConvexMeasureExistsPred82 (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (matrix_sum_zmod_eq_lem_4 hξ.2 IsConvexMeasureExistsPred82 r (zmod_ne_zero_of_coeff_lem hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * MatrixLinearNs370.zmodZmodDef p (o + 1) (Z β ω)) =
      fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (sum_zmod_eq_lem_26 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((witt_subspace_eq_of_zmod_lem_18 S U ok.pf ho (sum_zmod_eq_lem_24 IsConvexMeasureExistsPred82 r (zmod_ne_zero_of_coeff_lem hrk m))).trans h2.symm)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs1504

variable {p : ℕ}

def IsCoreArithmeticEqZeroPred26 : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem core_arithmetic_eq_zero_lem_558 : IsCoreArithmeticEqZeroPred26 false = 0 := rfl

@[simp] theorem sum_zmod_eq_lem_20 : IsCoreArithmeticEqZeroPred26 true = 1 := rfl

theorem sum_zmod_eq_lem {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 k) : IsSubmoduleIffPred42 p m) =
        convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 l) := by
  cases l <;> simp

theorem sum_eq_of_zmod_lem_14 {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 k) : IsSubmoduleIffPred42 p m)) l
      (polynomial_rings_iff_lem_218 ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • convexMeasureDef_40 (IsCoreArithmeticEqZeroPred26 k) :
               IsSubmoduleIffPred42 p m)) =
      zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [zmodZmodDef_158, Function.update]

theorem witt_subspace_eq_of_zmod_lem_22 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) := by
  have h := (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) 2).comp
    (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, MatrixLinearNs370.matrix_linear_exists_lem, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem matrix_linear_eq_lem_6608 (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ)
    {u : IsSubmoduleIffPred42 p m}
    (hu : IsPrimeIffPred22 u) : S.IsMatrixLinearExistsPred624 γ lam ι (coreArithmeticDef_62 u) = S.G γ (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι u) := by
  rw [show coreArithmeticDef_62 u = mvpolyPolyDef_42 u (m + 1) from (matrix_linear_eq_lem_1652 u).symm, S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 hγ hu le_rfl]

end CoreArithmeticNs1504

open CoreArithmeticNs1504 in
theorem core_arithmetic_ne_lem_142 : CoreArithmeticNs1504 := by
  intro h_step_hyp_33560 hz p _ _ W _ D S U lam m hU hI ok o ho ξ val_fld_48 ι IsArtinGaloisEqPred2082 hξ h_step_hyp_30254 h_step_hyp_26672 h_lin_indep_not_hyp hunif
  classical
  have coeff_ne_zero_of_val_lem : ∀ a b, IsCoreArithmeticIffPred60 p a ι 1 ≠ IsCoreArithmeticIffPred60 p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)
  have h_step_hyp_42240 : MatrixLinearNs370.MatrixLinearNs1134 IsArtinGaloisEqPred2082 := by
    have := (MatrixLinearNs370.convex_measure_iff_lem_316.1 hunif).1 false
    convert this using 1
    funext ω
    simp [zmodZmodDef_158]
  obtain ⟨I, hI1, h_step_hyp_7284⟩ := h_lin_indep_not_hyp
  obtain ⟨h, h_eq_hyp_9790, hh⟩ := MatrixLinearNs370.conj (Z := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) (Z' := IsArtinGaloisEqPred2082)
      (I := insert (IsCoreArithmeticIffPred60 p m ι 0) I)
    (prime_eq_zero_lem_4 (Finset.mem_insert_self _ _))
        (h_step_hyp_7284.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532) h_step_hyp_42240)
  have core_arithmetic_eq_lem_3242 : Disjoint ({IsCoreArithmeticIffPred60 p m ι 1} : Finset CombinatoricsGraphNs16) (insert (IsCoreArithmeticIffPred60 p m ι 0) I) := by
    simp [hI1, coeff_ne_zero_of_val_lem]
  have hX : MatrixLinearNs370.convex_measure_eq_lem_1760 h X = X :=
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 core_arithmetic_eq_lem_3242.symm (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  obtain ⟨N, hN, mvpoly_poly_ideal_exists_lem_42, hdn⟩ := hξ.1.2 ι IsCoreArithmeticEqZeroPred26 true (fun k => if k = true then 1 else 0) (by simp)
  rw [sum_eq_of_zmod_lem_14] at hN
  have hM := h_step_hyp_33560 p W (m + 1) (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ _ true N h (witt_subspace_eq_of_zmod_lem_22 ι)
    (fun a => (S.convex_measure_prop_lem_1608 ok.pf ok.le).zmod_eq_lem_226 _ a h (witt_subspace_eq_of_zmod_lem_22 ι))
        (fun w a hw => hξ.2.zmod_eq_lem_226 _ w a h (witt_subspace_eq_of_zmod_lem_22 ι) hw) hN
  have heq : (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 h (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) X 0 α)) =
      zmodZmodDef_158 IsArtinGaloisEqPred2082 X 0 := by
    funext b ω
    cases b
    · simpa [zmodZmodDef_158] using congrFun hh ω
    · simpa [zmodZmodDef_158] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨ConvexMeasureCellNs8.map (W.prop_fld_1460 h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [mvpoly_poly_ideal_exists_lem_42, sum_zmod_eq_lem, sum_zmod_eq_lem_20, matrix_linear_eq_lem_6608 S ok.pf lam ι matrix_linear_eq_lem_12532,
      (S.convex_measure_le_lem_3974 ok.pf le_rfl).eqv h _ (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532)]
    exact congrArg _ hX
  · change h • N.deriv_norm_integral_le_lem_2 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_eq_hyp_9790 core_arithmetic_eq_lem_3242
  have h_step_hyp_49262 : MatrixLinearNs370.MatrixLinearNs1134 fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (X ω) := by
    have := (MatrixLinearNs370.convex_measure_iff_lem_316.1 (core_arithmetic_eq_of_zmod_lem_28 hunif
        (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [zmodZmodDef_158] using this
  obtain ⟨h', h_step_hyp_5746, hh'⟩ := MatrixLinearNs370.conj (Z := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o))
      (Z' := fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (X ω))
    (I := {IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1}) (prime_eq_zero_lem_4 (by simp))
    (fun x y hxy => congrArg (MatrixLinearNs370.zmodZmodDef p (o + 1))
        (prime_eq_zero_lem_4 (I := {IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1}) (by simp) hxy))
    (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532) h_step_hyp_49262)
  have has_deriv_eq_lem_62 : Disjoint ({IsCoreArithmeticIffPred60 p o ι 0} : Finset CombinatoricsGraphNs16) {IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1} := by
    simp [fun a b => (coeff_ne_zero_of_val_lem a b).symm]
  have h_step_hyp_4904 : MatrixLinearNs370.convex_measure_eq_lem_1760 h' (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) :=
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_step_hyp_5746 has_deriv_eq_lem_62.symm (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_eq_hyp_8056, h_le_hyp_11326⟩ := h_step_hyp_30254.1.2 ι IsCoreArithmeticEqZeroPred26 false (fun k => if k = false then 1 else 0)
      (by simp)
  rw [sum_eq_of_zmod_lem_14] at hN'
  have hM' := h_step_hyp_33560 p W (o + 1) (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) val_fld_48 _ false N' h' (witt_subspace_eq_of_zmod_lem_22 ι)
    (fun a => (S.convex_measure_prop_lem_1608 ok.pf ok.le).zmod_eq_lem_226 _ a h' (witt_subspace_eq_of_zmod_lem_22 ι))
    (fun w a hw => h_step_hyp_30254.2.zmod_eq_lem_226 _ w a h' (witt_subspace_eq_of_zmod_lem_22 ι) hw) hN'
  have heq' : (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 h'
      (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 α)) =
      fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 X 0 b ω) := by
    funext b ω
    cases b
    · simpa [zmodZmodDef_158] using (congrFun h_step_hyp_4904 ω).trans (congrFun h_step_hyp_26672 ω).symm
    · simpa [zmodZmodDef_158] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨ConvexMeasureCellNs8.map (W.prop_fld_1460 h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_eq_hyp_8056, sum_zmod_eq_lem, core_arithmetic_eq_zero_lem_558, matrix_linear_eq_lem_6608 S ok.pf lam ι matrix_linear_eq_lem_12532,
      (S.convex_measure_le_lem_3974 ok.pf le_rfl).eqv h' _ (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532), h_step_hyp_4904]
  · change h' • N'.deriv_norm_integral_le_lem_2 = _
    rw [h_le_hyp_11326]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_step_hyp_5746 has_deriv_eq_lem_62

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end
