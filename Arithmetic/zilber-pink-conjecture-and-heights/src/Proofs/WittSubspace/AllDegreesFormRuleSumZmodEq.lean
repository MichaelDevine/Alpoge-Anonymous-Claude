import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceRuleNs
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

theorem sum_zmod_eq_lem_50 {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    MatrixLinearNs1134 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact IsConvexMeasureExistsPred82.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem matrix_eq_lem_2976 : IsFrame (1 : Matrix Unit Unit (WittSubspaceNs46 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem matrix_prop_lem_42 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittSubspaceNs46 p) (hr : r a = 1) :
    IsFrame (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittSubspaceNs46 p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittSubspaceNs46 p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

theorem matrix_sum_zmod_eq_lem_4 (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittSubspaceNs46 p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d IsConvexMeasureExistsPred82 (sum_zmod_eq_lem_50 IsConvexMeasureExistsPred82 L ha) matrix_eq_lem_2976
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (sum_zmod_eq_lem_50 IsConvexMeasureExistsPred82 L ha)] at h
  rw [h]
  rfl

theorem matrix_eq_of_zmod_lem_16 (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (r s : A → WittSubspaceNs46 p) (hw : IsFrame (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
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

theorem witt_subspace_eq_of_witt_teichmuller_lem (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : AlgClosureLoc6 p} (w : Matrix Unit A (WittSubspaceNs46 p))
    (ha : w () a = 1) (hb : w () b = (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := matrix_prop_lem_42 hab (w ()) ha
  have fr' := matrix_prop_lem_42 (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have h_step_hyp_24042 : ∀ k, core_arithmetic_eq_of_matrix_lem_476 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold core_arithmetic_eq_of_matrix_lem_476
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.wittSubspaceDef_454 Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) IsConvexMeasureExistsPred82 fr h_step_hyp_24042
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : WittSubspaceNs46 p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← matrix_eq_of_zmod_lem_16 F IsConvexMeasureExistsPred82 _ _ fr, ← sh, matrix_eq_of_zmod_lem_16 F IsConvexMeasureExistsPred82 _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → WittSubspaceNs46 p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : WittSubspaceNs46 p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, matrix_sum_zmod_eq_lem_4 F IsConvexMeasureExistsPred82 _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem witt_subspace_eq_of_witt_teichmuller_lem_2 (F : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (AlgClosureLoc6 p)ˣ) (w : Matrix Unit A (WittSubspaceNs46 p))
    (ha : w () a = 1) (hb : w () b = (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (u : AlgClosureLoc6 p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : ConvexMeasureCellNs8 W.M} (hN : IsZmodPropPred24 ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : IsFrame (Matrix.of fun (_ : Unit) β => (L β : WittSubspaceNs46 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : wittTeichmullerMatrixDef_2 b u (Matrix.of fun (_ : Unit) β => (L β : WittSubspaceNs46 p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [wittTeichmullerMatrixDef_2, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [wittTeichmullerMatrixDef_2, L, ha, lb]
    · simp [wittTeichmullerMatrixDef_2, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : WittSubspaceNs46 p)) d u fr
  rw [sc] at h
  rw [← matrix_sum_zmod_eq_lem_4 F IsConvexMeasureExistsPred82 L hL d]
  exact h

end Rule

theorem witt_subspace_eq_lem_2438 (lim : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : IsPrimeEventuallyPred8 p x y) (hx' : IsPrimeEventuallyPred8 p x' y')
    (sum_ne_zero_of_abs_lem : ∃ C : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := sum_ne_zero_of_abs_lem
  obtain ⟨c', hc'⟩ := hx'
  have hy' : IsPrimeEventuallyPred8 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem witt_subspace_eq_of_zmod_lem_30 {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω)
    (a : A) : MatrixLinearNs1134 fun ω (_ : Unit) => Z a ω := by
  have h := sum_zmod_eq_lem_50 IsConvexMeasureExistsPred82 (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (U : Set ℝ) [W.IsDense]

theorem witt_subspace_eq_of_zmod_lem_18 (hγ : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U)) {m o : ℕ} (ho : o < m + 1) {L : towerBound → ZMod (p ^ (m + 1))}
    (hL : MatrixLinearNs1134 fun ω (_ : Unit) => L ω) :
    S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1) (fun _ : Unit => fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : MatrixLinearNs1134 fun ω (_ : Unit) => MatrixLinearNs370.zmodZmodDef p (o + 1) (L ω) :=
    core_arithmetic_eq_of_zmod_lem_28 hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.combinatorics_graph_eq_lem_618 hγ hL', S.combinatorics_graph_eq_lem_618 hγ hL, Fin.val_last]
  rw [← S.convex_measure_eq_zero_lem_166 (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end WittSubspaceRuleNs

end Arithmetic2.AllDegreesForm
