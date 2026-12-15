import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

namespace WittSubspaceMainNs6

section h_step_hyp_15738
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def WittSubspaceMainNs {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem combinatorics_graph_iff_lem_490 {R : Type} [CommRing R] {x y : WittVector p R} :
    WittSubspaceMainNs m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem WittSubspaceMainNs.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : WittSubspaceMainNs m x y)
    (h' : WittSubspaceMainNs m y z) : WittSubspaceMainNs m x z := Eq.trans h h'

private theorem WittSubspaceMainNs.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : WittSubspaceMainNs m x x')
    (h' : WittSubspaceMainNs m y y') : WittSubspaceMainNs m (x + y) (x' + y') := by
  unfold WittSubspaceMainNs at *
  rw [map_add, map_add, h, h']

private theorem WittSubspaceMainNs.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : WittSubspaceMainNs m x x')
    (h' : WittSubspaceMainNs m y y') : WittSubspaceMainNs m (x * y) (x' * y') := by
  unfold WittSubspaceMainNs at *
  rw [map_mul, map_mul, h, h']

private theorem WittSubspaceMainNs.core_arithmetic_prop_lem_8 {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, WittSubspaceMainNs m (f a) (g a)) : WittSubspaceMainNs m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold WittSubspaceMainNs at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem witt_subspace_lt_lem_196 {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem witt_coeff_le_lem_6 {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := ConvexMeasureNs106 fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]

private theorem witt_eq_lem_72 {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : ArtinGaloisNs1088 p ι T) (l : ι) :
    WittSubspaceMainNs m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (threeSiteGhzOrWittVar p _ R l)) (η l) := by
  rw [combinatorics_graph_iff_lem_490]
  intro j hj
  rw [WittVector.map_coeff, witt_coeff_le_lem_6, witt_subspace_lt_lem_196 hj]
  exact aeval_X _ _

private theorem witt_subspace_eq_lem_3434 {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : ArtinGaloisNs1088 p ι A} (h : ∀ l, WittSubspaceMainNs m (z l) (z' l)) (Q : CoreArithmeticNs16 R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact combinatorics_graph_iff_lem_490.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem computable_eq_lem_1182 {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : ArtinGaloisNs1088 p ι A) (Q : CoreArithmeticNs16 K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem coeff_mem_of_mvpoly_poly_lem_84 {ι μ S : Type} [CommRing S]
    (η : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : μ => m + 1)) (P : CoreArithmeticNs16 S fun _ : ι => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end h_step_hyp_15738

section ConvexMeasureNs1754
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (CoreArithmeticNs16 S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * threeSiteGhzOrWittVar p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : CombinatoricsGraphNs4 fun _ : κ => m + 1) (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) :
    MatrixLinearNs166 K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => threeSiteGhzOrWittVar p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem coeff_eq_of_witt_matrix_lem_4 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : CombinatoricsGraphNs4 fun _ : κ => m + 1) (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => threeSiteGhzOrWittVar p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := computable_eq_lem_1182 (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => threeSiteGhzOrWittVar p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : CoreArithmeticNs16 S fun _ : μ => m + 1 => P.coeff I) (witt_subspace_eq_lem_3434 (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine WittSubspaceMainNs.core_arithmetic_prop_lem_8 _ fun k => WittSubspaceMainNs.mul ?_ ?_
  · rw [combinatorics_graph_iff_lem_490]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [witt_coeff_le_lem_6, witt_subspace_lt_lem_196 hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [combinatorics_graph_iff_lem_490]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [witt_coeff_le_lem_6, witt_coeff_le_lem_6, witt_subspace_lt_lem_196 hj, witt_subspace_lt_lem_196 hj]
    exact map_X (e : (CoreArithmeticNs16 K fun _ : κ × μ => m + 1) →+* S) _

private theorem witt_subspace_eq_of_mvpoly_poly_lem_494 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : ArtinGaloisNs1088 p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : MatrixLinearNs166 K (m + 1) ι) :
    mvpolyPolyDerivDef_50 p m x (ν * a) Q = ev S _ (row p m a) (mvpolyPolyDerivDef_50 p m x ν Q) := by
  rw [mvpolyPolyDerivDef_50, mvpolyPolyDerivDef_50, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), computable_eq_lem_1182]
  symm
  apply witt_subspace_eq_lem_3434
  intro l
  simp only [map_add, map_sum, map_mul]
  refine WittSubspaceMainNs.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (WittSubspaceMainNs.add ?_ (WittSubspaceMainNs.core_arithmetic_prop_lem_8 _ fun k => WittSubspaceMainNs.mul ?_ ?_)) ?_
  · rw [combinatorics_graph_iff_lem_490]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [combinatorics_graph_iff_lem_490]; intro j _; simp [WittVector.map_coeff, ev]
  · exact witt_eq_lem_72 (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          threeSiteGhzOrWittVar p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem witt_subspace_eq_of_witt_matrix_lem_4 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : ArtinGaloisNs1088 p κ S) (a : Matrix κ μ (WittVector p S)) (Q : MatrixLinearNs166 K (m + 1) κ) :
    mvpolyPolyDerivDef_50 p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [mvpolyPolyDerivDef_50, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), computable_eq_lem_1182]
  symm
  apply witt_subspace_eq_lem_3434
  intro l
  simp only [Pi.add_apply, ArtinGaloisNs1088.map, map_add]
  refine WittSubspaceMainNs.add ?_ ?_
  · rw [combinatorics_graph_iff_lem_490]; intro j _; simp [WittVector.map_coeff, ev]
  · exact witt_eq_lem_72 (row p m a) l

end ConvexMeasureNs1754

section h_step_hyp_46068
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def zmod_eq_of_measurable_lem_2 {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem mvpoly_poly_mono_mem_lem_6 {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (zmod_eq_of_measurable_lem_2 (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem mvpoly_poly_mem_lem_260 {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ zmod_eq_of_measurable_lem_2 w 0 := by
  rw [zmod_eq_of_measurable_lem_2, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem witt_subspace_prop_lem_598 {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    zmod_eq_of_measurable_lem_2 (K := K) w a * zmod_eq_of_measurable_lem_2 w c ≤ zmod_eq_of_measurable_lem_2 w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [zmod_eq_of_measurable_lem_2, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy core_arithmetic_eq_lem_15176)

private theorem mvpoly_poly_mem_lem_312 {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ zmod_eq_of_measurable_lem_2 w n := by
  rw [zmod_eq_of_measurable_lem_2, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def MatrixLinearNs130 {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (ConvexMeasureNs106 fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (CoreArithmeticNs16 S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem sum_mem_of_witt_lem_10 {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (ConvexMeasureNs106 fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (matrix_linear_le_lem_250 : ∀ a b, MatrixLinearNs130 (p := p) Φ ω γ a → MatrixLinearNs130 Φ ω γ b → MatrixLinearNs130 Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (CoreArithmeticNs16 S fun _ : μ => m + 1)} (h : ∀ k, MatrixLinearNs130 Φ ω γ (f k)) :
    MatrixLinearNs130 Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact matrix_linear_le_lem_250 _ _ (h k) ih

omit [Fact p.Prime] in
private theorem sum_eq_lem_2476 {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (absDef_436 p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, absDef_436, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_3278 {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2622 {ι : Type} [Finite ι] (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end h_step_hyp_46068

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem sum_eq_lem_20 (hS : CoreArithmeticNs160) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : CombinatoricsGraphNs4 fun _ : κ => m + 1) (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) {b : CombinatoricsGraphNs4 fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, absDef_436 p b (i, k) : ℕ) : ℤ) - absDef_436 p I' i) +
        ∑ k, c k * (((∑ i, absDef_436 p b (i, k) : ℕ) : ℤ) - absDef_436 p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (CoreArithmeticNs16 K fun _ : κ × μ => m + 1) μ
    (zmod_eq_of_measurable_lem_2 fun v : ConvexMeasureNs106 (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : ConvexMeasureNs106 (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (mvpoly_poly_mono_mem_lem_6 _) (mvpoly_poly_mem_lem_260 _) (witt_subspace_prop_lem_598 _)
  dsimp only at h
  obtain ⟨matrix_linear_le_lem_250, hmul, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  have hη : ∀ i, MatrixLinearNs130 (p := p) (m := m)
      (zmod_eq_of_measurable_lem_2 (K := K) fun v : ConvexMeasureNs106 (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : ConvexMeasureNs106 (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => threeSiteGhzOrWittVar p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine sum_mem_of_witt_lem_10 (fun a b ha hb => (matrix_linear_le_lem_250 _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, witt_coeff_le_lem_6, witt_subspace_lt_lem_196 hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply mvpoly_poly_mem_lem_312
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [witt_coeff_le_lem_6, witt_subspace_lt_lem_196 hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert mvpoly_poly_mem_lem_260 (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := matrix_linear_eq_of_mvpoly_poly_lem_12 κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := sum_eq_lem_2476 (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := sum_eq_lem_2476 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have matrix_linear_eq_lem_9940 := sum_eq_lem_2476 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have matrix_linear_eq_lem_662 : (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_lem_662] at hbw
  rw [e1, e2, matrix_linear_eq_lem_9940, ← witt_subspace_eq_lem_3278 hΓ, ← witt_subspace_eq_lem_3278 hΓ, ← witt_subspace_eq_lem_2622] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (absDef_436 p b (i, k) : ℤ))]
  linarith

end Main

end WittSubspaceMainNs6

open WittSubspaceMainNs6 in
theorem witt_subspace_eq_lem_3398 : WittSubspaceMainNs6 := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := sum_eq_lem_20 hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun linear_recurrence_eq_lem_476 => ?_, by omega⟩
    · have hp := sum_eq_lem_20 hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := sum_eq_lem_20 hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, absDef_436 p b (i0, k) : ℕ) : ℤ) = absDef_436 p I' i0 := by
        by_contra coeff_ne_zero_of_val_lem
        rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := sum_eq_lem_20 hS hΓ 0 (fun k => if k = linear_recurrence_eq_lem_476 then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := sum_eq_lem_20 hS hΓ 0 (fun k => if k = linear_recurrence_eq_lem_476 then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, absDef_436 p b (i, linear_recurrence_eq_lem_476) : ℕ) : ℤ) = absDef_436 p I linear_recurrence_eq_lem_476 := by
        by_contra coeff_ne_zero_of_val_lem
        rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h <;> nlinarith
      exact_mod_cast this
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_494, coeff_mem_of_mvpoly_poly_lem_84]
    exact Finset.sum_congr rfl fun I' _ => by rw [coeff_eq_of_witt_matrix_lem_4]
  · rw [witt_subspace_eq_of_witt_matrix_lem_4, coeff_mem_of_mvpoly_poly_lem_84]
    exact Finset.sum_congr rfl fun I' _ => by rw [coeff_eq_of_witt_matrix_lem_4]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

theorem polynomial_rings_prop_lem_402 : IsSubmoduleMatrixPrimeExistsPred2 → WittSubspaceBoundedNs → WittSubspaceInductionNs → IsSubmodulePrimeCoeffLePred →
    IsWittSubmoduleMatrixNeZeroPred → IsWittSubspaceEqPred1000 := by
  intro hG h_le_hyp_2146 h_exists_hyp_44 h_step_hyp_37596 hSE val_fld_5846 h_ne_zero_hyp_538 h_mem_hyp_686 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ h_eq_hyp_7758 hB hQ h_step_hyp_7896 h_mem_hyp_2074 h_le_hyp_4390 hidx h_step_hyp_57022
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_ne_zero_hyp_538 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_le_hyp_4390 hidx
  rw [h1 ν]
  refine hSE val_fld_5846 p m c d K S ι κ η ν w 𝔅 k G h_mem_hyp_2074 ?_ h4
  refine h_step_hyp_37596 h_exists_hyp_44 h_mem_hyp_686 p m B d K _ ι (mvpolyPolySubmoduleDef_6 𝔅) G h_eq_hyp_7758 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine h_le_hyp_2146 p m B T K _ ι κ Q (ArtinGaloisNs1088.map C x) (wittMatrixDef_26 p m S ι κ) a k I ha h_step_hyp_7896 h_step_hyp_57022 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (mvpolyPolySubmoduleDef_6 𝔅).zero_mem)

end Arithmetic2.FixedDegree

end
