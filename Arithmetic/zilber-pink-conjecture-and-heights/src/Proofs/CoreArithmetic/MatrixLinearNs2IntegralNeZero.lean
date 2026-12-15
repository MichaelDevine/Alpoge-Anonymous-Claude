import Proofs.CoreArithmetic.MatrixLinearNs2ArtinGaloisJoin
import Proofs.CoreArithmetic.MatrixLinearNs2CombinatoricsGraphNs1016
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : IsPolynomialRingsEqPred490 n R}
theorem integral_ne_zero_lem_4 (s : List (Fin n)) : F H s (0 : IsPolynomialRingsEqPred490 n R) = 1 := by simp [F, matrix_linear_ne_zero_lem_14]
theorem core_arithmetic_eq_zero_lem_400 {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ convex_measure_le_lem_54 S ν k) : v ∉ convex_measure_le_lem_54 S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem abs_eq_lem_1014 (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, matrix_linear_ne_zero_lem_14, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem mvpoly_poly_eq_lem_2496 {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : IsPolynomialRingsEqPred490 n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => matrix_eq_lem_446 _ h i _)
variable (A) in
structure CoreArithmeticStepNs2 (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem coeffSumDef_2 (A : Subring R) : ∃ ρ, CoreArithmeticStepNs2 A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : ArtinGaloisNs636 H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ convex_measure_le_lem_54 Λ ν 0)
include γ nd hs
theorem val_mem_lem (hy : ∀ i, i ∉ s → y i = 0) (h_step_hyp_21172 : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν k → z i = 0) : ∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have matrix_linear_le_lem_2338 : ∀ y : IsPolynomialRingsEqPred490 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, matrix_linear_eq_lem_11628]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν k → y i = 0) → (∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν k → z i = 0) → ∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.matrix_linear_mem_lem_1590 (core_arithmetic_iff_lem_22 Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.matrix_linear_mem_lem_1590 (core_arithmetic_iff_lem_22 Λ) h1 0 q
      rw [zero_add, integral_ne_zero_lem_4] at d2 d3
      rw [matrix_linear_le_lem_2338 y hy, e] at d1
      rw [matrix_linear_le_lem_2338 z h_step_hyp_21172] at d3
      have core_arithmetic_le_lem_3474 := matrix_le_lem_144 (core_arithmetic_eq_lem_4456 (core_arithmetic_iff_lem_22 Λ) (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.coreArithmeticDef_100 (y := y - z) (by rw [matrix_linear_eq_lem_7996]; convert sub_mem (add_mem core_arithmetic_le_lem_3474 d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (core_arithmetic_eq_zero_lem_400 t)) i r).trans (hz i r)) hz
theorem core_arithmetic_eq_zero_lem_626 (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ CoreArithmeticNs3786 H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ convex_measure_le_lem_54 Λ μ 0, ∀ w ∈ convex_measure_le_lem_54 Λ μ 0, v + w ∈ convex_measure_le_lem_54 Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, -⟩ := γ.sum_eq_lem_20 (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ convex_measure_le_lem_54 Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((core_arithmetic_iff_lem_422 γ).1 hg).2 c d)⟩
  rw [abs_eq_lem_1014 _ fun j _ c => mvpoly_poly_eq_lem_1986 j fun d => by simp [((m j).1 d).2] at c] at polynomial_rings_eq_lem_4406
  rw [(γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => mvpoly_poly_eq_lem_1986 j fun d => c ((m j).1 d).1, polynomial_rings_eq_lem_4406⟩]
  exact mvpoly_poly_eq_lem_1986 i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : CoreArithmeticStepNs2 A ρ)
include σ
theorem coeff_eq_lem_268 (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) : ∃ a : IsPolynomialRingsEqPred490 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ CoreArithmeticNs3786 H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : IsPolynomialRingsEqPred490 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ CoreArithmeticNs3786 H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs ((core_arithmetic_iff_lem_422 γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, -⟩ := γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs (mul_mem (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) h1 a).1 (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) h1 fun i => ρ (a i) - a i).1)
      have := val_mem_lem γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, mvpoly_poly_eq_lem_1986 i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, polynomial_rings_eq_lem_4406]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, mvpoly_poly_eq_lem_1986, fun i r => ?_, _, mul_mem v1 (submodule_abs_mem_lem_6 (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        matrix_linear_mem_lem_2126 (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← polynomial_rings_eq_lem_4406, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem core_arithmetic_eq_lem_20304 (γ' : ArtinGaloisNs636 H A) (a1 : ∀ i, i ∉ s → a i = 0) (mvpoly_poly_eq_lem_1986 : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (polynomial_rings_eq_lem_4406 : ∀ i, ρ (b i) = b i)
    (h : CoreArithmeticNs286 H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, core_arithmetic_eq_lem_20322⟩ := γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) h1 a
  have p := mul_mem u1 (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) h1 b).1
  rw [e, ← mul_assoc, core_arithmetic_eq_lem_20322, one_mul] at p
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, rfl⟩ := core_arithmetic_eq_zero_lem_670 γ' nd hs (matrix_exists_lem_296 γ γ' ((core_arithmetic_iff_lem_422 γ).2 p) (matrix_linear_mem_lem_2114 γ'.two v1))
  have : ∀ k i, H.wt i ∉ convex_measure_le_lem_54 Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => matrix_linear_ne_zero_lem_38 i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := val_mem_lem γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, mvpoly_poly_eq_lem_1986 i r]) matrix_linear_ne_zero_lem_38 (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← polynomial_rings_eq_lem_4406, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact matrix_linear_mem_lem_1776 i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, integral_ne_zero_lem_4, mul_one] at e
  exact (γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) h1 b).1).unique ⟨mvpoly_poly_eq_lem_1986, rfl⟩ ⟨a1, e⟩
end
theorem sum_eq_lem_2458 (γ : ArtinGaloisNs636 H R) (ν) (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := matrix_linear_eq_zero_lem_982 (H := H) {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', matrix_linear_eq_zero_lem_434, -, hs'⟩ := matrix_linear_eq_zero_lem_982 (H := H) {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) (nd.append matrix_linear_eq_zero_lem_434 fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((core_arithmetic_iff_lem_422 γ).1 hg)
  exact ⟨F H s a, submodule_abs_mem_lem_6 fun i p => matrix_linear_ne_zero_lem_592 (matrix_linear_ne_zero_lem_148 ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    submodule_abs_mem_lem_6 fun i p => matrix_linear_ne_zero_lem_592 (matrix_linear_ne_zero_lem_148 ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, PolynomialRingsNs1660 H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := matrix_linear_eq_lem_3368 σ i
  have linear_recurrence_eq_lem_486 := k i
  have linear_recurrence_eq_lem_500 := k j
  rw [matrix_linear_eq_zero_lem_1654 f, matrix_linear_eq_zero_lem_1654 f] at linear_recurrence_eq_lem_500
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact core_arithmetic_eq_lem_14434 σ i p q e
variable (ν) in
def ArtinGaloisNs2926 : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem matrix_le_lem_206 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  matrix_linear_prop_lem_938 (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [matrix_eq_lem_446 _ h2]; exact matrix_linear_ne_zero_lem_592 p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem matrix_mem_lem_6 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ PolynomialRingsNs1658 H R Ψ) : φ.mapMatrix g ∈ PolynomialRingsNs1658 H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : CoreArithmeticNs654 H R)
variable (H R Λ ν) in
def CoreArithmeticInjNs2 : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ PolynomialRingsNs1658 H _ (ArtinGaloisNs2926 ν)}
  one_mem' := ⟨one_mem _, matrix_mem_lem_6 _ (matrix_linear_mem_lem_1052 (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact matrix_abs_lt_lem_56 p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem CoreArithmeticNs654.core_arithmetic_mem_lem_702 (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ CoreArithmeticInjNs2 H R Λ ν :=
  ⟨matrix_linear_le_lem_1520 (matrix_linear_ne_zero_lem_324 h fun i p q => (k i p q).1), matrix_mem_lem_6 _ (γ.toArtinGaloisNs636.matrix_linear_le_lem_968 (C := ArtinGaloisNs2926 ν) (fun i p q => (k i p q).2) h).2⟩
theorem CoreArithmeticNs654.matrix_exists_lem_64 (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H R Λ) (h : g ∈ CoreArithmeticInjNs2 H R Λ ν) : ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (polynomial_rings_eq_lem_776 Λ (-ν)) ⊤, ∃ v' ∈ CoreArithmeticNs3786 H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (-ν) g h.1 (matrix_eq_lem_2896 e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := combinatorics_graph_eq_lem_2150 γ.toArtinGaloisNs636 v2
  obtain ⟨m', p1, p2⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 m1
  have := mul_mem (mul_mem h (γ.core_arithmetic_mem_lem_702 u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ CoreArithmeticInjNs2 H R Λ ν from ⟨matrix_linear_le_lem_906 inf_le_left p1, matrix_mem_lem_6 _ (mono_le_lem_8 (matrix_linear_mem_lem_1222 p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (core_arithmetic_iff_lem_902.1 c).2)).le)⟩)
  rw [mul_assoc _ v', core_arithmetic_eq_lem_20322, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : CoreArithmeticNs1920 n (ResidueField R)) ∈ PolynomialRingsNs1658 H _ (ArtinGaloisNs2926 ν) := matrix_linear_mem_lem_1052 (zero_mem (ArtinGaloisNs2926 ν)) _
  exact sub_eq_zero.1 (convex_measure_le_lem_3750 ((core_arithmetic_iff_lem_422 (Λ := Λ) (ν := ν) (γ.map (residue R)).toArtinGaloisNs636).1 (matrix_le_lem_206 _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem CoreArithmeticNs654.abelianHeightsDef_4 {ι : Type} {r : ι → CoreArithmeticNs1920 n R} (r1 : ∀ f, r f ∈ CombinatoricsGraphNs300 H Λ ⊤) (r2 : ∀ g ∈ CombinatoricsGraphNs300 H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ CoreArithmeticInjNs2 H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ convex_measure_le_lem_54 Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.submodule_eq_lem_354
  obtain ⟨μ, m1, log_sum_prod_exists_lem⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : CoreArithmeticNs1920 n R}, u ∈ U H ⊤ {v | v ∈ convex_measure_le_lem_54 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ CoreArithmeticInjNs2 H R Λ ν := fun h => γ.core_arithmetic_mem_lem_702 h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.combinatorics_graph_exists_lem_246 m1 m1.mvpoly_poly_eq_lem_14 (J := {y | y ∈ CoreArithmeticInjNs2 H R Λ ν}) (one_mem (CoreArithmeticInjNs2 H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ CoreArithmeticInjNs2 H R Λ ν from c.elim (fun c => γ.core_arithmetic_mem_lem_702 (matrix_linear_ne_zero_lem_592 (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := matrix_linear_eq_lem_3368 σ i
        have := log_sum_prod_exists_lem k
        rw [matrix_linear_eq_zero_lem_1654 f, matrix_linear_eq_zero_lem_1654 f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨matrix_linear_le_lem_2054 p q trivial, by
        rw [matrix_eq_lem_446 _ γ.two, (residue_eq_zero_iff _).2 c, matrix_linear_ne_zero_lem_14]; exact matrix_linear_mem_lem_1052 (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have polynomial_rings_le_lem_1128 : t * y ∈ CoreArithmeticInjNs2 H R Λ ν := mul_mem ⟨matrix_linear_ne_zero_lem_222 t1, matrix_mem_lem_6 _ (matrix_linear_ne_zero_lem_396 (ArtinGaloisNs2926 ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := r1 f
  obtain ⟨μ', d1⟩ := det_sum_exists_lem w.symm μ
  by_cases h : ∃ i, H.wt i ∈ convex_measure_le_lem_54 Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ y ∈ CoreArithmeticNs3786 H Λ ⊤ μ', u * r f = r f * y :=
      matrix_linear_prop_lem_938 (P := fun u => ∃ y ∈ CoreArithmeticNs3786 H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := c2.pass γ.toArtinGaloisNs636 c1 p q.1
        ⟨_, matrix_linear_mem_lem_2126 (A := ⊤) matrix_linear_eq_lem_9940 (by rw [e1, d1]; exact q.2) trivial, matrix_linear_eq_lem_662 a⟩) (fun a b ⟨y, core_arithmetic_le_lem_1694, y2⟩ ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ =>
          ⟨y * z, mul_mem core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776, by rw [mul_assoc, matrix_linear_ne_zero_lem_38, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := sum_eq_lem_2458 γ.toArtinGaloisNs636 ν mvpoly_poly_eq_lem_1986
    exact ⟨μ', v, v1, _, mul_mem (lo v2) polynomial_rings_le_lem_1128, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, polynomial_rings_eq_lem_4406]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := det_sum_exists_lem w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have linear_recurrence_eq_lem_486 : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.toArtinGaloisNs636 c1 i
    rw [← d3, ← e]
    exact log_sum_prod_exists_lem j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have linear_recurrence_eq_lem_500 : ∀ v, MatrixLinearProductsNs H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
    have witt_subspace_eq_lem_336 := e2 i q
    have core_arithmetic_exists_lem_182 := linear_recurrence_eq_lem_486 i p
    have matrix_linear_ne_zero_lem_334 := linear_recurrence_eq_lem_486 j (artin_galois_mem_lem_760 e p)
    rw [matrix_linear_eq_zero_lem_1654 e, matrix_linear_eq_zero_lem_1654 e] at matrix_linear_ne_zero_lem_334
    rw [dotProduct_add] at witt_subspace_eq_lem_336
    omega
  obtain rfl := σ.core_arithmetic_eq_lem_11292 e1 (fun v p => (linear_recurrence_eq_lem_500 v p).1) (fun v p => (linear_recurrence_eq_lem_500 v p).2) matrix_linear_eq_lem_12938 fun v => combinatoricsGraphDef_634 v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := sum_eq_lem_2458 γ.toArtinGaloisNs636 ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, matrix_mem_lem_6 _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ polynomial_rings_le_lem_1128), Or.inl (by simp only [mul_assoc])⟩
end

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
