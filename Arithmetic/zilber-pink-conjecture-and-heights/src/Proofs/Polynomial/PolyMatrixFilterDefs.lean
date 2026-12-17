import Proofs.Matrix.MatrixComplexEventually6
import Proofs.General.AuxLemmas1669
import Proofs.Polynomial.PolyMatrixSubmoduleLe6
import Proofs.Matrix.MatrixDetComplex85

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs5707
open aux_sym_6671 Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [AuxNs165 ℝ α] {f : α → ℝ}
class aux_sym_5800 (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.aux_sym_326 j ∧ ∀ i, |p.coeff i| ≤ s.aux_sym_326 j
instance aux_decl_338 {p : ℤ[X]} [u : aux_sym_5800 s p i] [h : aux_sym_360 ℝ s f j] : aux_sym_360 ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) j := ⟨h.c⟩
  have : aux_sym_2733 s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, aux_sym_2733 s (p.coeff k).natAbs i := fun k => .aux_lem_90 (u.h.2 k)
  (inferInstance : aux_sym_360 ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.aux_decl_314 fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance aux_decl_43 {G : aux_sym_5046 n ℤ[X]} [∀ x y, aux_sym_5800 s (G x y) i] [h : aux_sym_360 ℝ s f j] : aux_sym_360 ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .aux_decl_68 h.up.c fun x y => aux_decl_338 (p := G x y)
end

variable {D : AuxStruct54} {R b : ℕ} {F : ℕ → ℕ}
theorem aux_sym_8198 (s : aux_sym_2788 D R) : ∃ a : Fin (D.n + 1) → aux_sym_3583 D.n ℤ, (∀ l, (∃ x ∈ D.X, aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := aux_lem_25851 (AuxNs4961.aux_sym_7269 s.1) (aux_lem_13881 (aux_sym_10768 s.1) 100) (aux_decl_194 D) (AuxNs4961.aux_eq_lem_6854 (j := 1) (k := 100)).le
  have t := AuxNs4961.ad s.1 (AuxNs4961.aux_sym_255 s.1 (j := 101) le_rfl le_rfl) (AuxNs4961.aux_sym_2745 s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → aux_sym_3583 D.n ℤ} {G : Fin (D.n + 1) → aux_sym_5046 D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, aux_sym_2639.AuxNs4721 D (a l) R (G l) (q l) (μ l))
include c
theorem aux_lem_7456 (s : aux_sym_2788 D R) : aux_sym_6662 (A 150 R) (AuxStruct23 R G q) := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 s.1
  have : aux_sym_4596 (aux_sym_10768 s.1) D 0 := ⟨s⟩
  have : ∀ l, aux_sym_5800 (aux_sym_10768 s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, aux_sym_5800 (aux_sym_10768 s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold AuxStruct23
  exact aux_lem_13881 (aux_sym_10768 s.1) 150
omit c
theorem aux_sym_228 (g : AuxStruct114 F) (e : auxDef_3471 F) : aux_sym_10033 (aux_sym_8270 F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := aux_sym_8198 s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => AuxNs1431.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (aux_le_lem_3118 g R (i := 0)))
  have t := aux_lem_3922 g s 13
  have : aux_sym_4596 (aux_sym_10768 t.1) D 0 := ⟨t⟩
  exact (aux_decl_503 c (u := (aux_sym_10768 t.1).aux_sym_326 151) (AuxNs4961.aux_sym_2745 t.1 (a := 1) (j := 151) (by omega))
    (aux_lem_25851 (AuxNs4961.aux_sym_7269 t.1) (aux_lem_7456 c t) (eventually_filter_lem_32 c sp) (AuxNs4961.aux_eq_lem_6854 (j := 1) (k := 150)).le)
    ((aux_sym_5 (aux_sym_10768 t.1) _ 170).trans ((aux_le_lem_3118 g R (j := 170) (k := 40)).trans (aux_le_lem_3286 g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (aux_lem_19794 (J.aux_lem_28344 g (a := 0) (by omega) R) m)⟩

end aux_sym_4729.aux_sym_3388.AuxNs5707
