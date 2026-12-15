module
public import Proofs.AbelianHeights.AbelianHeightsNs304FieldMatrixLinearNs2774
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmetic714

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem core_arithmetic_mem_of_coeff_lem_6 {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, matrix_linear_le_lem_238⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, matrix_linear_le_lem_238, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem val_ne_zero_lem_8 {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem core_arithmetic_ne_zero_lem_572 (P : MatrixLinearNs718) : P.u ≠ 0 := fun h => discr_ne_zero_lem_16 P.τ (by rw [← P.matrix_linear_eq_lem_10600, h]; simp)
theorem core_arithmetic_eq_lem_8390 (P : MatrixLinearNs718) : discrMatrixDef P.τ = P.c₄ ^ 3 := by
  rw [← core_arithmetic_eq_lem_20694.2.2.2.1, zmodDef_170, ← P.matrix_linear_eq_lem_10600, MatrixLinearNs718.c₄]; ring
theorem core_arithmetic_eq_lem_692 (P : MatrixLinearNs718) : discrMatrixDef P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.matrix_linear_eq_lem_10600
  have := core_arithmetic_ne_zero_lem_572 P
  rw [abelianHeightsDef_74] at h
  rw [core_arithmetic_eq_lem_8390, MatrixLinearNs718.c₄, MatrixLinearNs718.c₆]
  field_simp
  linear_combination (-1728) * h
theorem core_arithmetic_eq_lem_3526 (τ : ℍ) : ∃ P : MatrixLinearNs718, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_74 τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def arithmeticAction (g : SL(2, ℤ)) (P : MatrixLinearNs718) : MatrixLinearNs718 := ⟨g • P.τ, CoreArithmeticNs172.abelianHeightsDef_82 g P.τ ^ 2 * P.u, by
  rw [(CoreArithmeticNs172.abelian_heights_eq_lem_1330 g P.τ).2.2, ← P.matrix_linear_eq_lem_10600]; ring⟩
theorem core_arithmetic_ne_zero_lem_224 (g : SL(2, ℤ)) (P : MatrixLinearNs718) : CoreArithmeticNs172.abelianHeightsDef_82 g P.τ ≠ 0 := fun h => core_arithmetic_ne_zero_lem_572 (arithmeticAction g P) (by simp [arithmeticAction, h])
theorem core_arithmetic_eq_lem_5728 (g : SL(2, ℤ)) (P : MatrixLinearNs718) : (arithmeticAction g P).c₄ = P.c₄ := by
  have := core_arithmetic_ne_zero_lem_224 g P
  simp only [arithmeticAction, MatrixLinearNs718.c₄, (CoreArithmeticNs172.abelian_heights_eq_lem_1330 g P.τ).1]; field_simp
theorem core_arithmetic_eq_lem_12522 (g : SL(2, ℤ)) (P : MatrixLinearNs718) : (arithmeticAction g P).c₆ = P.c₆ := by
  have := core_arithmetic_ne_zero_lem_224 g P
  simp only [arithmeticAction, MatrixLinearNs718.c₆, (CoreArithmeticNs172.abelian_heights_eq_lem_1330 g P.τ).2.1]; field_simp
def zmodZmodDef_94 (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := zmodZmodDef N (g⁻¹).1 *ᵥ a
theorem zmod_le_lem_74 (X Y : MatrixLinearNs2774) : zmodZmodDef N (X * Y) = zmodZmodDef N X * zmodZmodDef N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem zmod_eq_lem_222 (a : Fin 2 → ZMod N) : zmodZmodDef_94 1 a = a := by simp [zmodZmodDef_94, zmodZmodDef]
theorem inj_eq_of_zmod_lem (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : zmodZmodDef_94 (g * h) a = zmodZmodDef_94 h (zmodZmodDef_94 g a) := by
  rw [zmodZmodDef_94, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (zmod_le_lem_74 (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem inj_zmod_ne_zero_lem (g : SL(2, ℤ)) : Function.Injective (zmodZmodDef_94 (N := N) g) := fun a b e => by
  simpa only [← inj_eq_of_zmod_lem, mul_inv_cancel, zmod_eq_lem_222] using congrArg (zmodZmodDef_94 g⁻¹) e
theorem zmod_ne_zero_lem_14 (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : zmodZmodDef_94 g a ≠ 0 :=
  fun e => h (inj_zmod_ne_zero_lem g (e.trans (mulVec_zero _).symm))
theorem core_arithmetic_eq_of_zmod_lem_172 [Fact (1 < N)] (g : SL(2, ℤ)) (P : MatrixLinearNs718) (a : Fin 2 → ZMod N) : (arithmeticAction g P).x N a = P.x N (zmodZmodDef_94 g a) := by
  have := core_arithmetic_ne_zero_lem_224 g P
  have e := CoreArithmeticNs172.zmod_eq_of_prime_lem_52 N g (zmodZmodDef_94 g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ zmodZmodDef_94 g a = zmodZmodDef_94 g⁻¹ (zmodZmodDef_94 g a) by rw [zmodZmodDef_94.eq_1 g⁻¹, inv_inv], ← inj_eq_of_zmod_lem,
    mul_inv_cancel, zmod_eq_lem_222] at e
  simp only [arithmeticAction, MatrixLinearNs718.x, e]; field_simp

variable (O N) in
def CoreArithmeticHomNs2 [Fact (1 < N)] : Subring (MatrixLinearNs718 → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), CoreArithmeticNs868 N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.core_arithmetic_prop_lem_926 B).add (add_comm B A ▸ c.core_arithmetic_prop_lem_926 A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.sum_mem_lem_8 (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem core_arithmetic_mem_of_coeff_lem_8 {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : CoreArithmeticNs868 N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : MatrixLinearNs718 => f P.τ) ∈ CoreArithmeticHomNs2 O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem core_arithmetic_mem_lem_982 {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : PolynomialRingsNs2194 N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : MatrixLinearNs718 => f P.τ) ∈ CoreArithmeticHomNs2 O N := core_arithmetic_mem_of_coeff_lem_8 (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem core_arithmetic_mem_lem_174 {c : ℂ} (h : c ∈ O) : (fun _ : MatrixLinearNs718 => c) ∈ CoreArithmeticHomNs2 O N := by
  obtain ⟨f, A, φ, a, b⟩ := (CoreArithmeticHomNs2 O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.sum_mem_lem_8 c, fun P => by simp [← b]⟩
theorem core_arithmetic_eq_lem_24500 {F : MatrixLinearNs718 → ℂ} (h : F ∈ CoreArithmeticHomNs2 O N) (inv : ∀ g P, F (arithmeticAction g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (discrMatrixDef P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := core_arithmetic_eq_lem_788 O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := core_arithmetic_eq_lem_3526 τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def convexMeasureDef_8 (P : MatrixLinearNs718) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : MatrixLinearNs718 → ℂ) : Prop := ∃ φ ∈ CoreArithmeticHomNs2 O N, F = φ * convexMeasureDef_8 ^ k
theorem Hom.mul {k l : ℕ} {F G : MatrixLinearNs718 → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : MatrixLinearNs718 → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.core_arithmetic_prop_lem_8 {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → MatrixLinearNs718 → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → MatrixLinearNs718 → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.core_arithmetic_prop_lem_8 fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.sumDef_340 {k : ℕ} {F : MatrixLinearNs718 → ℂ} (a : Hom O N (6 * k) F) : F ∈ CoreArithmeticHomNs2 O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := discr_eq_lem_12 N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert core_arithmetic_mem_of_coeff_lem_8 (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, convexMeasureDef_8, div_pow, P.matrix_linear_eq_lem_10600, discr_eq_lem_68]; field_simp
theorem core_arithmetic_eq_lem_22564 : Hom O N 2 MatrixLinearNs718.c₄ := by
  obtain ⟨d, h⟩ := core_arithmetic_eq_lem_15006 N (zero_lt_one.trans Fact.out)
  exact ⟨_, core_arithmetic_mem_of_coeff_lem_8 h (by simp), funext fun P => by simp only [MatrixLinearNs718.c₄, core_arithmetic_eq_lem_5230, Pi.mul_apply, Pi.pow_apply, convexMeasureDef_8]; ring⟩
theorem core_arithmetic_eq_lem_7992 : Hom O N 3 MatrixLinearNs718.c₆ := by
  obtain ⟨d, h⟩ := core_arithmetic_eq_lem_19512 N (zero_lt_one.trans Fact.out)
  exact ⟨_, core_arithmetic_mem_of_coeff_lem_8 h (by simp), funext fun P => by simp only [MatrixLinearNs718.c₆, discr_eq_lem_38, Pi.mul_apply, Pi.pow_apply, convexMeasureDef_8]; ring⟩
end
end AbelianHeightsNs304.A
