import Proofs.MatrixLinear.ArtinGaloisNs1648CoreArithmeticEq
import Proofs.ArtinGalois.ArtinGaloisNs1648NatDegEq
import Proofs.ArtinGalois.ArtinGaloisNs1648WittWittMvpoly

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
open ArtinGaloisNs1868.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def CombinatoricsGraphNs172 (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ matrixDef_200 (n • (val_iff_lem_160 K f)⁻) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(matrixDef_200 _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem artin_galois_iff_lem_266 {n : ℕ} {x : L} : x ∈ CombinatoricsGraphNs172 W f n ↔ x ∈ matrixDef_200 (n • (val_iff_lem_160 K f)⁻) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V := Iff.rfl

theorem artin_galois_eq_lem_6724 {x y : L} {p q : K[X]} (hp : IsMatrixLinearEqPred782 f x p) (hq : IsMatrixLinearEqPred782 f y q) : IsMatrixLinearEqPred782 f (x + y) (p + q) := by
  rw [IsMatrixLinearEqPred782, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem artin_galois_eq_lem_1518 {x : L} {p : K[X]} (hp : IsMatrixLinearEqPred782 f x p) (c : K) : IsMatrixLinearEqPred782 f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [IsMatrixLinearEqPred782, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem artin_galois_eq_lem_6308 {x : L} {p : K[X]} (hp : IsMatrixLinearEqPred782 f x p) : IsMatrixLinearEqPred782 f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [IsMatrixLinearEqPred782, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem artin_galois_eq_lem_9076 : IsMatrixLinearEqPred782 f (0 : L) (0 : K[X]) := by simp [IsMatrixLinearEqPred782]

theorem artin_galois_eq_lem_7958 (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : IsMatrixLinearEqPred782 f x p) (hq : IsMatrixLinearEqPred782 f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ CombinatoricsGraphNs172 W f n, ∃ P : Fin d → W[X], (∀ a, IsMatrixLinearEqPred782 f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact artin_galois_eq_lem_6724 f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using artin_galois_eq_lem_9076 (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := artin_galois_eq_lem_1518 f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change IsMatrixLinearEqPred782 f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [CoreArithmeticNs2252 K L]

theorem artin_galois_le_lem_2998 {n : ℕ} (hf : f ≠ 0) : CombinatoricsGraphNs172 W f n ≤ CombinatoricsGraphNs172 W f (n + 1) := fun x hx =>
  ⟨artin_galois_le_lem_3462 (fun P => by
    have := (deg_le_lem_64 (k := K) hf).tensor_liouville_le_lem_6 P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem artin_galois_ne_zero_lem_232 (hf : f ≠ 0) : f ∈ matrixDef_200 ((val_iff_lem_160 K f)⁻) := artin_galois_iff_lem_392.2 fun P => by
  rw [deg_le_lem_64 hf P]; exact le_max_right _ _

theorem artin_galois_mem_lem_98 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, f ∈ V.V) {x : L} (hx : x ∈ CombinatoricsGraphNs172 W f n) :
    f * x ∈ CombinatoricsGraphNs172 W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := artin_galois_mem_lem_690 (artin_galois_ne_zero_lem_232 f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem core_arithmetic_le_lem_3260 {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, artin_galois_le_lem_2998 W f hf hx, P, hP, rfl⟩

theorem artin_galois_mem_lem_592 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, f ∈ V.V) {v} (core_arithmetic_eq_lem_15176 : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := core_arithmetic_eq_lem_15176
  refine ⟨f * x, artin_galois_mem_lem_98 W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact artin_galois_eq_lem_6308 f (hP a)

theorem nat_deg_le_lem_14 (hf : Transcendental K f)
    (polynomial_rings_eq_lem_148 : ∀ x, x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : CoreArithmeticNs226 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (matrix_linear_mem_lem_1702 : ∀ x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f⁻¹, ∃ q : K[X], IsMatrixLinearEqPred782 f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ matrixDef_200 (C • (val_iff_lem_160 K f)⁻)) {n : ℕ} {v} (core_arithmetic_eq_lem_15176 : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := core_arithmetic_eq_lem_15176
  have hm : x * β a ∈ matrixDef_200 ((n + C) • (val_iff_lem_160 K f)⁻) := by
    rw [add_smul]; exact artin_galois_mem_lem_690 hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact nat_deg_le_lem_224 hf polynomial_rings_eq_lem_148 matrix_linear_mem_lem_1702 hm (hP a)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
