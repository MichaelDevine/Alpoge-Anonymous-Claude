import Proofs.MvPolynomial.MvpolyPolySubmodule29
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq9
import Proofs.IntermediateField.IntermediateFieldPolyMatrix6

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs3682
open aux_sym_6463.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def aux_sym_1595 (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ aux_sym_2217 (n • (aux_sym_3308 K f)⁻) ∧ ∀ V ∈ aux_decl_481 W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(aux_sym_2217 _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem aux_iff_lem_733 {n : ℕ} {x : L} : x ∈ aux_sym_1595 W f n ↔ x ∈ aux_sym_2217 (n • (aux_sym_3308 K f)⁻) ∧ ∀ V ∈ aux_decl_481 W f, x ∈ V.V := Iff.rfl

theorem of_poly_lem_192 {x y : L} {p q : K[X]} (hp : polyTraceAevalDef f x p) (hq : polyTraceAevalDef f y q) : polyTraceAevalDef f (x + y) (p + q) := by
  rw [polyTraceAevalDef, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem of_poly_lem_58 {x : L} {p : K[X]} (hp : polyTraceAevalDef f x p) (c : K) : polyTraceAevalDef f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [polyTraceAevalDef, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem of_poly_lem_177 {x : L} {p : K[X]} (hp : polyTraceAevalDef f x p) : polyTraceAevalDef f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [polyTraceAevalDef, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem poly_lem_146 : polyTraceAevalDef f (0 : L) (0 : K[X]) := by simp [polyTraceAevalDef]

theorem eq_of_poly_lem_232 (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : polyTraceAevalDef f x p) (hq : polyTraceAevalDef f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ aux_sym_1595 W f n, ∃ P : Fin d → W[X], (∀ a, polyTraceAevalDef f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact of_poly_lem_192 f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using poly_lem_146 (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := of_poly_lem_58 f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change polyTraceAevalDef f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [aux_sym_6047 K L]

theorem aux_sym_8777 {n : ℕ} (hf : f ≠ 0) : aux_sym_1595 W f n ≤ aux_sym_1595 W f (n + 1) := fun x hx =>
  ⟨aux_le_lem_9854 (fun P => by
    have := (aux_lem_26630 (k := K) hf).aux_sym_189 P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem aux_mem_lem_817 (hf : f ≠ 0) : f ∈ aux_sym_2217 ((aux_sym_3308 K f)⁻) := exp_iff_lem_10.2 fun P => by
  rw [aux_lem_26630 hf P]; exact le_max_right _ _

theorem aux_mem_lem_161 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ aux_decl_481 W f, f ∈ V.V) {x : L} (hx : x ∈ aux_sym_1595 W f n) :
    f * x ∈ aux_sym_1595 W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := aux_mem_lem_1376 (aux_mem_lem_817 f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem aux_le_lem_5015 {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, aux_sym_8777 W f hf hx, P, hP, rfl⟩

theorem aux_mem_lem_1199 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ aux_decl_481 W f, f ∈ V.V) {v} (aux_sym_6589 : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := aux_sym_6589
  refine ⟨f * x, aux_mem_lem_161 W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact of_poly_lem_177 f (hP a)

theorem aux_sym_1176 (hf : Transcendental K f)
    (aux_sym_446 : ∀ x, x ∈ aux_sym_2147 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : aux_sym_360 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (aux_sym_6778 : ∀ x ∈ aux_sym_2147 (⊤ : Subring K) f⁻¹, ∃ q : K[X], polyTraceAevalDef f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ aux_sym_2217 (C • (aux_sym_3308 K f)⁻)) {n : ℕ} {v} (aux_sym_6589 : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := aux_sym_6589
  have hm : x * β a ∈ aux_sym_2217 ((n + C) • (aux_sym_3308 K f)⁻) := by
    rw [add_smul]; exact aux_mem_lem_1376 hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact poly_le_of_subring_lem hf aux_sym_446 aux_sym_6778 hm (hP a)

end aux_sym_5167.AuxNs99.AuxNs3682
