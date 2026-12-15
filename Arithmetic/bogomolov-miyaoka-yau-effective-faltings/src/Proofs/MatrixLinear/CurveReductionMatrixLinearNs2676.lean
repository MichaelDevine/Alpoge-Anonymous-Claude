module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart4
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs584

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K]

omit [CharP K p] [IsAlgClosed k] in
structure MatrixLinearNs2676 (M : CoreArithmeticNs3300 p k K A) (E : α → A) where
  lift : CoreArithmeticNs226 k K → M.Lift
  isRegular : ∀ P, M.LinearRecurrenceNs E P (lift P)
  prop_fld_2154 : (fun P => (lift P).IsAbsPropPred M.coord) ∈ submoduleDef_132 k K

variable {M : CoreArithmeticNs3300 p k K A} {E : α → A}

omit [CharP K p] in
theorem matrix_linear_nonempty_lem_6 [Finite α] (h : ∀ P : CoreArithmeticNs226 k K, ∃ φ : M.Lift, M.LinearRecurrenceNs E P φ) :
    Nonempty (MatrixLinearNs2676 M E) := by
  classical
  obtain ⟨φ₀⟩ := M.val_fld_1786
  let L : CoreArithmeticNs226 k K → M.Lift := fun P => if M.LinearRecurrenceNs E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.LinearRecurrenceNs E P (L P) := fun P => by
    by_cases hP : M.LinearRecurrenceNs E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : CoreArithmeticNs226 k K | ¬P.1 ((L P).IsAbsPropPred M.coord - φ₀.IsAbsPropPred M.coord) ≤ 1}.Finite := by
    refine (CoreArithmeticNs3300.abs_not_lem_2 (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (artin_galois_mem_of_abs_lem hfin) (artin_galois_mem_lem_1016 (φ₀.IsAbsPropPred M.coord)) using 1
  funext P
  simp

namespace MatrixLinearNs2676
variable (F : MatrixLinearNs2676 M E)

def matrixLinearDef_1522 : CoreArithmeticNs226 k K → K := fun P => (F.lift P).IsAbsPropPred M.coord

omit [CharP K p] in
theorem matrix_linear_mem_lem_696 : F.matrixLinearDef_1522 ∈ submoduleDef_132 k K := F.prop_fld_2154

def matrixLinearDef_586 (h : K) : k := sumDef_82 k M.ArtinGaloisStruct12 (h • F.matrixLinearDef_1522)

variable (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12)
include hx

omit [CharP K p] in
theorem submodule_eq_lem_406 (h h' : K) : F.matrixLinearDef_586 (h + h') = F.matrixLinearDef_586 h + F.matrixLinearDef_586 h' := by
  unfold matrixLinearDef_586
  rw [add_smul, artin_galois_eq_lem_414 hx (Submodule.smul_mem _ h F.matrix_linear_mem_lem_696) (Submodule.smul_mem _ h' F.matrix_linear_mem_lem_696)]

omit [CharP K p] in
theorem submodule_eq_lem_350 (c : k) (h : K) : F.matrixLinearDef_586 (c • h) = c * F.matrixLinearDef_586 h := by
  unfold matrixLinearDef_586
  rw [smul_assoc, artin_galois_eq_lem_1308 hx (Submodule.smul_mem _ h F.matrix_linear_mem_lem_696)]

variable (hc : ∀ P : CoreArithmeticNs226 k K, M.IsMatrixLinearIffPred82 E P)
include hc

theorem matrix_linear_mem_lem_2382 : ArtinGaloisNs584 k p M.ArtinGaloisStruct12 F.matrixLinearDef_1522 :=
  ⟨F.prop_fld_2154, fun P => CoreArithmeticNs3300.LinearRecurrenceNs.combinatorics_graph_le_lem_242 hx (hc P) (F.isRegular P)⟩

theorem matrix_linear_eq_lem_6148 (F' : MatrixLinearNs2676 M E) {h : K} (hh : h ∈ submoduleDef_316 k M.ArtinGaloisStruct12 (p + 1)) :
    F.matrixLinearDef_586 h = F'.matrixLinearDef_586 h := by
  have hmem : h • F.matrixLinearDef_1522 - h • F'.matrixLinearDef_1522 ∈ MatrixLinearNs2008 (submoduleSuppDef k M.ArtinGaloisStruct12) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • submoduleSuppDef k M.ArtinGaloisStruct12) P) := artin_galois_iff_lem_392.1 hh P
    have h2 := CoreArithmeticNs3300.LinearRecurrenceNs.combinatorics_graph_le_lem_32 hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • submoduleSuppDef k M.ArtinGaloisStruct12) P) *
          WithZero.exp (-(p * submoduleSuppDef k M.ArtinGaloisStruct12 P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold matrixLinearDef_586
  rw [← sub_eq_zero,
    ← artin_galois_eq_lem_338 hx (Submodule.smul_mem _ h F.matrix_linear_mem_lem_696) (Submodule.smul_mem _ h F'.matrix_linear_mem_lem_696),
    artin_galois_eq_zero_lem_312 hx hmem]

theorem matrix_linear_eq_of_abs_lem_12 {h : K} (hh : h ∈ submoduleDef_316 k M.ArtinGaloisStruct12 (p + 1)) {u : A} (hu : IsDerivCoeffExistsPred2 k (M.red u))
    {ψ : CoreArithmeticNs226 k K → M.Lift} (hψ : ∀ P, M.LinearRecurrenceNs E P (ψ P)) (hfin : {P | (ψ P).IsAbsPropPred u ≠ 0}.Finite) :
    F.matrixLinearDef_586 h =
      sumDef_82 k (M.red u) ((h / matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u) ^ (p + 1)) • fun P => (ψ P).IsAbsPropPred u) := by
  have hu' : matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u) ≠ 0 := (artin_galois_iff_lem_552 hx).1 hu
  have hd : matrixLinearDef_196 k M.ArtinGaloisStruct12 M.ArtinGaloisStruct12 = 1 := artin_galois_eq_lem_9070 hx
  obtain ⟨h_step_hyp_20180, h_mem_hyp_892⟩ := M.core_arithmetic_eq_zero_lem_650 hu'
  have key : ∀ P, (ψ P).IsAbsPropPred u =
      matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u) ^ p * ((ψ P).IsAbsPropPred M.coord - h_step_hyp_20180.IsAbsPropPred M.coord) := fun P => by
    have := M.core_arithmetic_eq_lem_24600 hd h_step_hyp_20180 (ψ P) u
    rwa [h_mem_hyp_892, sub_zero] at this
  have h_prod_hyp_16 : {P : CoreArithmeticNs226 k K | ¬P.1 ((ψ P).IsAbsPropPred M.coord - h_step_hyp_20180.IsAbsPropPred M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : MatrixLinearNs2676 M E := ⟨ψ, hψ, by
    convert add_mem (artin_galois_mem_of_abs_lem h_prod_hyp_16) (artin_galois_mem_lem_1016 (h_step_hyp_20180.IsAbsPropPred M.coord)) using 1
    funext P
    simp⟩
  rw [F.matrix_linear_eq_lem_6148 hx hc G hh, artin_galois_eq_lem_9178 hx hu]
  have h_eq_hyp_9734 : matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u) • (h / matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).IsAbsPropPred u) = h • G.matrixLinearDef_1522 - fun _ => h * h_step_hyp_20180.IsAbsPropPred M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, matrixLinearDef_1522, G]
    field_simp
    ring
  rw [h_eq_hyp_9734, artin_galois_eq_lem_338 hx (Submodule.smul_mem _ h G.matrix_linear_mem_lem_696) (artin_galois_mem_lem_1016 _), artin_galois_eq_zero_lem_184 hx, sub_zero]
  rfl

end MatrixLinearNs2676
end Arithmetic2.CurveReduction
