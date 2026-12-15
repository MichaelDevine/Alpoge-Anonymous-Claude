module
public import Proofs.CoreArithmetic.CurveReductionCoeffNatDeg

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A]

structure CoreArithmeticNs2982 (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : WittSubspaceCarryNs p k, D (algebraMap (WittSubspaceCarryNs p k) A l) = 0

@[ext] structure CoreArithmeticNs3270 (red : A →+* K) where
  hom : A →+* WittSubspaceCarryNs p K
  prop_fld_722 : ∀ u, wittSubspaceDef_76 (hom u) = red u
  prop_fld_900 : ∀ l : WittSubspaceCarryNs p k, hom (algebraMap (WittSubspaceCarryNs p k) A l) = IsTensorLiouvilleEqPred8 (algebraMap k K) l

variable (K A) in
structure CoreArithmeticNs3300 where
  red : A →+* K
  coord : A
  artin_galois_eq_lem_5758 : ∀ l : WittSubspaceCarryNs p k, red (algebraMap (WittSubspaceCarryNs p k) A l) = algebraMap k K (wittSubspaceDef_76 l)
  prop_fld_2280 : ∀ u, red u ≠ 0 → IsUnit u
  prop_fld_2032 : ∀ D, CoreArithmeticNs2982 p k red D → D coord = 0 → ∀ u, D u = 0
  val_fld_1786 : Nonempty (CoreArithmeticNs3270 p k red)

variable {p k}

namespace CoreArithmeticNs3270
variable {red : A →+* K}

def IsAbsPropPred (φ : CoreArithmeticNs3270 p k red) (u : A) : K := coeffDef_92 (φ.hom u)

theorem core_arithmetic_eq_lem_11184 (φ : CoreArithmeticNs3270 p k red) (u v : A) :
    φ.IsAbsPropPred (u + v) = φ.IsAbsPropPred u + φ.IsAbsPropPred v + sumDef_32 p (red u) (red v) := by
  simp only [IsAbsPropPred, map_add, witt_subspace_eq_lem_2932, prop_fld_722]

theorem core_arithmetic_eq_lem_7814 [CharP K p] (φ : CoreArithmeticNs3270 p k red) (u v : A) :
    φ.IsAbsPropPred (u * v) = red u ^ p * φ.IsAbsPropPred v + red v ^ p * φ.IsAbsPropPred u := by
  simp only [IsAbsPropPred, map_mul, witt_subspace_eq_lem_2108, prop_fld_722]

theorem core_arithmetic_eq_lem_9032 (φ : CoreArithmeticNs3270 p k red) (l : WittSubspaceCarryNs p k) :
    φ.IsAbsPropPred (algebraMap (WittSubspaceCarryNs p k) A l) = algebraMap k K (coeffDef_92 l) := by
  simp only [IsAbsPropPred, prop_fld_900, witt_subspace_eq_lem_280]

theorem core_arithmetic_eq_lem_24336 (φ : CoreArithmeticNs3270 p k red) (x y : A) (Q : (WittSubspaceCarryNs p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (coreArithmeticDef_1288 (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (WittSubspaceCarryNs p k)[X][Y] →ₐ[WittSubspaceCarryNs p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (IsTensorLiouvilleEqPred8 (algebraMap k K)))) := by
    ext c <;> simp [φ.prop_fld_900]
  exact congr($h Q)

theorem core_arithmetic_eq_lem_5884 [CharP K p] (φ φ' : CoreArithmeticNs3270 p k red) :
    CoreArithmeticNs2982 p k red fun u => φ'.IsAbsPropPred u - φ.IsAbsPropPred u where
  map_add u v := by simp only [core_arithmetic_eq_lem_11184]; ring
  map_mul u v := by simp only [core_arithmetic_eq_lem_7814]; ring
  map_algebraMap l := by simp only [core_arithmetic_eq_lem_9032, sub_self]

end CoreArithmeticNs3270

namespace CoreArithmeticNs3300
variable (M : CoreArithmeticNs3300 p k K A)

abbrev Lift : Type := CoreArithmeticNs3270 p k M.red

abbrev ArtinGaloisStruct12 : K := M.red M.coord

theorem core_arithmetic_eq_lem_23876 (x y : A) (Q : (WittSubspaceCarryNs p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (coeff_nat_deg_mem_lem Q) := by
  have h : M.red.comp (aevalAeval x y : (WittSubspaceCarryNs p k)[X][Y] →ₐ[WittSubspaceCarryNs p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom wittSubspaceDef_76)) := by
    ext c <;> simp [M.artin_galois_eq_lem_5758]
  exact congr($h Q)

theorem core_arithmetic_eq_lem_9278 (x : A) (Q : (WittSubspaceCarryNs p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map wittSubspaceDef_76) := by
  have h : M.red.comp (algebraMap (WittSubspaceCarryNs p k) A) = (algebraMap k K).comp wittSubspaceDef_76 :=
    RingHom.ext M.artin_galois_eq_lem_5758
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem core_arithmetic_eq_zero_lem_890 (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.prop_fld_2280 u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem core_arithmetic_eq_lem_3838 : CoreArithmeticNs2982 p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.artin_galois_eq_lem_5758, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + wittSubspaceDef_42 (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, prime_eq_zero_lem_50, add_zero, prime_eq_zero_lem_8,
          mul_comm (wittSubspaceDef_42 _) (φ.hom v), prime_eq_zero_lem_8, φ.prop_fld_722, φ.prop_fld_722, add_assoc, ← witt_subspace_eq_lem_502]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, witt_subspace_eq_lem_502]
        abel }
  prop_fld_722 u := by simp [φ.prop_fld_722]
  prop_fld_900 l := by
    simp [M.artin_galois_eq_lem_5758, φ.prop_fld_900, zero_pow (Fact.out : p.Prime).ne_zero]

theorem core_arithmetic_eq_lem_15330 (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).IsAbsPropPred u = φ.IsAbsPropPred u + ξ * d (M.red u) ^ p :=
  witt_subspace_eq_lem_1066 _ _

variable {d}

theorem core_arithmetic_eq_zero_lem_650 {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.IsAbsPropPred u = 0 := by
  obtain ⟨φ⟩ := M.val_fld_1786
  refine ⟨M.shift d φ (-φ.IsAbsPropPred u / d (M.red u) ^ p), ?_⟩
  rw [core_arithmetic_eq_lem_15330, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.ArtinGaloisStruct12 = 1)
include hd

theorem core_arithmetic_eq_lem_8666 {D : A → K} (hD : CoreArithmeticNs2982 p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : CoreArithmeticNs2982 p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.core_arithmetic_eq_lem_3838 d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.ArtinGaloisStruct12 from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.prop_fld_2032 _ hE h0 u)

theorem core_arithmetic_eq_lem_24600 (φ φ' : M.Lift) (u : A) :
    φ'.IsAbsPropPred u - φ.IsAbsPropPred u = d (M.red u) ^ p * (φ'.IsAbsPropPred M.coord - φ.IsAbsPropPred M.coord) :=
  M.core_arithmetic_eq_lem_8666 hd (φ.core_arithmetic_eq_lem_5884 φ') u

theorem core_arithmetic_eq_lem_15658 {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.IsAbsPropPred u = φ'.IsAbsPropPred u) :
    φ = φ' := by
  have hc : φ'.IsAbsPropPred M.coord - φ.IsAbsPropPred M.coord = 0 := by
    have := M.core_arithmetic_eq_lem_24600 hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine CoreArithmeticNs3270.ext (RingHom.ext fun v => witt_subspace_eq_zero_lem_146 (by rw [φ.prop_fld_722, φ'.prop_fld_722]) ?_)
  have := M.core_arithmetic_eq_lem_24600 hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end CoreArithmeticNs3300
end Arithmetic2.CurveReduction
