module
public import Proofs.Polynomial.PolyRingHomAlgHom10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A]

structure AuxNs5080 (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : AuxNs2295 p k, D (algebraMap (AuxNs2295 p k) A l) = 0

@[ext] structure AuxNs5571 (red : A →+* K) where
  hom : A →+* AuxNs2295 p K
  fld_985 : ∀ u, wittRingHomCoeffDef (hom u) = red u
  alg_hom_fld_17 : ∀ l : AuxNs2295 p k, hom (algebraMap (AuxNs2295 p k) A l) = aux_decl_402 (algebraMap k K) l

variable (K A) in
structure AuxNs5611 where
  red : A →+* K
  coord : A
  aux_sym_6228 : ∀ l : AuxNs2295 p k, red (algebraMap (AuxNs2295 p k) A l) = algebraMap k K (wittRingHomCoeffDef l)
  fld_2841 : ∀ u, red u ≠ 0 → IsUnit u
  fld_2538 : ∀ D, AuxNs5080 p k red D → D coord = 0 → ∀ u, D u = 0
  fld_789 : Nonempty (AuxNs5571 p k red)

variable {p k}

namespace AuxNs5571
variable {red : A →+* K}

def aux_decl_293 (φ : AuxNs5571 p k red) (u : A) : K := coeffDef_43 (φ.hom u)

theorem aux_eq_lem_7174 (φ : AuxNs5571 p k red) (u v : A) :
    φ.aux_decl_293 (u + v) = φ.aux_decl_293 u + φ.aux_decl_293 v + aux_decl_454 p (red u) (red v) := by
  simp only [aux_decl_293, map_add, aux_eq_lem_13689, fld_985]

theorem aux_eq_lem_5049 [CharP K p] (φ : AuxNs5571 p k red) (u v : A) :
    φ.aux_decl_293 (u * v) = red u ^ p * φ.aux_decl_293 v + red v ^ p * φ.aux_decl_293 u := by
  simp only [aux_decl_293, map_mul, aux_eq_lem_9828, fld_985]

theorem alg_hom_eq_lem_136 (φ : AuxNs5571 p k red) (l : AuxNs2295 p k) :
    φ.aux_decl_293 (algebraMap (AuxNs2295 p k) A l) = algebraMap k K (coeffDef_43 l) := by
  simp only [aux_decl_293, alg_hom_fld_17, eq_of_ring_hom_lem_40]

theorem alg_hom_eq_lem_390 (φ : AuxNs5571 p k red) (x y : A) (Q : (AuxNs2295 p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (ringHomDef_71 (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (AuxNs2295 p k)[X][Y] →ₐ[AuxNs2295 p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (aux_decl_402 (algebraMap k K)))) := by
    ext c <;> simp [φ.alg_hom_fld_17]
  exact congr($h Q)

theorem aux_lem_7631 [CharP K p] (φ φ' : AuxNs5571 p k red) :
    AuxNs5080 p k red fun u => φ'.aux_decl_293 u - φ.aux_decl_293 u where
  map_add u v := by simp only [aux_eq_lem_7174]; ring
  map_mul u v := by simp only [aux_eq_lem_5049]; ring
  map_algebraMap l := by simp only [alg_hom_eq_lem_136, sub_self]

end AuxNs5571

namespace AuxNs5611
variable (M : AuxNs5611 p k K A)

abbrev Lift : Type := AuxNs5571 p k M.red

abbrev aux_sym_363 : K := M.red M.coord

theorem aux_eq_lem_15389 (x y : A) (Q : (AuxNs2295 p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (aux_decl_642 Q) := by
  have h : M.red.comp (aevalAeval x y : (AuxNs2295 p k)[X][Y] →ₐ[AuxNs2295 p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom wittRingHomCoeffDef)) := by
    ext c <;> simp [M.aux_sym_6228]
  exact congr($h Q)

theorem aeval_eq_lem_59 (x : A) (Q : (AuxNs2295 p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map wittRingHomCoeffDef) := by
  have h : M.red.comp (algebraMap (AuxNs2295 p k) A) = (algebraMap k K).comp wittRingHomCoeffDef :=
    RingHom.ext M.aux_sym_6228
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem aux_eq_lem_13743 (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.fld_2841 u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem aux_lem_5004 : AuxNs5080 p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.aux_sym_6228, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + auxDef_455 (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, aux_eq_zero_lem_1732, add_zero, aux_eq_lem_2983,
          mul_comm (auxDef_455 _) (φ.hom v), aux_eq_lem_2983, φ.fld_985, φ.fld_985, add_assoc, ← aux_eq_lem_2646]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, aux_eq_lem_2646]
        abel }
  fld_985 u := by simp [φ.fld_985]
  alg_hom_fld_17 l := by
    simp [M.aux_sym_6228, φ.alg_hom_fld_17, zero_pow (Fact.out : p.Prime).ne_zero]

theorem aux_eq_lem_9885 (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).aux_decl_293 u = φ.aux_decl_293 u + ξ * d (M.red u) ^ p :=
  aux_eq_lem_5152 _ _

variable {d}

theorem aux_eq_zero_lem_1342 {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.aux_decl_293 u = 0 := by
  obtain ⟨φ⟩ := M.fld_789
  refine ⟨M.shift d φ (-φ.aux_decl_293 u / d (M.red u) ^ p), ?_⟩
  rw [aux_eq_lem_9885, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.aux_sym_363 = 1)
include hd

theorem aux_eq_lem_5561 {D : A → K} (hD : AuxNs5080 p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : AuxNs5080 p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.aux_lem_5004 d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.aux_sym_363 from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.fld_2538 _ hE h0 u)

theorem aux_eq_lem_15837 (φ φ' : M.Lift) (u : A) :
    φ'.aux_decl_293 u - φ.aux_decl_293 u = d (M.red u) ^ p * (φ'.aux_decl_293 M.coord - φ.aux_decl_293 M.coord) :=
  M.aux_eq_lem_5561 hd (φ.aux_lem_7631 φ') u

theorem aux_eq_lem_10116 {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.aux_decl_293 u = φ'.aux_decl_293 u) :
    φ = φ' := by
  have hc : φ'.aux_decl_293 M.coord - φ.aux_decl_293 M.coord = 0 := by
    have := M.aux_eq_lem_15837 hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine AuxNs5571.ext (RingHom.ext fun v => aux_eq_lem_8416 (by rw [φ.fld_985, φ'.fld_985]) ?_)
  have := M.aux_eq_lem_15837 hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end AuxNs5611
end aux_sym_5167.aux_sym_3096
