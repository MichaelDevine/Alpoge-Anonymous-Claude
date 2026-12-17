module
public import Proofs.Polynomial.PolyRingHomPrime
public import Proofs.Derivation.DerivationPolyRingHomDefs
public import Proofs.Derivation.DerivationPolyRingHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] {M : AuxNs5611 p k K A} {x y : A} {G : (AuxNs2295 p k)[X][Y]}

theorem aux_lem_18956 (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.aux_decl_293 x = 0)
    (Q : (AuxNs2295 p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (aux_decl_642 G)) ^ p * φ.aux_decl_293 (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (polyDef_15 G Q) := by
  have hx : φ.hom x = aux_sym_8355 (M.red x) := by
    rw [aux_eq_lem_3839 hφ, φ.fld_985]
  have key : ∀ P : (AuxNs2295 p k)[X][Y], φ.aux_decl_293 (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (polyRingHomDef_3 P) +
        aevalAeval (M.red x) (M.red y) (derivative (aux_decl_642 P)) ^ p * φ.aux_decl_293 y := by
    intro P
    rw [AuxNs5571.aux_decl_293, φ.alg_hom_eq_lem_390, hx, alg_hom_eq_lem_383, φ.fld_985]
    rfl
  have h0 := key G
  rw [hG, AuxNs5571.aux_decl_293, map_zero, aux_eq_zero_lem_1013] at h0
  rw [key Q, polyDef_15, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (aux_decl_642 Q))) ^ p * h0

theorem of_derivation_lem_97 {d : Derivation k K K} (hd : d M.aux_sym_363 = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (AuxNs2295 p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.aux_decl_293 x' = 0) :
    ψ.aux_decl_293 x * aevalAeval (M.red x) (M.red y) (aux_decl_533 (aux_decl_642 G) (aux_decl_642 den) (aux_decl_642 num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (aux_sym_3685 G num den) := by
  obtain ⟨φ, hφ⟩ := M.aux_eq_zero_lem_1342 hx
  have h_step_44704 : aevalAeval (M.red x) (M.red y) (aux_decl_642 G) = 0 := by
    rw [← M.aux_eq_lem_15389, hG, map_zero]
  have e1 := aux_lem_18956 hG hφ num
  have e2 := aux_lem_18956 hG hφ den
  have aux_sym_7858 := φ.aux_eq_lem_5049 x' (aevalAeval x y den)
  rw [h, M.aux_eq_lem_15389] at aux_sym_7858
  have aux_sym_755 : M.red x' * aevalAeval (M.red x) (M.red y) (aux_decl_642 den) =
      aevalAeval (M.red x) (M.red y) (aux_decl_642 num) := by
    rw [← M.aux_eq_lem_15389, ← M.aux_eq_lem_15389, ← map_mul, h]
  have aux_sym_6595 := M.aux_eq_lem_15837 hd φ ψ x
  have aux_sym_8197 := M.aux_eq_lem_15837 hd φ ψ x'
  rw [hφ, sub_zero] at aux_sym_6595
  rw [hψ] at aux_sym_8197
  set g := aevalAeval (M.red x) (M.red y) (derivative (aux_decl_642 G))
  set aux_sym_10647 := aevalAeval (M.red x) (M.red y) (aux_decl_642 den)
  set AuxStruct196 := aevalAeval (M.red x) (M.red y) (aux_decl_642 num)
  set ξ := M.red x'
  have hl : d AuxStruct196 = ξ * d aux_sym_10647 + aux_sym_10647 * d ξ := by
    rw [← aux_sym_755, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := eq_of_derivation_poly_lem_8 d h_step_44704 (aux_decl_642 num)
  have hd' := eq_of_derivation_poly_lem_8 d h_step_44704 (aux_decl_642 den)
  have h_step_33036 : aevalAeval (M.red x) (M.red y) (aux_decl_533 (aux_decl_642 G) (aux_decl_642 den) (aux_decl_642 num)) *
      d (M.red x) = g * aux_sym_10647 ^ 2 * d ξ := by
    simp only [aux_decl_533, map_sub, map_mul]
    linear_combination aux_sym_10647 * hn - AuxStruct196 * hd' + g * aux_sym_10647 * hl + g * d aux_sym_10647 * aux_sym_755
  have h_step_29647 := congrArg (· ^ p) h_step_33036
  have h_step_5320 := congrArg (· ^ p) aux_sym_755
  rw [aux_sym_3685, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (aux_decl_533 (aux_decl_642 G) (aux_decl_642 den) (aux_decl_642 num))) ^ p * aux_sym_6595
      + (ψ.aux_decl_293 M.coord - φ.aux_decl_293 M.coord) * h_step_29647 - g ^ p * aux_sym_10647 ^ p * aux_sym_10647 ^ p * aux_sym_8197 - aux_sym_10647 ^ p * e1
      + AuxStruct196 ^ p * e2 + g ^ p * aux_sym_10647 ^ p * aux_sym_7858 + g ^ p * φ.aux_decl_293 (aevalAeval x y den) * h_step_5320

end aux_sym_5167.aux_sym_3096
