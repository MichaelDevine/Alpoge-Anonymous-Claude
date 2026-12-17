module

public import Proofs.Measure.MeasureSubmoduleZmod5
public import Proofs.WittVector.MeasureWittSubalgebra2
import Proofs.Measure.MeasureSubmoduleLinearMapEq3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

private theorem aux_lem_7597 (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem zmod_eq_lem_15 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem aux_lem_2357 (ι : Type) : PerfectRing (ι → aux_sym_7932 p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := aux_sym_7932 p) (p := p)).comp_left⟩

private theorem witt_coeff_lt_of_zmod_lem {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (aux_sym_7932 p)).coeff j = (r : WittVector p (aux_sym_7932 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev aux_sym_1036 (ξ : WittVector p (ι → aux_sym_7932 p)) (i : ι) : WittVector p (aux_sym_7932 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => aux_sym_7932 p) i) ξ

private def primeDef_34 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → aux_sym_7932 p)  : AuxNs2790 p m ι :=
  [(c • aux_sym_253 1, τ), (-(c • aux_sym_253 1), -τ)]

private def wittCoeffListDef (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → aux_sym_7932 p)) : AuxNs2790 p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    primeDef_34 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem aux_eq_lem_8792 (c : ℤ) (τ : ι → aux_sym_7932 p) :
    aux_sym_98 (primeDef_34 p m c τ) = aux_sym_10448 (c • (aux_sym_1028 τ - aux_sym_1028 (-τ))) (aux_sym_253 1) := by
  rw [smul_sub, sub_eq_add_neg, aux_lem_6893, aux_eq_lem_9727, finsupp_eq_lem_105, finsupp_eq_lem_105]
  simp [aux_sym_98, primeDef_34]

private theorem sum_eq_of_list_lem_5 (l : List (AuxNs2790 p m ι)) : aux_sym_98 l.flatten = (l.map aux_sym_98).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [aux_eq_lem_8079, ih]

private theorem eq_of_witt_lem_15 [CharP (ι → aux_sym_7932 p) p] [PerfectRing (ι → aux_sym_7932 p) p] (h : ℤ)
    (ξ : WittVector p (ι → aux_sym_7932 p)) :
    aux_sym_98 (wittCoeffListDef m h ξ) = aux_sym_10448 (wittCoeffSumDef (m + 1) h ξ) (aux_sym_253 1) := by
  rw [wittCoeffListDef, sum_eq_of_list_lem_5, List.map_ofFn, List.sum_ofFn, wittCoeffSumDef]
  refine (Finset.sum_congr rfl fun j _ => aux_eq_lem_8792 _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (aux_sym_10448 · (aux_sym_253 1 : aux_sym_7019 p m)) (aux_lem_6893 · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (aux_sym_1028 (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - aux_sym_1028 (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace AuxNs2134
private theorem aux_lem_33534 : X.aux_sym_3472 0 = X.aux_sym_1545 0 := by
  rw [AuxNs2134.aux_sym_3472, zero_smul, X.aux_eq_lem_9714]

private theorem aux_lem_32011 (u : aux_sym_7019 p m) (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    X.a (aux_sym_6009 0 u) * auxDef_4375 ((X.aux_sym_1545 0).tor p D t) * X.a (aux_sym_6009 0 (-u)) =
      auxDef_4375 ((X.aux_sym_326 u).tor p D t) := by
  rw [X.aux_eq_lem_7418, X.aux_eq_lem_16536, mul_assoc, ← map_mul, ← aux_eq_lem_789, add_neg_cancel, aux_eq_lem_4014, map_one,
    mul_one]

theorem of_zmod_lem_95 (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : aux_sym_7932 p) : auxDef_4375 (zmodDef_163 X.aux_sym_3472 D w τ) =
    X.aux_sym_9676 0 ((w * 2⁻¹) • aux_sym_253 1) D τ * X.aux_sym_9676 0 (-((w * 2⁻¹) • aux_sym_253 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [eq_of_zmod_lem_83, aux_sym_10530]
  have hn : -(t : aux_sym_7932 p) = ((-1 * t : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) := by simp
  have key : X.a (aux_sym_6009 0 ((w * 2⁻¹) • aux_sym_253 1)) * (auxDef_4375 ((X.aux_sym_1545 0).tor p D (-1)))⁻¹ *
      X.a (aux_sym_6009 0 (-((w * 2⁻¹) • aux_sym_253 1))) = auxDef_4375 ((X.aux_sym_3472 (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.aux_lem_32011 _ D (-1)
  rw [hn, aux_sym_9676, aux_sym_9676, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    zmodDef_163, dite_eq_right t.ne_zero, Units.mk0_val, aux_sym_6707, X.aux_lem_33534]
  simp only [map_mul, map_inv, ← key]
  group

private theorem eq_of_zmod_lem_58 {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → aux_sym_7932 p) (D : ℕ) (i : ι) :
    X.aux_sym_4045 (primeDef_34 p m c τ) D i = auxDef_4375 (zmodDef_163 X.aux_sym_3472 D w (τ i)) := by
  rw [of_zmod_lem_95, hc, Int.cast_smul_eq_zsmul]
  simp [aux_sym_4045, aux_sym_10449, AuxNs2790.at, primeDef_34]

private theorem prod_eq_of_list_lem_12 (l : List (AuxNs2790 p m ι)) (D : ℕ) (i : ι) :
    X.aux_sym_4045 l.flatten D i = (l.map fun 𝔴 => X.aux_sym_4045 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [aux_eq_lem_12853, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem eq_of_witt_lem (ξ : WittVector p (ι → aux_sym_7932 p)) (D : ℕ) (i : ι) :
    X.aux_sym_4045 (wittCoeffListDef m h ξ) D i = auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 ξ i)) := by
  rw [wittCoeffListDef, prod_eq_of_list_lem_12, aux_decl_711, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.eq_of_zmod_lem_58 (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [zmod_eq_lem_15 hh]; push_cast; rfl)]
  simp [aux_sym_1036]

section complexDistDef_7
variable [CharP (ι → aux_sym_7932 p) p] [PerfectRing (ι → aux_sym_7932 p) p]
include hh

private theorem of_witt_lem_26 (ξ : WittVector p (ι → aux_sym_7932 p)) (χ : aux_sym_3974 (ι → aux_sym_7932 p)) :
    AuxNs2139 p (fun D i => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 ξ i)) • X.aux_sym_3843 (aux_sym_10448 χ (aux_sym_253 1)) D i)
      (X.aux_sym_3843 (aux_sym_10448 (wittCoeffSumDef (m + 1) h ξ + χ) (aux_sym_253 1))) := by
  simpa only [X.eq_of_witt_lem hh, eq_of_witt_lem_15, aux_lem_6893] using X.aux_lem_12272 (wittCoeffListDef m h ξ) (aux_sym_10448 χ (aux_sym_253 1))

private theorem of_witt_lem_27 (ξ : WittVector p (ι → aux_sym_7932 p)) :
    AuxNs2139 p (fun D i => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 ξ i)) • (X.aux_sym_3472 0).up)
      (X.aux_sym_3843 (aux_sym_10448 (wittCoeffSumDef (m + 1) h ξ) (aux_sym_253 1))) := by
  simpa [aux_lem_18898, aux_eq_lem_6391, X.aux_lem_33534, aux_eq_lem_13061] using X.of_witt_lem_26 hh ξ 0

private theorem of_witt_lem_44 (hp : p ≠ 2) (ξ ε : WittVector p (ι → aux_sym_7932 p)) :
    AuxNs2139 p (fun D i => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 (ξ + ε) i)) • (X.aux_sym_3472 0).up)
      fun D i => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 ξ i)) • auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 ε i)) •
        (X.aux_sym_3472 0).up := by
  exact (X.of_witt_lem_27 hh (ξ + ε)).trans <| (X.aux_lem_12846 (mem_of_witt_lem_20 hp hh ξ ε)).trans <|
    (X.of_witt_lem_26 hh ξ _).symm.trans
      ((X.of_witt_lem_27 hh ε).smul fun D i => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D (aux_sym_1036 ξ i))).symm
end complexDistDef_7

variable (hp : p ≠ 2)
include hp
theorem witt_lem_5 : AuxNs2139 p (ι := WittVector p (aux_sym_7932 p) × WittVector p (aux_sym_7932 p))
    (fun D q => auxDef_4375 ((aux_decl_711 X.aux_sym_3472 D q.2)⁻¹ * (aux_decl_711 X.aux_sym_3472 D q.1)⁻¹ * aux_decl_711 X.aux_sym_3472 D (q.1 + q.2)) •
      (X.aux_sym_3472 0).up)
    fun _ _ => (X.aux_sym_3472 0).up := by
  obtain ⟨h, hh⟩ := aux_lem_7597 hp (m + 1)
  haveI := aux_lem_2357 (p := p) (WittVector p (aux_sym_7932 p) × WittVector p (aux_sym_7932 p))
  let ξ : WittVector p (WittVector p (aux_sym_7932 p) × WittVector p (aux_sym_7932 p) → aux_sym_7932 p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (aux_sym_7932 p) × WittVector p (aux_sym_7932 p) → aux_sym_7932 p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, aux_sym_1036 ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, aux_sym_1036 ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have aux_sym_7858 : ∀ q, aux_sym_1036 (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← aux_sym_1036, ← aux_sym_1036, e1, e2])
  refine (AuxNs2139.aux_lem_439 fun D q => ?_).trans ((((X.of_witt_lem_44 hh hp ξ ε).smul fun D q =>
    auxDef_4375 ((aux_decl_711 X.aux_sym_3472 D q.2)⁻¹ * (aux_decl_711 X.aux_sym_3472 D q.1)⁻¹))).trans (AuxNs2139.aux_lem_439 fun D q => ?_))
  · simp only [aux_sym_7858, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem aux_lem_21797 (r : ℤ) :
    AuxNs2139 p (ι := Unit) (fun D _ => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D r) • (X.aux_sym_3472 0).up)
      fun _ _ => (X.aux_sym_3472 r).up := by
  obtain ⟨h, hh⟩ := aux_lem_7597 hp (m + 1)
  haveI := aux_lem_2357 (p := p) Unit
  have e : ∀ i : Unit, aux_sym_1036 (r : WittVector p (Unit → aux_sym_7932 p)) i = r := fun _ => map_intCast _ _
  have aux_sym_7858 : AuxNs2139 p (X.aux_sym_3843 (aux_sym_10448 (r • aux_sym_1028 1) (aux_sym_253 1))) fun _ (_ : Unit) => (X.aux_sym_3472 r).up := by
    rw [finsupp_eq_lem_105]
    exact (X.finsupp_lem_59 _).trans (AuxNs2139.aux_lem_439 fun _ _ => by rw [AuxNs2134.aux_sym_3472, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.of_witt_lem_27 hh _).trans ((X.aux_lem_12846 (witt_mem_lem hp hh r)).trans aux_sym_7858)

theorem aux_lem_5178 : AuxNs2139 p (ι := ℤ) (fun D z => auxDef_4375 (aux_decl_711 X.aux_sym_3472 D z) • (X.aux_sym_3472 0).up)
    fun _ z => (X.aux_sym_3472 z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine AuxNs2139.aux_lem_31278 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (AuxNs2139.aux_lem_439 fun D z => ?_).trans (((X.aux_lem_21797 hp j.val).comp fun _ _ => ()).trans
    (AuxNs2139.aux_lem_439 fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [eq_of_witt_coeff_lem_3 _ _ (witt_coeff_lt_of_zmod_lem (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.aux_sym_3472 w).up) (hj.trans hz.symm)
end AuxNs2134

end aux_sym_4249.AuxNs4096
