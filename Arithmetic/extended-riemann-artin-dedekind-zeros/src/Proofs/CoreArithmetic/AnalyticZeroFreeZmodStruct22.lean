module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

abbrev ZmodStruct22 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev ZmodStruct8 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev IsAnalyticCompactExpExistsPred : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev IsMatrixLinearEqPred1664 : Type := Fin L.N → L.ZmodStruct8 × L.ZmodStruct22

def MatrixLinearNs312 : towerBound → L.IsAnalyticCompactExpExistsPred := fun ω k => L.X k ω

def CoreArithmeticNs3552 : towerBound → L.IsMatrixLinearEqPred1664 := fun ω j => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω)

theorem core_arithmetic_eq_of_surj_lem_8 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : towerBound → Γ}
    (h : MatrixLinearNs1134 E) (f : Γ →+ Δ) (hf : Function.Surjective f) : MatrixLinearNs1134 fun ω => f (E ω) :=
  MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 f hf)

def coreArithmeticDef_516 : L.IsAnalyticCompactExpExistsPred × L.ZmodStruct22 × L.ZmodStruct8 × L.IsMatrixLinearEqPred1664 →+ L.ZmodStruct22 × L.ZmodStruct8 × L.IsMatrixLinearEqPred1664 := AddMonoidHom.snd _ _

def toC : L.IsAnalyticCompactExpExistsPred × L.ZmodStruct22 × L.ZmodStruct8 × L.IsMatrixLinearEqPred1664 →+ L.IsMatrixLinearEqPred1664 :=
  (AddMonoidHom.snd L.ZmodStruct8 L.IsMatrixLinearEqPred1664).comp ((AddMonoidHom.snd L.ZmodStruct22 (L.ZmodStruct8 × L.IsMatrixLinearEqPred1664)).comp L.coreArithmeticDef_516)

def toX : L.IsAnalyticCompactExpExistsPred × L.ZmodStruct22 × L.ZmodStruct8 × L.IsMatrixLinearEqPred1664 →+ L.IsAnalyticCompactExpExistsPred := AddMonoidHom.fst _ _

theorem core_arithmetic_eq_lem_4326 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L.MatrixLinearNs312 L.CoreArithmeticNs3552) :=
  core_arithmetic_eq_of_surj_lem_8 L.deriv_norm_eventually_lem (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem core_arithmetic_lt_lem_300 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L.MatrixLinearNs312 L.Z) :=
  core_arithmetic_eq_of_surj_lem_8 L.deriv_norm_eventually_lem (L.toX.prod ((AddMonoidHom.fst L.ZmodStruct22 (L.ZmodStruct8 × L.IsMatrixLinearEqPred1664)).comp L.coreArithmeticDef_516))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem core_arithmetic_eq_lem_14986 {j : ℕ} (hj : j < L.N) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 L.MatrixLinearNs312 (L.MatrixLinearNs332 j)) (L.CoreArithmeticNs286 j)) := by
  let toJ : L.IsAnalyticCompactExpExistsPred × L.ZmodStruct22 × L.ZmodStruct8 × L.IsMatrixLinearEqPred1664 →+ L.ZmodStruct8 × L.ZmodStruct22 :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.ZmodStruct8 × L.ZmodStruct22) ⟨j, hj⟩).comp L.toC
  exact core_arithmetic_eq_of_surj_lem_8 L.deriv_norm_eventually_lem ((L.toX.prod ((AddMonoidHom.snd L.ZmodStruct8 L.ZmodStruct22).comp toJ)).prod
    ((AddMonoidHom.fst L.ZmodStruct8 L.ZmodStruct22).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, coreArithmeticDef_516, toX]⟩)

abbrev coreArithmeticDef_62 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev coreArithmeticDef_1370 : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev CoreArithmeticNs2002 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.coreArithmeticDef_62 : ℤ) ^ k

theorem submodule_abs_le_lem_18 : (L.coreArithmeticDef_62 : ℤ) ^ L.n = (L.coreArithmeticDef_1370 : ℤ) := by
  simp only [coreArithmeticDef_62, coreArithmeticDef_1370]
  push_cast
  rw [← pow_mul]

theorem core_arithmetic_eq_lem_2032 : L.CoreArithmeticNs2002 = L.coreArithmeticDef_1370 * L.B₀ := by
  simp only [CoreArithmeticNs2002, coreArithmeticDef_1370, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.artin_galois_le_lem_2964
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem core_arithmetic_dvd_lem_22 : (L.CoreArithmeticNs2002 : ℤ) = (L.coreArithmeticDef_1370 : ℤ) * (L.B₀ : ℤ) := by
  rw [L.core_arithmetic_eq_lem_2032]
  push_cast
  ring

theorem core_arithmetic_dvd_lem_16 : L.coreArithmeticDef_1370 ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.prop_fld_338
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def combinatorics_graph_le_lem_2974 (p : ZMod L.coreArithmeticDef_1370 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.CoreArithmeticNs2002 :=
  ((p.1.val + L.coreArithmeticDef_1370 * p.2.val : ℕ) : ZMod L.CoreArithmeticNs2002)

theorem core_arithmetic_lt_of_zmod_lem_6 (p : ZMod L.coreArithmeticDef_1370 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.coreArithmeticDef_1370 * p.2.val < L.CoreArithmeticNs2002 := by
  rw [L.core_arithmetic_eq_lem_2032]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.coreArithmeticDef_1370 * p.2.val < L.coreArithmeticDef_1370 + L.coreArithmeticDef_1370 * p.2.val := by omega
    _ = L.coreArithmeticDef_1370 * (p.2.val + 1) := by ring
    _ ≤ L.coreArithmeticDef_1370 * L.B₀ := Nat.mul_le_mul_left _ h2

theorem inj_eq_lem_90 : Function.Injective L.combinatorics_graph_le_lem_2974 := by
  intro p p' h
  have core_arithmetic_eq_lem_15176 := congrArg ZMod.val h
  simp only [combinatorics_graph_le_lem_2974] at core_arithmetic_eq_lem_15176
  rw [ZMod.val_natCast_of_lt (L.core_arithmetic_lt_of_zmod_lem_6 p), ZMod.val_natCast_of_lt (L.core_arithmetic_lt_of_zmod_lem_6 p')] at core_arithmetic_eq_lem_15176
  have hpos : 0 < L.coreArithmeticDef_1370 := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.coreArithmeticDef_1370) core_arithmetic_eq_lem_15176
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.coreArithmeticDef_1370) core_arithmetic_eq_lem_15176
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def bijCardZmodDef_4 : ZMod L.coreArithmeticDef_1370 × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.CoreArithmeticNs2002 :=
  Equiv.ofBijective L.combinatorics_graph_le_lem_2974 ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.inj_eq_lem_90, by simp [ZMod.card, L.core_arithmetic_eq_lem_2032, B₀]⟩)

def zmodDef_166 : L.ZmodStruct8 →+ ZMod L.coreArithmeticDef_1370 :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.coreArithmeticDef_1370)).comp (ZMod.castHom L.core_arithmetic_dvd_lem_16 (ZMod L.coreArithmeticDef_1370)).toAddMonoidHom

theorem zmod_eq_lem_312 (r : L.ZmodStruct8) : L.zmodDef_166 r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.coreArithmeticDef_1370) := by
  show (L.ρ : ZMod L.coreArithmeticDef_1370) * (ZMod.castHom L.core_arithmetic_dvd_lem_16 (ZMod L.coreArithmeticDef_1370)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem abs_zmod_eq_lem : IsUnit (L.ρ : ZMod L.coreArithmeticDef_1370) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.coreArithmeticDef_1370 = 1 := by simp [coreArithmeticDef_1370, h]
    haveI : Subsingleton (ZMod     L.coreArithmeticDef_1370) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.coreArithmeticDef_1370) =
        1 + (L.coreArithmeticDef_62 : ZMod L.coreArithmeticDef_1370) * ∑ k ∈ Finset.range m, (L.coreArithmeticDef_62 : ZMod L.coreArithmeticDef_1370) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.coreArithmeticDef_62 : ZMod L.coreArithmeticDef_1370) ^ L.n = 0 := by
      have h2 : (L.coreArithmeticDef_62 : ℕ) ^ L.n = L.coreArithmeticDef_1370 := by simp only [coreArithmeticDef_62, coreArithmeticDef_1370, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem surj_eq_lem_44 : Function.Surjective L.zmodDef_166 := by
  intro y
  obtain ⟨u, hu⟩ := L.abs_zmod_eq_lem
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.core_arithmetic_dvd_lem_16 (ZMod L.coreArithmeticDef_1370)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.zmodDef_166 r = (L.ρ : ZMod L.coreArithmeticDef_1370) * ZMod.castHom L.core_arithmetic_dvd_lem_16 (ZMod L.coreArithmeticDef_1370) r := rfl
  rw [this, hr, ← hu]
  simp

def card_le_lem_778 (r : L.ZmodStruct8) : L.ZmodStruct22 := ((L.ρ * (r.val : ℤ) / (L.coreArithmeticDef_1370 : ℤ) : ℤ) : L.ZmodStruct22)

def coreArithmeticDef_1618 : L.ZmodStruct8 × L.ZmodStruct22 ≃ L.ZmodStruct8 × L.ZmodStruct22 where
  toFun p := (p.1, p.2 + L.card_le_lem_778 p.1)
  invFun p := (p.1, p.2 - L.card_le_lem_778 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem zmod_eq_lem_406 (r : L.ZmodStruct8) (z : L.ZmodStruct22) : L.combinatorics_graph_le_lem_2974 (L.zmodDef_166 r, z + L.card_le_lem_778 r) =
    ((L.ρ * (r.val : ℤ) + (L.coreArithmeticDef_62 : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.CoreArithmeticNs2002) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.zmodDef_166 r).val : ℤ) = x % L.coreArithmeticDef_1370 := by rw [zmod_eq_lem_312, ZMod.val_intCast]
  have hc : ((L.card_le_lem_778 r).val : ℤ) = x / L.coreArithmeticDef_1370 % L.B₀ := by
    rw [card_le_lem_778, ZMod.val_intCast]
  have hz : (((z + L.card_le_lem_778 r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.coreArithmeticDef_1370) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.coreArithmeticDef_1370 % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.combinatorics_graph_le_lem_2974 (L.zmodDef_166 r, z + L.card_le_lem_778 r) =
      ((((L.zmodDef_166 r).val : ℤ) + (L.coreArithmeticDef_1370 : ℤ) * (((z + L.card_le_lem_778 r).val : ℕ) : ℤ) : ℤ) : ZMod L.CoreArithmeticNs2002) := by
    simp [combinatorics_graph_le_lem_2974]
  rw [hr, ha, hz, L.submodule_abs_le_lem_18, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.coreArithmeticDef_1370) / L.B₀, ?_⟩
  rw [L.core_arithmetic_dvd_lem_22]
  have e1 := Int.emod_add_mul_ediv x (L.coreArithmeticDef_1370 : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.coreArithmeticDef_1370) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.coreArithmeticDef_1370 : ℤ) * e2

def polynomialRingsDef_896 : towerBound → (Fin L.N → ZMod L.CoreArithmeticNs2002) :=
  fun ω j => ((L.ρ * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω + (L.coreArithmeticDef_62 : ℤ) ^ L.n * core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω : ℤ) : ZMod L.CoreArithmeticNs2002)

theorem core_arithmetic_eq_lem_23594 : IsConvexMeasureEqPred184 L.polynomialRingsDef_896 L.CoreArithmeticNs3552 := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [CoreArithmeticNs3552, Prod.mk.injEq] at this
  simp only [polynomialRingsDef_896, core_arithmetic_iff_lem_206, this.1, this.2]

theorem core_arithmetic_eq_lem_8182 (hC : MatrixLinearNs1134 L.CoreArithmeticNs3552) : MatrixLinearNs1134 L.polynomialRingsDef_896 := by
  let complex_analytic_mem_lem_96 := Equiv.piCongrRight fun _ : Fin L.N => L.coreArithmeticDef_1618
  let h2 : L.IsMatrixLinearEqPred1664 →+ (Fin L.N → ZMod L.coreArithmeticDef_1370 × L.ZmodStruct22) :=
    Pi.addMonoidHom fun j => (L.zmodDef_166.prodMap (AddMonoidHom.id L.ZmodStruct22)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.ZmodStruct8 × L.ZmodStruct22) j)
  have det_eq_lem_132 : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.surj_eq_lem_44 (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.zmodDef_166 (L.surj_eq_lem_44 (d j).1).choose, (d j).2) = d j
    rw [(L.surj_eq_lem_44 (d j).1).choose_spec]
  let h_eq_hyp_7514 := Equiv.piCongrRight fun _ : Fin L.N => L.bijCardZmodDef_4
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hC complex_analytic_mem_lem_96
  have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (MatrixLinearNs1134.comp h1 (convex_measure_prop_of_surj_lem_8 h2 det_eq_lem_132)) h_eq_hyp_7514
  convert h3 using 1
  funext ω j
  change _ = L.combinatorics_graph_le_lem_2974 (L.zmodDef_166 (L.CoreArithmeticNs286 j ω), L.MatrixLinearNs332 j ω + L.card_le_lem_778 (L.CoreArithmeticNs286 j ω))
  rw [L.zmod_eq_lem_406]
  rfl

def coreArithmeticDef_1170 (x : L.IsAnalyticCompactExpExistsPred) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def IsArtinGaloisLtPred22 (j : ℕ) : towerBound → ZMod L.CoreArithmeticNs2002 :=
  fun ω => ((L.coreArithmeticDef_1170 (L.MatrixLinearNs312 ω) + L.ρ * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω + (L.coreArithmeticDef_62 : ℤ) ^ L.n * core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω : ℤ) : ZMod L.CoreArithmeticNs2002)

theorem core_arithmetic_eq_lem_20486 : MatrixLinearNs1134 (fun ω (j : Fin L.N) => L.IsArtinGaloisLtPred22 j ω) := by
  obtain ⟨-, hC, hi⟩ := convex_measure_iff_lem_102.mp L.core_arithmetic_eq_lem_4326
  have hT := L.core_arithmetic_eq_lem_8182 hC
  have h_mem_hyp_4128 : Indep L.polynomialRingsDef_896 L.MatrixLinearNs312 := hi.symm.mono L.core_arithmetic_eq_lem_23594 fun _ _ h => h
  have := (Indep.wittSubspaceDef_454 hT h_mem_hyp_4128 fun x => Equiv.addLeft fun _ : Fin L.N => ((L.coreArithmeticDef_1170 x : ℤ) : ZMod L.CoreArithmeticNs2002)).1
  convert this using 1
  funext ω j
  simp only [IsArtinGaloisLtPred22, polynomialRingsDef_896, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end CoreArithmeticNs884
end AnalyticZeroFree
