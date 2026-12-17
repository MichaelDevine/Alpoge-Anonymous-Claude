module
public import Proofs.Measure.MeasureIntegrableIntegralDefs12

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs3080
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : AuxStruct29 M k) (Λ : AuxNs1460 K)
variable {nd : Fin k → OnePoint K}

theorem aux_eq_lem_1766 {v : Fin k} {s : OnePoint K} (h : D.aux_sym_378 v (aux_sym_283 s) = 0) : ∃ c : K, D.g v 0 = c • aux_sym_439 s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [AuxStruct29.aux_sym_378, aux_sym_283] at h
    fin_cases i <;> simp [aux_sym_439, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [AuxStruct29.aux_sym_378, aux_sym_283] at h
    fin_cases i <;> simp [aux_sym_439]
    linear_combination h

theorem aux_injective_lem_216 (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra aux_sym_8036
  obtain ⟨c, hc⟩ := aux_eq_lem_1766 D (hg v)
  obtain ⟨c', hc'⟩ := aux_eq_lem_1766 D (hg w)
  apply D.aux_sym_6434 aux_sym_8036
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_lem_7872 (s : OnePoint K) (a : Fin 2) : aux_sym_439 (Λ.up 1 s) 0 a = Λ.φ (aux_sym_439 s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [AuxNs1460.up, aux_sym_439]

def auxDef_3380 (inj : Function.Injective nd) (f : ℕ) : AuxStruct29 M k :=
  auxDef_7061 ((aux_injective_lem_236 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0)

include hg in
theorem aux_eq_lem_13706 (f : ℕ) (s : OnePoint K) :
    (auxDef_3380 D Λ inj f).aux_sym_228.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f s)) = Λ.Q f • D.aux_sym_228.aux_sym_347 (aux_sym_283 s) := by
  induction f generalizing s with
  | zero =>
    have e := sum_eq_lem_482 (auxDef_3380 D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [auxDef_3380, auxDef_7061] using aux_eq_lem_1766 D (hg v))
      (fun v => by simp [auxDef_3380, auxDef_7061, aux_lem_21796]) (fun w hw => (hw ⟨w, rfl⟩).elim) (aux_sym_283 s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, aux_sym_6440.aux_eq_lem_6083] at e
    simp [e, aux_lem_21796]
  | succ f ih =>
    rw [nnreal_eq_lem_23 Λ (auxDef_3380 D Λ inj f) (auxDef_3380 D Λ inj (f + 1))
      (fun v a => by simp [auxDef_3380, auxDef_7061, ← aux_eq_lem_7872, AuxNs1460.aux_eq_lem_14833])
      (fun v => by simp [auxDef_3380, auxDef_7061, aux_eq_lem_15392, mul_smul]) _ (aux_ne_zero_lem_515 _),
      ← AuxNs1460.aux_eq_lem_15365, AuxNs1460.aux_eq_lem_14833, ih, aux_eq_lem_15392, mul_smul]

include hg in
theorem aux_eq_lem_2153 (f : ℕ) : (auxDef_3380 D Λ inj f).aux_sym_228.auxDef_782 Λ f = Λ.Q f • D.aux_sym_228.auxDef_782 Λ 0 :=
  AuxNs4528.aux_eq_lem_763 _ _ fun s => by
  rw [AuxStruct209.aux_eq_lem_3806, aux_eq_lem_13706 D Λ inj hg, AuxNs4528.aux_eq_lem_6979, AuxStruct209.aux_eq_lem_3806, AuxNs1460.aux_eq_lem_237]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : AuxNs170 N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem aux_eq_lem_6462 (f : ℕ) (c : AuxStruct209 M) : auxDef_3279 Λ N z f c = (auxDef_3380 D Λ hN.inj f).AuxNs6552 c / Λ.Q f := by
  rw [auxDef_3279, AuxStruct29.AuxNs6552, hN.sum_lem_2, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AuxStruct209.aux_eq_lem_4000, ← hz]
  congr 1
  exact AuxStruct209.aux_eq_lem_10030 ((auxDef_3380 D Λ hN.inj f).det v) c ((auxDef_3380 D Λ hN.inj f).int v)

include hg

theorem aux_le_lem_6322 (f : ℕ) (c : AuxStruct209 M) : auxDef_3279 Λ N z f c ≤ aux_sym_6129 (c.auxDef_782 Λ f) (D.aux_sym_228.auxDef_782 Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.aux_lt_lem_1298 f
  rw [aux_eq_lem_6462 D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.auxDef_7978 (auxDef_3380 D Λ hN.inj f).aux_sym_228 := AuxStruct29.aux_sym_2988 _ c
    _ = _ := by
      rw [← AuxStruct209.aux_eq_lem_862 c _ f (Λ := Λ), aux_eq_lem_2153 D Λ hN.inj hg, eq_of_nnreal_lem_359, mul_comm]

theorem aux_le_lem_7124 {ξ : AuxNs4528 Λ M} (h : ξ.AuxNs1207) : AuxNs4528.AuxNs6552 N z ξ ≤ aux_sym_6129 ξ (D.aux_sym_228.auxDef_782 Λ 0) := by
  obtain ⟨f, c, low, hc, aux_sym_8976, hle⟩ := tendsto_nhds_le_lem_3 N z h
  have hcont : Continuous fun x : AuxNs4528 Λ M => aux_sym_6129 x (D.aux_sym_228.auxDef_782 Λ 0) :=
    continuous_lem_125.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' aux_sym_8976 ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (aux_le_lem_6322 D Λ hg hN hz _ _)

theorem aux_le_lem_5375 : aux_sym_2804 (D.aux_sym_228.auxDef_782 Λ 0) ^ 2 ≤ AuxNs4528.AuxNs6552 N z (D.aux_sym_228.auxDef_782 Λ 0) := by
  have h0 := aux_eq_lem_2153 D Λ hN.inj hg 0
  rw [aux_lem_21796, one_smul] at h0
  have e := aux_le_lem_842 N z 0 (auxDef_3380 D Λ hN.inj 0).aux_sym_228 (Λ := Λ)
  rw [aux_eq_lem_6462 D Λ hN hz, aux_lem_21796, NNReal.coe_one, div_one, AuxStruct29.aux_eq_lem_4728,
    ← AuxStruct209.aux_eq_lem_862 _ _ 0 (Λ := Λ), h0, aux_sym_2604] at e
  exact e

end AuxNs3080
end aux_sym_10033
end aux_sym_4249
