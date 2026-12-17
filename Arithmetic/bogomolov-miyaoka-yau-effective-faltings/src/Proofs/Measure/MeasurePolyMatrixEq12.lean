module

public import Proofs.Measure.MeasurePolyMatrixMono
import Proofs.Polynomial.PolyMatrixTendstoEq
public import Proofs.Polynomial.PolyMatrixDetLt
import Proofs.Matrix.MatrixEnnrealNnrealEq2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs784
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : AuxStruct29 M k)

theorem aux_eq_lem_9060 (j : ℕ) : D.aux_sym_204 (D.aux_sym_5734 - j) = j + 1 := by
  rw [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem aux_lem_26783 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem sum_prod_mem_lem_3 (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    AuxNs231.aux_sym_317 (1 + ∑ v, j v) (∏ v, polyMatrixDef_9 (D.g v) 0 ^ j v) w ∈ (D.aux_decl_973 (1 + ∑ v, j v)).1 := by
  refine aux_sym_3844.i_inf_iff_lem_3.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine AuxNs231.mem_of_poly_matrix_lem (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (AuxNs231.lt_of_poly_lem_9 ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => AuxNs231.poly_le_of_matrix_lem_3 (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem aux_lem_23348 : ∃ p, D.aux_sym_10349 p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => AuxNs1519.eventually_ne_zero_lem_5 (aux_lem_26783 D v)).exists
  exact ⟨aux_sym_283 s, aux_ne_zero_lem_515 s, hs⟩

theorem aux_eq_lem_2962 : D.aux_sym_7152 0 = AuxNs4727.const ⊥ := AuxNs4727.ext (funext fun e => (D.aux_eq_lem_9561 e).trans (AuxNs4727.aux_eq_lem_1469 e).symm)
theorem aux_eq_lem_12756 {e : ℕ} (he : 2 * D.aux_sym_5734 < e) : D.aux_sym_7152 e = AuxNs4727.const ⊤ :=
  AuxNs4727.ext (funext fun e' => (D.aux_eq_lem_7189 he e').trans (AuxNs4727.aux_eq_lem_15885 e').symm)
theorem aux_le_lem_2540 {e e' : ℕ} (h : e ≤ e') : D.aux_sym_7152 e ≤ D.aux_sym_7152 e' := D.aux_mono_lem_143 h

theorem aux_le_lem_3931 (𝔟 : AuxNs4727 M) (e : ℕ) : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b (e + 1) ⊓ D.aux_decl_973 (e + 1)) ≤
    aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) + (𝔟.aux_decl_208 (D.aux_sym_7152 (e + 1))).aux_sym_332 := by
  obtain ⟨s, hs⟩ := aux_lem_23348 D
  have hs' : D.aux_sym_10349 (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [AuxStruct29.aux_sym_378] at h ⊢
    linear_combination -h)⟩
  rw [AuxNs1519.aux_eq_lem_10335 hs.1, AuxStruct26.Sub.eq_of_matrix_lem_9, 𝔟.sat _ _ e (AuxNs1519.aux_ne_zero_lem_252 hs.1), D.aux_eq_lem_15587 hs', add_comm,
    ← AuxNs4727.aux_sym_5305 _ hs.1]
  refine add_le_add le_rfl (aux_sym_3844.aux_sym_4351.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (AuxStruct26.Sub.aux_lem_91 _ ?_)))
  exact inf_le_inf_left _ (D.aux_le_lem_2179 le_rfl)

theorem finset_sum_le_lem_72 (𝔟 : AuxNs4727 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) ≤
    ∑ j ∈ Finset.range e, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 p ⊓ (D.aux_sym_7152 (j + 1)).aux_sym_347 p) := by
  induction e with
  | zero => simp [AuxNs1519.aux_eq_zero_lem_495]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (aux_le_lem_3931 D 𝔟 e).trans (add_le_add ih (AuxNs4727.aux_le_lem_9253 _ _ hp))

theorem i_inf_sum_le_lem (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.aux_sym_7152 (1 + ∑ v, j v)).aux_sym_347 p := by
  intro x hx
  have sat := AuxNs777.AuxNs809.aux_decl_100 (a := D.aux_sym_10797 (1 + ∑ v, j v)) Finset.univ fun v =>
    (AuxNs777.AuxNs809.aux_sym_378 (D.aux_lem_8564 _) (aux_lem_26783 D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.aux_sym_10797 (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, AuxStruct26.Sub.iff_of_matrix_lem]
    convert D.aux_le_lem_2179 le_rfl (sum_prod_mem_lem_3 D j (w := x ()) (aux_sym_3844.i_inf_iff_lem_3.1 hx)) using 1
    funext r
    simp [aux_sym_9294, polyMatrixCoeffDef_3, AuxNs231.aux_sym_317, polyMatrixDef_9]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.aux_sym_7152 (1 + ∑ v, j v)).b e).map (aux_sym_8762 p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [aux_sym_9294, aux_sym_8762]

theorem i_inf_sum_le_lem_2 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.aux_sym_228.aux_sym_347 p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have aux_sym_5807 : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.aux_sym_5734 - (∑ v, j v : ℕ) := by
      rw [AuxStruct29.aux_sym_5734, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => aux_sym_5807 v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.aux_sym_228.aux_sym_347 p).anti le)
    change _ ≤ (D.aux_sym_7152 (D.aux_sym_204 _)).aux_sym_347 p
    rw [aux_eq_lem_9060, add_comm]
    exact (iInf_mono fun v => by rw [aux_sym_5807, ← (D.int v).1]).trans (i_inf_sum_le_lem D j p)
  · obtain ⟨v, aux_sym_6589⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 aux_sym_6589)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end AuxNs784
end aux_sym_10033
end aux_sym_4249
