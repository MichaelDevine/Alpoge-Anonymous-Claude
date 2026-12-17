module
public import Proofs.Measure.MeasurePolyMatrixMono2
import Proofs.Polynomial.PolyMatrixSubmoduleLe2
public import Proofs.Polynomial.PolyMatrixDetLt5
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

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
  simp [AuxStruct29.aux_sym_204]

theorem aux_lem_26783 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem aux_lem_29486 {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    AuxNs1519.AuxNs2146 ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact AuxNs1519.AuxNs2146.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ AuxNs1519.AuxNs2146.cons h ih

private theorem eq_of_poly_lem_187 {a : AuxStruct302 M} (ha : a.aux_sym_305) {q : K[X]} {m : ℕ} (hq : AuxNs1519.AuxNs2146 q m)
    (n : ℕ) : (a (n + m)).aux_sym_254 (polyMatrixCoeffDef_3 q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).aux_sym_254 (polyMatrixCoeffDef_3 1 n n) = a n
    rw [AuxNs231.linear_map_eq_of_poly_lem, LinearMap.mulLeft_one, AuxNs231.poly_linear_map_eq_lem, AuxStruct26.Sub.aux_lem_27450]
  | @cons α β h q m hq ih =>
    have hmul : polyMatrixCoeffDef_3 ((C α * X + C β) * q) n (n + m + 1) = auxDef_4167 α β (n + m) * polyMatrixCoeffDef_3 q n (n + m) := by
      rw [aux_sym_1805, AuxNs231.linear_map_eq_of_poly_lem, AuxNs231.linear_map_eq_of_poly_lem, AuxNs231.linear_map_eq_of_poly_lem,
        AuxNs231.eq_of_poly_linear_map_lem_3 _ _ _ fun i hi => AuxNs231.lt_of_poly_lem hq.poly_le_lem_3 (AuxNs231.poly_lt_lem_14 hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).aux_sym_254 (polyMatrixCoeffDef_3 ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← AuxStruct26.Sub.aux_eq_lem_255, ha _ _ _ h, ih]

theorem sum_prod_mem_lem_3 (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    AuxNs231.aux_sym_317 (1 + ∑ v, j v) (∏ v, polyMatrixDef_9 (D.g v) 0 ^ j v) w ∈ (D.aux_decl_973 (1 + ∑ v, j v)).1 := by
  unfold AuxStruct29.aux_decl_973
  refine aux_sym_3844.i_inf_iff_lem_3.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => polyMatrixDef_9 (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine AuxNs231.mem_of_poly_matrix_lem (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (AuxNs231.lt_of_poly_lem_9 ?_)
  · exact AuxStruct26.Sub.aux_iff_lem_16.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => AuxNs231.poly_le_of_matrix_lem_3 _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem aux_lem_23348 : ∃ p, D.aux_sym_10349 p := by
  classical
  have aux_sym_8036 : ∀ v, polyMatrixDef_9 (D.g v) 0 ≠ 0 := fun v h => aux_lem_26783 D v <| by
    simpa [polyMatrixDef_9, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, polyMatrixDef_9 (D.g v) 0).roots.toFinset
  simp [polyMatrixDef_9, eval_prod, Finset.prod_eq_zero_iff] at hs aux_sym_8036
  exact ⟨(s, 1), by simp, fun v => by simpa [AuxStruct29.aux_sym_378] using hs aux_sym_8036 v⟩

theorem aux_eq_lem_2962 : D.aux_sym_7152 0 = AuxNs4727.const ⊥ :=
  AuxNs4727.ext <| funext fun e => (D.aux_eq_lem_9561 e).trans (AuxNs4727.aux_eq_lem_1469 e).symm

theorem aux_eq_lem_12756 {e : ℕ} (he : 2 * D.aux_sym_5734 < e) : D.aux_sym_7152 e = AuxNs4727.const ⊤ :=
  AuxNs4727.ext <| funext fun e' => (D.aux_eq_lem_7189 he e').trans (AuxNs4727.aux_eq_lem_15885 e').symm

theorem aux_le_lem_2540 {e e' : ℕ} (h : e ≤ e') : D.aux_sym_7152 e ≤ D.aux_sym_7152 e' :=
  AuxNs4727.aux_iff_lem_16.2 fun n => D.aux_mono_lem_143 h n

theorem aux_le_lem_3931 (𝔟 : AuxNs4727 M) (e : ℕ) : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b (e + 1) ⊓ D.aux_decl_973 (e + 1)) ≤
    aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) + (𝔟.aux_decl_208 (D.aux_sym_7152 (e + 1))).aux_sym_332 := by
  obtain ⟨p, hp⟩ := aux_lem_23348 D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.aux_sym_10349 (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := AuxNs1519.aux_eq_lem_10335 (M := M) hq (𝔟.b (e + 1) ⊓ D.aux_decl_973 (e + 1))
  rw [AuxStruct26.Sub.eq_of_matrix_lem_9, 𝔟.sat _ _ _ (AuxNs1519.aux_ne_zero_lem_252 hq), D.aux_eq_lem_15587 hoff] at key
  have h_step_23817 : _ ≤ (𝔟.aux_decl_208 (D.aux_sym_7152 (e + 1))).aux_sym_347 (-p.1, -p.2) :=
    (AuxStruct26.Sub.aux_lem_91 _ (inf_le_inf_left _ (D.aux_le_lem_2179 le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(aux_sym_3844.aux_le_lem_1915 h_step_23817).trans_eq (AuxNs4727.aux_sym_5305 _ hq)]

theorem finset_sum_le_lem_72 (𝔟 : AuxNs4727 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.b e ⊓ D.aux_decl_973 e) ≤
    ∑ j ∈ Finset.range e, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 p ⊓ (D.aux_sym_7152 (j + 1)).aux_sym_347 p) := by
  induction e with
  | zero => exact (AuxNs1519.aux_eq_zero_lem_495 _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [aux_le_lem_3931 D 𝔟 n, AuxNs4727.aux_le_lem_9253 𝔟 (D.aux_sym_7152 (n + 1)) hp]

theorem i_inf_sum_le_lem (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.aux_sym_7152 (1 + ∑ v, j v)).aux_sym_347 p := by
  have hF (s : Finset (Fin k)) :
      AuxNs1519.AuxNs2146 (∏ v ∈ s, polyMatrixDef_9 (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using AuxNs1519.AuxNs2146.one
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589, add_comm]
      exact (aux_lem_29486 (aux_lem_26783 D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.aux_sym_7152 (1 + ∑ v, j v)).b 1).1 := by
    rw [← eq_of_poly_lem_187 (D.aux_sym_7152 _).sat (hF Finset.univ) 1, AuxStruct26.Sub.iff_of_matrix_lem]
    convert AuxStruct26.Sub.aux_iff_lem_16.1 (D.aux_le_lem_2179 le_rfl)
      (sum_prod_mem_lem_3 D j (w := x ()) fun v => aux_sym_3844.i_inf_iff_lem_3.1 hx v) using 1
    · rfl
    funext r
    simp [aux_sym_9294, polyMatrixCoeffDef_3, AuxNs231.aux_sym_317]
  refine AuxStruct26.Sub.aux_iff_lem_16.1 (le_iSup (fun n => ((D.aux_sym_7152 (1 + ∑ v, j v)).b n).map (aux_sym_8762 p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [aux_sym_9294, aux_sym_8762]

theorem i_inf_sum_le_lem_2 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.aux_sym_228.aux_sym_347 p).step (∑ v, a v) := by
  by_cases h_step_34892 : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, aux_sym_6589⟩ := h_step_34892
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast aux_sym_6589)
  push Not at h_step_34892
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have h_step_14654 : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (h_step_34892 v))
  have aux_sym_5024 : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := h_step_14654 v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.aux_sym_5734 - ∑ v, ⌈a v⌉ := by simp [AuxStruct29.aux_sym_5734, h_step_14654, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.aux_sym_204 (∑ v, a v) := by rw [AuxStruct29.aux_sym_204]; omega
  rw [iInf_congr aux_sym_5024, AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact (i_inf_sum_le_lem D j p).trans (AuxNs4727.aux_le_lem_53 (aux_le_lem_2540 D hidx) p)

end AuxNs784
end aux_sym_10033
end aux_sym_4249
