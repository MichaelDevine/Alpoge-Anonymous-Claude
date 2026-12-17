module

public import Proofs.Polynomial.PolyMatrixDetIff3

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem aux_le_lem_9353 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    𝔟.auxDef_6872 g c ≤ h_step_20252.auxDef_6872 g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (aux_lem_91 _ (inf_le_inf_right _ (AuxNs4727.le_of_matrix_lem_142 h g _))) _)

theorem aux_lem_15493 (hg : g.det ≠ 0) (c : AuxNs66 M) (S : M.Sub Unit) : (AuxNs4727.const S).auxDef_6872 g c = c.aux_decl_958 Unit S := by
  refine aux_sym_3844.aux_eq_lem_8229 ?_ (by rw [aux_eq_lem_5322 hg, AuxNs4727.aux_eq_lem_12304, c.aux_eq_lem_15836])
  rw [i_sup_eq_of_matrix_lem_2, i_sup_eq_lem_53]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (aux_le_lem_9455 fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := aux_iff_lem_1234.1 hw
  rw [AuxNs4727.aux_eq_lem_8431 S hg, aux_iff_lem_857] at hx
  exact aux_iff_lem_1491.2 ⟨x j, aux_iff_lem_830.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : AuxNs66 M} {m : ℤ} (hz : c'.z = c.z.aux_sym_366 m) (hz' : c'.z' = c.z'.aux_sym_366 (-m))
include hz hz'

omit hz' in
private theorem aux_eq_lem_11263 (k : ℤ) : aux_sym_212 c'.z k = aux_sym_212 c.z (k - m) := by
  rw [hz, aux_sym_212, aux_sym_6440.aux_sym_3903, aux_eq_lem_10181 _ (Int.cast_sub k m).symm]

omit hz in
private theorem aux_eq_lem_6094 (k : ℤ) : aux_sym_212 c'.z' k = aux_sym_212 c.z' (k + m) := by
  rw [hz', aux_sym_212, aux_sym_6440.aux_sym_3903, aux_eq_lem_10181 _ (m := k + m) (by simp)]

theorem eq_of_det_lem_10 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) : aux_sym_124 𝔟 g c' = aux_sym_124 𝔟 g c := by
  have e : ∀ n N, aux_sym_3054 (aux_sym_212 c'.z) n (N + m) = aux_sym_3054 (aux_sym_212 c.z) n N := fun n N =>
    congrArg aux_sym_3244 (funext fun i => by rw [aux_eq_lem_11263 hz]; congr 1; ring)
  have e' : ∀ n N, aux_decl_431 c' n (N + m) = aux_decl_431 c n N := fun n N =>
    congrArg aux_sym_3244 (funext fun i => by simp only [aux_eq_lem_11263 hz, aux_eq_lem_6094 hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← aux_lem_19918 𝔟 hg h.1.1 h.1.2, ← aux_lem_19918 𝔟 hg h.2.1 h.2.2, lead, lead, aux_decl_349, aux_decl_349, add_right_comm, e, e, e']

theorem aux_eq_lem_8729 (S : M.Sub Unit) : (swap c').aux_decl_958 Unit S = (swap c).aux_decl_958 Unit S := by
  rw [i_sup_eq_lem_53, i_sup_eq_lem_53, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ aux_sym_212 (swap c).z k) ⊔ aux_sym_212 (swap c).z (k + 1)) ⊓ aux_sym_212 (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, aux_eq_lem_11263 hz, aux_eq_lem_6094 hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem eq_of_det_lem_54 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) : 𝔟.auxDef_6872 g c' = 𝔟.auxDef_6872 g c := by
  rw [eq_of_matrix_lem_95, eq_of_matrix_lem_95, eq_of_det_lem_10 hz hz' hg, aux_eq_lem_8729 hz hz']
end Cells

theorem eq_of_det_lem_43 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {c c' : AuxNs66 M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.auxDef_6872 g c' = 𝔟.auxDef_6872 g c :=
  eq_of_det_lem_54 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem aux_lem_27911 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {c : AuxNs66 M} (hz : c.z = 0) : 𝔟.auxDef_6872 g c = 𝔟.aux_sym_347 (aux_sym_1536 g) := by
  have hp : aux_sym_1536 g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine aux_sym_3844.aux_eq_lem_8229 ?_ (by rw [aux_eq_lem_5322 hg, 𝔟.aux_sym_5305 hp])
  let c₀ : AuxNs66 M := ⟨c.z, c.z', 0, c.aux_sym_2786, hz ▸ AuxNs2652.aux_sym_256⟩
  rw [← eq_of_det_lem_43 hg 𝔟 (c := c) (c' := c₀) rfl rfl, i_sup_eq_of_matrix_lem_2, ← 𝔟.aux_eq_lem_3651 hg]
  refine iSup_le fun j => inf_le_left.trans (aux_le_lem_9455 fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := aux_iff_lem_1234.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [aux_eq_lem_14655 c₀.int (by simp), aux_sym_7702, sub_eq_zero] at h
  exact iff_of_matrix_lem_36.2 ⟨x, hx, (aux_eq_lem_2388 (0 : Fin 1) x).trans h.symm⟩

section AuxNs6727
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem aux_mem_lem_1265 (h : ∀ k < i, y k ∈ U) : aux_sym_47 M.W T y i - T i i • y i ∈ U := by
  rw [aux_sym_9294, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem aux_mem_lem_1979 (h : ∀ k ≤ i, y k ∈ U) : aux_sym_47 M.W T y i ∈ U := by
  rw [← sub_add_cancel (aux_sym_47 M.W T y i) (T i i • y i)]
  exact U.add_mem (aux_mem_lem_1265 hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end AuxNs6727

private theorem coeff_le_of_matrix_lem {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    matrixDef_277 τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (polyMatrixDef_9 τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [matrixDef_277, polyMatrixDef_9, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem aux_le_lem_5506 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : AuxNs4727 M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.aux_decl_164 (τ * g) z R j ≤ 𝔟.aux_decl_164 g z R j := by
  have mono := 𝔟.aux_mono_lem_112 (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (iff_of_matrix_lem_7.2 ?_) le_sup_right
  rw [inf_comm, AuxNs4727.aux_sym_3864, aux_sym_7861.i_sup_eq_lem_11 mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → matrixDef_277 τ e i k = 0 := fun i k hi => by
    rw [coeff_le_of_matrix_lem h, ite_eq_right (by omega)]
  have h_step_34372 : matrixDef_277 τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [coeff_le_of_matrix_lem h, polyMatrixDef_9, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (aux_sym_212 z (R - i + if i < j then 1 else 0)).aux_sym_241 := fun k i hk => by
    have := (aux_iff_lem_857 _ _).1 hx'.1 i
    rw [aux_sym_6670 he, aux_eq_lem_10181 z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have aux_sym_3864 : aux_sym_47 M.W (trunc K (2 * R + 1) e) (aux_sym_47 M.W (matrixDef_277 τ e) y) ∈ (𝔟.aux_sym_3864 g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, iff_of_matrix_lem, aux_sym_2966, ← eq_of_matrix_lem_552], rfl⟩
  rw [iff_of_matrix_lem, aux_iff_lem_1499, aux_eq_lem_2388, aux_sym_6670 he]
  rw [aux_sym_6670 he] at aux_sym_3864
  refine aux_iff_lem_1234.2 ⟨_, Submodule.smul_mem _ (matrixDef_277 τ e (j.castLE he) (j.castLE he))⁻¹ aux_sym_3864, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (aux_mem_lem_1979 hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine aux_lem_11169 (aux_lem_13597 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ h_step_34372 (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (aux_mem_lem_1265 hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine aux_lem_11169 (aux_lem_13597 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem eq_of_matrix_det_lem_40 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M) : 𝔟.auxDef_6872 g' c = 𝔟.auxDef_6872 g c := by
  refine aux_sym_3844.aux_eq_lem_8229 ?_ (by rw [aux_eq_lem_5322 hg, aux_eq_lem_5322 hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have aux_sym_9805 : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (aux_le_lem_5506 aux_sym_9805 (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end aux_sym_10033.AuxNs1315
end aux_sym_4249
