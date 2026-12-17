module
public import Proofs.Measure.MeasureIntegralPoly7
import Proofs.Measure.MeasureIntegrableIntegral78

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section AuxNs4651
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 h_step_20252 : AuxNs4727 M) (c c' : AuxStruct209 M)
theorem aux_eq_lem_9942 (z z' : M.F) (q : ℕ) : auxDef_6773 (z ⊞₂ z') q = auxDef_6773 z q ⊞₂ auxDef_11050 fun _ => z' := by
  rw [auxDef_6773, auxDef_6773, aux_eq_lem_11135]; simp only [aux_sym_6440.aux_eq_lem_14433]
theorem dist_eq_lem_10 (z z' : M.F) (q : ℕ) : dist (auxDef_6773 z q) (auxDef_6773 z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_eq_lem_117, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem aux_eq_lem_10164 (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    auxDef_6773 (aux_sym_3431 z z' t) q = aux_sym_3431 (auxDef_6773 z q) (auxDef_6773 z' q) t := by
  rw [auxDef_6773, auxDef_6773, auxDef_6773, aux_eq_lem_10808 _ _ ht]; congr 1; funext i
  exact aux_eq_lem_5521 (aux_sym_6440.aux_lem_28296 ((i : ℕ) : ℝ)) z z' ht
theorem AuxStruct209.aux_eq_lem_3856 {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.aux_sym_347 p).aux_decl_3 = (c.aux_sym_347 p').aux_decl_3 := by
  refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
  rw [aux_sym_6440.aux_eq_lem_3850]
  show aux_sym_3844.aux_sym_6360 ((c.step a).aux_sym_347 p') = aux_sym_3844.aux_sym_6360 ((c.step a).aux_sym_347 p)
  rw [AuxNs4727.aux_sym_5305 _ hp', AuxNs4727.aux_sym_5305 _ hp]
theorem AuxStruct209.aux_le_lem_6648 : 0 ≤ c.aux_sym_92 := integral_nonneg fun a => (c.step a).aux_le_lem_6648
include hg
theorem AuxNs4727.tendsto_nhds_lem_195 (z : M.F) : Tendsto (fun q : ℕ => (aux_sym_6129 (auxDef_6773 z q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) -
    aux_sym_6129 (auxDef_6773 (0 : M.F) q) (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q))) / q) atTop (𝓝 (𝔟.aux_sym_281 g z)) := 𝔟.tendsto_nhds_lem_103 hg z
theorem AuxStruct209.tendsto_nhds_lem_195 (z : M.F) : Tendsto (fun q : ℕ => (aux_sym_6129 (auxDef_6773 z q) (c.aux_sym_3864 g hg q) -
    aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q)) / q) atTop (𝓝 (c.aux_sym_281 g z)) :=
  (c.integral_tendsto_le_of_matrix_lem hg z).congr fun q => by rw [integral_div, ← (c.integral_of_matrix_lem hg z q).2]
theorem AuxNs4727.aux_eq_lem_10030 {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) : 𝔟.aux_sym_281 g z = 𝔟.matrixDef_241 g z R := 𝔟.aux_eq_lem_9097 hg hz
theorem AuxStruct209.aux_eq_lem_10030 {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) : c.aux_sym_281 g z = c.matrixDef_241 g z R := by
  unfold AuxStruct209.aux_sym_281 AuxStruct209.matrixDef_241; congr 1; funext a; rw [(c.step a).aux_eq_lem_9097 hg hz]
theorem AuxNs4727.integral_eq_lem_69 (z : M.F) :
    𝔟.aux_sym_281 g z = ∫ θ in (0 : ℝ)..1, 𝔟.aux_sym_281 g ((z.aux_sym_366 θ).aux_decl_82 1 0 one_pos) := 𝔟.integral_eq_lem_66 hg z
theorem AuxNs4727.aux_lem_6402 : 𝔟.aux_sym_281 g 0 = 0 := 𝔟.aux_eq_zero_lem_1967 hg
theorem AuxNs4727.aux_eq_lem_2751 (z : M.F) (a : ℝ) : 𝔟.aux_sym_281 g (z.aux_sym_366 a) = 𝔟.aux_sym_281 g z + a * 𝔟.aux_sym_332 :=
  𝔟.eq_of_matrix_det_lem_92 hg hg (m := a * 𝔟.aux_sym_332) fun q => by rw [𝔟.eq_of_det_lem_37 hg]
theorem AuxNs4727.aux_eq_lem_1293 (S : M.Sub Unit) (z : M.F) : (AuxNs4727.const S).aux_sym_281 g z = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z := by
  simpa [AuxNs4727.aux_eq_zero_lem_1967 _ hg] using AuxNs4727.eq_of_matrix_det_lem_92 (AuxNs4727.const S) (𝔠 := AuxNs4727.const S) hg hg (z := 0) (z' := z)
    (m := aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z) fun q => by rw [AuxNs4727.eq_of_det_lem_55 hg, AuxNs4727.eq_zero_of_matrix_lem_22, zero_add]
theorem AuxNs4727.aux_le_lem_20 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.aux_sym_281 g z ≤ 𝔟.aux_sym_281 g z' := 𝔟.aux_le_lem_8316 hg h
theorem AuxNs4727.aux_le_lem_5452 (h_step_1602 : h_step_20252 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.aux_sym_281 g z - h_step_20252.aux_sym_281 g z ≤ 𝔟.aux_sym_281 g z' - h_step_20252.aux_sym_281 g z' := by
  have t := fun (𝔞 : AuxNs4727 M) (y : M.F) => 𝔞.tendsto_nhds_lem_103 hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t h_step_20252 z)) ((t 𝔟 z').sub (t h_step_20252 z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [AuxNs4727.aux_le_lem_9601 𝔟 h_step_20252 (g := g) h_step_1602 h q]) q.cast_nonneg
theorem AuxNs4727.aux_lem_22116 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.aux_sym_281 g' z = 𝔟.aux_sym_281 g z := by
  simpa using 𝔟.eq_of_matrix_det_lem_92 hg hg' (m := 0) fun q => by simp [𝔟.eq_of_matrix_det_lem_24 hg hg' h z q]
theorem AuxNs4727.aux_eq_lem_7861 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.aux_sym_281 g z = aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z := by
  have hp : aux_sym_1536 g ≠ 0 := fun h => hg (by
    simp only [aux_sym_1536, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.aux_sym_366 a :=
    ⟨z.aux_sym_366 (-a), by rw [aux_sym_6440.aux_eq_lem_752, neg_add_cancel, aux_sym_6440.aux_eq_lem_6083]⟩
  simp only [aux_sym_6440.aux_sym_3903, sub_self] at h₀ h₁
  rw [AuxNs4727.aux_eq_lem_2751 hg 𝔟, 𝔟.aux_eq_lem_5816 hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_8348]
  show _ = _ + a * aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 (aux_sym_1536 g)); rw [AuxNs4727.aux_sym_5305 _ hp]
set_option linter.unusedSectionVars false in
theorem AuxNs4727.aux_eq_lem_5754 (γ : GL (Fin 2) K) (z : M.F) : (𝔟.aux_sym_1354 γ).aux_sym_281 (g * γ) z = 𝔟.aux_sym_281 g z := by
  simp only [AuxNs4727.aux_sym_281, AuxNs4727.eq_of_matrix_lem_812]
theorem AuxNs4727.aux_eq_lem_3652 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (z : M.F) :
    (𝔟.hom φ).aux_sym_281 g (aux_sym_3844.aux_decl_926 φ hφ z) = 𝔟.aux_sym_281 g z := by
  simpa using 𝔟.eq_of_matrix_det_lem_92 (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.aux_eq_lem_4746 φ hφ z q]
omit hg in
theorem AuxNs4727.aux_lem_31313 (Λ : AuxNs1460 K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).aux_sym_281 (aux_sym_439 s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.aux_sym_281 (aux_sym_439 (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (aux_sym_439 t).det ≠ 0 := fun t => by rw [det_eq_lem_43]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_nhds_lem_103 (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.tendsto_nhds_lem_103 (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, AuxNs4727.nnreal_lem_7]
  push_cast
  field_simp
end AuxNs4651
end aux_sym_10033
end aux_sym_4249
