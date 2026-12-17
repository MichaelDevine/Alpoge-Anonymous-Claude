import Proofs.NumberField.NumberFieldMvpolyMatrixDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
open Projectivization (mk)
def aux_sym_378 (t : Fin 2 → aux_sym_7787) : aux_sym_7951 aux_sym_7787 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem aux_sym_6770 (t) : (aux_sym_378 t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem aux_iff_lem_606 {t u : Fin 2 → aux_sym_7787} (h : t ≠ 0) (k : u ≠ 0) : eval u (aux_sym_378 t) = 0 ↔ mk aux_sym_7787 u k = mk aux_sym_7787 t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [aux_sym_378, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem aux_lem_3143 {t u : Fin 2 → aux_sym_7787} (h : t ≠ 0) : ¬ auxDef_9118 (aux_sym_378 t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [aux_sym_378])
theorem aux_lem_11835 {A B : aux_sym_7951 aux_sym_7787 1} {t} : auxDef_9118 (A * B) t ↔ auxDef_9118 A t ∨ auxDef_9118 B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [auxDef_9118, pderiv_mul, a, b]
theorem aux_lem_10038 {G : aux_sym_7951 aux_sym_7787 1} {d : ℕ} (h : G.IsHomogeneous d) {c : aux_sym_7787} (c0 : c ≠ 0) {t} : auxDef_9118 G (c • t) ↔ auxDef_9118 G t := by
  simp only [auxDef_9118, eval_lem h, fun i => eval_lem (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : aux_sym_10004.aux_sym_328 aux_sym_7787 N e) (e0 : 0 < e) : AuxNs.aux_sym_328 aux_sym_7787 N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.aux_ne_zero_lem_1096 n (funext h)⟩
theorem aux_iff_lem_157 {c : aux_sym_7787} (h : c ≠ 0) {G : aux_sym_7951 aux_sym_7787 1} {t} : auxDef_9118 (C c * G) t ↔ auxDef_9118 G t := by simp [auxDef_9118, pderiv_C_mul, h]

end aux_sym_10004.AuxNs3998.U
