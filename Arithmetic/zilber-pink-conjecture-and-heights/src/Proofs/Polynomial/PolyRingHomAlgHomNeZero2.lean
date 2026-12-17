module
public import Mathlib

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_7583
variable {K : Type} [Field K]

theorem poly_alg_hom_ne_zero_lem_8 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.eval c ≠ 0 := fun h =>
  hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem eval_ne_zero_lem_4 (c : K) (r : RatFunc K) : r.denom.eval c ≠ 0 ∨ r⁻¹.denom.eval c ≠ 0 := by
  refine (em (r.denom.eval c = 0)).symm.imp id fun hd => ?_
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom r
  have hn : r.num.eval c ≠ 0 := fun hn => by simpa [hn, hd] using congrArg (eval c) huv
  rw [← r.num_div_denom, inv_div]
  exact poly_alg_hom_ne_zero_lem_8 _ hn

def evalDef_16 (c : K) : ValuationSubring (RatFunc K) where
  carrier := {r | r.denom.eval c ≠ 0}
  mul_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  one_mem' := by simp
  add_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  zero_mem' := by simp
  neg_mem' {a} ha := by
    have := poly_alg_hom_ne_zero_lem_8 (-a.num) ha
    rwa [map_neg, neg_div, a.num_div_denom] at this
  mem_or_inv_mem' := eval_ne_zero_lem_4 c

def auxDef_5828 (K : Type) [Field K] : ValuationSubring (RatFunc K) where
  carrier := {r | r.intDegree ≤ 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁ : a = 0
    · simp [h₁]
    by_cases h₂ : b = 0
    · simp [h₂]
    rw [RatFunc.intDegree_mul h₁ h₂]
    omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁ : a + b = 0
    · simp [h₁]
    by_cases h₂ : b = 0
    · simpa [h₂] using ha
    exact (RatFunc.intDegree_add_le h₂ h₁).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [RatFunc.intDegree_neg] using ha
  mem_or_inv_mem' r := by
    simp only [Set.mem_ofPred_eq, RatFunc.intDegree_inv]
    omega

def aux_decl_305 (s : OnePoint K) : ValuationSubring (RatFunc K) := s.elim (auxDef_5828 K) evalDef_16

theorem eval_iff_lem_2 {s : OnePoint K} {r : RatFunc K} :
    r ∈ aux_decl_305 s ↔ s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0 := by cases s <;> rfl

theorem eval_iff_lem_4 {c : K} {r : RatFunc K} : r ∈ aux_decl_305 (c : OnePoint K) ↔ r.denom.eval c ≠ 0 :=
  Iff.rfl

theorem aux_mem_lem_1406 (s : OnePoint K) (a : K) : RatFunc.C a ∈ aux_decl_305 s := by
  cases s
  exacts [(RatFunc.intDegree_C a).le, eval_iff_lem_4.mpr (by simp [RatFunc.denom_C])]

theorem aux_mem_lem_1110 (c : K) : (RatFunc.X : RatFunc K) ∈ aux_decl_305 (c : OnePoint K) :=
  eval_iff_lem_4.mpr (by simp [RatFunc.denom_X])

theorem aux_mem_lem_1573 {s : OnePoint K} (a : K) {r : RatFunc K} (hr : r ∈ aux_decl_305 s) : a • r ∈ aux_decl_305 s := by
  rw [RatFunc.smul_eq_C_mul]; exact mul_mem (aux_mem_lem_1406 s a) hr

def ev (c : K) : aux_decl_305 (c : OnePoint K) →+* K where
  toFun r := RatFunc.eval (RingHom.id K) c r.1
  map_one' := by simp
  map_mul' a b := RatFunc.eval_mul _ _ a.2 b.2
  map_zero' := by simp
  map_add' a b := RatFunc.eval_add _ _ a.2 b.2

theorem aux_eq_lem_10329 {c : K} (r : aux_decl_305 (c : OnePoint K)) : ev c r = RatFunc.eval (RingHom.id K) c r.1 :=
  rfl

theorem aux_lem_27393 {c : K} (r : aux_decl_305 (c : OnePoint K)) :
    ∃ r' ∈ aux_decl_305 (c : OnePoint K), r.1 = RatFunc.C (ev c r) + (RatFunc.X - RatFunc.C c) * r' := by
  obtain ⟨f, hf⟩ := r
  have hd : f.denom.eval c ≠ 0 := eval_iff_lem_4.mp hf
  set v := ev c ⟨f, hf⟩
  have aux_sym_6589 : v * f.denom.eval c = f.num.eval c := by
    simp only [v, aux_eq_lem_10329, RatFunc.eval, eval₂_id]
    exact div_mul_cancel₀ _ hd
  set P := f.num - Polynomial.C v * f.denom
  have hP : (X - Polynomial.C c) * (P /ₘ (X - Polynomial.C c)) = P :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp [P, aux_sym_6589])
  have hD : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  refine ⟨algebraMap _ _ (P /ₘ (X - Polynomial.C c)) / algebraMap _ _ f.denom,
    eval_iff_lem_4.mpr (poly_alg_hom_ne_zero_lem_8 _ hd), ?_⟩
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub,
    ← mul_div_assoc, ← map_mul, hP]
  show f = _
  conv_lhs => rw [← f.num_div_denom]
  rw [eq_comm, add_div' _ _ _ hD, ← map_mul, ← map_add]
  simp [P]

theorem aux_eq_zero_lem_917 {c a : K} {r : RatFunc K} (hr : r ∈ aux_decl_305 (c : OnePoint K))
    (h : RatFunc.C a = (RatFunc.X - RatFunc.C c) * r) : a = 0 := by
  have := congrArg (ev c) (show (⟨_, aux_mem_lem_1406 _ a⟩ : aux_decl_305 (c : OnePoint K)) =
    (⟨_, aux_mem_lem_1110 c⟩ - ⟨_, aux_mem_lem_1406 _ c⟩) * ⟨r, hr⟩ from Subtype.ext h)
  rw [map_mul, map_sub] at this
  simpa [aux_eq_lem_10329, RatFunc.eval_C, RatFunc.eval_X] using this
end aux_sym_4249.aux_sym_1256.aux_sym_7583
