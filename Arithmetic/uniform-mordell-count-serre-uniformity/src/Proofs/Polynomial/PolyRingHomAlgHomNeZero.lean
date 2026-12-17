module

public import Mathlib

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_7583
variable {K : Type} [Field K]

theorem poly_alg_hom_ne_zero_lem_8 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.eval c ≠ 0 :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem eval_ne_zero_lem_4 (c : K) (r : RatFunc K) : r.denom.eval c ≠ 0 ∨ r⁻¹.denom.eval c ≠ 0 := by
  by_cases h : r.denom.eval c = 0
  · right
    have hn : r.num.eval c ≠ 0 := by
      intro hn
      obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
      have := congrArg (eval c) hab
      simp [h, hn] at this
    rw [← r.num_div_denom, inv_div]
    exact poly_alg_hom_ne_zero_lem_8 _ hn
  · exact Or.inl h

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
    r ∈ aux_decl_305 s ↔ s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0 := by
  induction s using OnePoint.rec <;> exact Iff.rfl

theorem eval_iff_lem_4 {c : K} {r : RatFunc K} : r ∈ aux_decl_305 (c : OnePoint K) ↔ r.denom.eval c ≠ 0 := Iff.rfl

theorem aux_mem_lem_1406 (s : OnePoint K) (a : K) : RatFunc.C a ∈ aux_decl_305 s := by
  rw [eval_iff_lem_2]
  induction s using OnePoint.rec <;> simp

theorem aux_mem_lem_1110 (c : K) : (RatFunc.X : RatFunc K) ∈ aux_decl_305 (c : OnePoint K) := by
  simp [eval_iff_lem_4]

theorem aux_mem_lem_1573 {s : OnePoint K} (a : K) {r : RatFunc K} (hr : r ∈ aux_decl_305 s) : a • r ∈ aux_decl_305 s := by
  rw [RatFunc.smul_eq_C_mul]
  exact mul_mem (aux_mem_lem_1406 s a) hr

def ev (c : K) : aux_decl_305 (c : OnePoint K) →+* K where
  toFun r := RatFunc.eval (RingHom.id K) c r.1
  map_one' := by simp
  map_mul' a b := RatFunc.eval_mul _ _ a.2 b.2
  map_zero' := by simp
  map_add' a b := RatFunc.eval_add _ _ a.2 b.2

theorem aux_eq_lem_10329 {c : K} (r : aux_decl_305 (c : OnePoint K)) : ev c r = RatFunc.eval (RingHom.id K) c r.1 := rfl

theorem aux_lem_27393 {c : K} (r : aux_decl_305 (c : OnePoint K)) :
    ∃ r' ∈ aux_decl_305 (c : OnePoint K), r.1 = RatFunc.C (ev c r) + (RatFunc.X - RatFunc.C c) * r' := by
  obtain ⟨r, hr⟩ := r
  have hd : r.denom.eval c ≠ 0 := hr
  set v := ev c ⟨r, hr⟩ with aux_sym_6589
  have aux_sym_5102 : (r.num - C v * r.denom).IsRoot c := by
    have : v = r.num.eval c / r.denom.eval c := rfl
    simp [IsRoot, this, hd]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 aux_sym_5102
  refine ⟨_, poly_alg_hom_ne_zero_lem_8 q hd, ?_⟩
  have h0 : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) hq
  simp only [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at h1
  rw [← mul_div_assoc, ← h1, sub_div, mul_div_assoc, div_self h0, r.num_div_denom]
  ring

theorem aux_eq_zero_lem_917 {c a : K} {r : RatFunc K} (hr : r ∈ aux_decl_305 (c : OnePoint K))
    (h : RatFunc.C a = (RatFunc.X - RatFunc.C c) * r) : a = 0 := by
  have h' : (⟨_, aux_mem_lem_1406 _ a⟩ : aux_decl_305 (c : OnePoint K)) = (⟨_, aux_mem_lem_1110 c⟩ - ⟨_, aux_mem_lem_1406 _ c⟩) * ⟨r, hr⟩ :=
    Subtype.ext h
  have := congrArg (ev c) h'
  rw [map_mul, map_sub] at this
  simpa [aux_eq_lem_10329] using this
end aux_sym_4249.aux_sym_1256.aux_sym_7583
