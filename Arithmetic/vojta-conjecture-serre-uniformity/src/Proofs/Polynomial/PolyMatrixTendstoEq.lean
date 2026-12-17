module

public import Proofs.Polynomial.PolyMatrixEnnrealEq

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs1519
open AuxStruct26.Sub aux_sym_3844 AuxNs777
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_30142 (p : K × K) (α β : K) (e : ℕ) :
    aux_sym_8762 p (e + 1) * auxDef_4167 α β e = (α * p.1 + β * p.2) • aux_sym_8762 p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [eq_of_matrix_lem_275, aux_sym_8762, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_lem_6647 (c : K) (p : K × K) (e : ℕ) : aux_sym_8762 (c • p) e = c ^ (e - 1) • aux_sym_8762 p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [aux_sym_8762, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem aux_eq_lem_16261 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : aux_sym_254 (auxDef_4167 α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_318
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact eq_of_matrix_lem_11 hs

theorem aux_ne_zero_lem_252 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem aux_eq_lem_10335 {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    aux_sym_6360 A = aux_sym_6360 (M := M) (A.map (aux_sym_8762 p (e + 1))) + aux_sym_6360 (M := M) (A.aux_sym_254 (auxDef_4167 p.2 (-p.1) e)) :=
  eq_of_matrix_lem_145 (aux_eq_lem_16261 (aux_ne_zero_lem_252 hp) e) (aux_eq_lem_10214 hp e) A

theorem aux_le_lem_1048 {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.aux_sym_254 (auxDef_4167 α β e)).map (aux_sym_8762 p e) ≤ A.map (aux_sym_8762 p (e + 1)) := by
  rw [← eq_of_matrix_lem_555 h.isUnit, ← aux_lem_30142, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact aux_lem_91 _ (le_of_matrix_lem_3 _ A)

theorem aux_lem_9123 {a : AuxStruct302 M} (h : a.AuxNs387) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (aux_sym_8762 p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (aux_lem_91 _ (iff_of_matrix_lem_7.1 (h α β e))).trans (aux_le_lem_1048 hl _)

theorem aux_ne_zero_lem_1095 {s s' : OnePoint K} (h : s' ≠ s) : (aux_sym_283 s).2 * (aux_sym_283 s').1 + -(aux_sym_283 s).1 * (aux_sym_283 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [aux_sym_283]
  · simp [aux_sym_283]
  · simpa [aux_sym_283, add_neg_eq_zero] using h

theorem eventually_ne_zero_lem_5 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (aux_sym_283 s).1 + β * (aux_sym_283 s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := aux_lem_27891 (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (aux_sym_283 s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(aux_sym_283 s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (aux_ne_zero_lem_1095 hs)

theorem AuxNs2146.eventually_le_of_poly_lem {q : K[X]} {m : ℕ} (h : AuxNs2146 q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.aux_sym_254 (polyMatrixCoeffDef_3 q e (e + m))).map (aux_sym_8762 (aux_sym_283 s) e) ≤ A.map (aux_sym_8762 (aux_sym_283 s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show polyMatrixCoeffDef_3 (1 : K[X]) e (e + 0) = 1 from aux_sym_7607 e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, eventually_ne_zero_lem_5 h₀] with s hs hl A
    rw [← eq_of_poly_lem_68 _ (e' := e + m) (by have := hq.poly_le_lem_3; omega), ← aux_eq_lem_255]
    refine (hs _).trans ?_
    have := aux_le_lem_1048 hl (e := e + m) A
    rwa [aux_sym_1805] at this

theorem aux_sym_1986 (T : Finset (OnePoint K)) : ∃ q, AuxNs2146 q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), aux_sym_6360 A ≤ ∑ s ∈ T, aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) e')) +
      aux_sym_6360 (M := M) (A.aux_sym_254 (polyMatrixCoeffDef_3 q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [aux_sym_7607]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (aux_ne_zero_lem_252 (aux_ne_zero_lem_515 s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := aux_eq_lem_10335 (aux_ne_zero_lem_515 s) (e := e + T.card) A
    have h₂ := ih e _ rfl (aux_sym_254 (auxDef_4167 (aux_sym_283 s).2 (-(aux_sym_283 s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      aux_le_lem_1915 (aux_le_lem_1048 (aux_ne_zero_lem_1095 (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [aux_eq_lem_255, aux_sym_1805, eq_of_poly_lem_68 _ (by have := hq.poly_le_lem_3; omega), ← aux_sym_1805] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem aux_eq_zero_lem_495 (A : M.Sub (Fin 0)) : aux_sym_6360 A = 0 := by rw [aux_eq_lem_13290 A ⊥, aux_eq_zero_lem_1398]

theorem sum_le_lem_203 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    aux_sym_6360 A ≤ ∑ s ∈ T, aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) T.card)) := by
  obtain ⟨q, -, h⟩ := aux_sym_1986 (M := M) T
  simpa only [aux_eq_zero_lem_495, add_zero] using h 0 _ (zero_add _).symm A

theorem le_of_eventually_lem_5 [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ) : aux_sym_6360 A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (sum_le_lem_203 T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem aux_le_lem_3877 [Infinite K] {a : AuxStruct302 M} (h : a.AuxNs387) {ρ : ℝ}
    (aux_sym_398 : ∀ s e, aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ) (e : ℕ) : aux_sym_6360 (a.iSupProdDef e) ≤ e * ρ := by
  rw [i_sup_eq_lem_44]
  refine i_sup_le_lem_17 (aux_le_lem_8650 h e) fun x => le_of_eventually_lem_5 ?_
  filter_upwards [x.2.eventually_le_of_poly_lem (M := M) e] with s hs
  exact (aux_le_lem_1915 (hs _)).trans (aux_sym_398 s _)

theorem tendsto_nhds_of_finset_lem {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_nhds_lem_228 {a : AuxStruct302 M} (h : a.AuxNs387) {ρ C : ℝ}
    (aux_sym_398 : ∀ s e, aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ aux_sym_6360 (a e)) :
    Tendsto (fun s => aux_sym_6360 (M := M) (⨆ e, (a e).map (aux_sym_8762 (aux_sym_283 s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_nhds_of_finset_lem (f := fun s => ρ - aux_sym_6360 (M := M) (⨆ e, (a e).map (aux_sym_8762 (aux_sym_283 s) e))) (c := C)
    (fun s => sub_nonneg.2 (i_sup_le_lem_17 (aux_lem_9123 h (aux_ne_zero_lem_515 s)).directed_le (aux_sym_398 s))) fun T => by
      have h₁ := (hlg _).trans (sum_le_lem_203 T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        aux_le_lem_1915 (le_iSup (α := M.Sub Unit) (fun e => (a e).map (aux_sym_8762 (aux_sym_283 s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end AuxNs1519
end aux_sym_10033
end aux_sym_4249
