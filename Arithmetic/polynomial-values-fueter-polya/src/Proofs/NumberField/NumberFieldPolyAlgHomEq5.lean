module
public import Proofs.NumberField.NumberFieldPolyMatrixLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem alg_hom_eq_lem_272 (hV : AuxNs1781) (O : aux_decl_252 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, aux_sym_42 O (x + y) = aux_sym_42 O x + aux_sym_42 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, aux_sym_42 O (x * y) = aux_sym_42 O x * aux_sym_42 O y) ∧
    ∀ c : F, aux_sym_42 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem aeval_eq_lem_55 (hV : AuxNs1781) (O : aux_decl_252 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ aux_sym_42 O (aeval t p) = p.eval (aux_sym_42 O t) := by
  obtain ⟨aux_sym_1264, hmul, hc⟩ := alg_hom_eq_lem_272 hV O
  have aux_sym_5406 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ aux_sym_42 O (t ^ n) = aux_sym_42 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, aux_sym_1264 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (aux_sym_5406 n).1, by rw [hmul _ ha _ (aux_sym_5406 n).1, hc, (aux_sym_5406 n).2]⟩

private theorem sum_lem_261 (hV : AuxNs1781) (O : aux_decl_252 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ aux_sym_42 O (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_42 O (f i) := by
  classical
  obtain ⟨aux_sym_1264, -, hc⟩ := alg_hom_eq_lem_272 hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [aux_sym_1264 _ (hf a) _ ih.1, ih.2]⟩

private theorem eval_sum_lem (hV : AuxNs1781) (𝓑 : AuxNs143 F K) (O : aux_decl_252 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_step_35907 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    aux_sym_42 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (aux_sym_8512 𝓑.m 𝓑.table l k a).eval (aux_sym_42 O 𝓑.t) * aux_sym_42 O (𝓑.ω a)) /
        (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := alg_hom_eq_lem_272 hV O
  have h_step_25556 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_step_35907 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, h_step_29792⟩ := aeval_eq_lem_55 hV O ht (polyDetDef_2 𝓑.m 𝓑.table)
  have h_step_39298 : ∀ n : ℕ, aeval 𝓑.t (polyDetDef_2 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      aux_sym_42 O (aeval 𝓑.t (polyDetDef_2 𝓑.m 𝓑.table) ^ n) =
        (polyDetDef_2 𝓑.m 𝓑.table).eval (aux_sym_42 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := aeval_eq_lem_55 hV O ht (polyDetDef_2 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have h_step_12338 : ∀ a, aeval 𝓑.t (aux_sym_8512 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (aeval_eq_lem_55 hV O ht _).1 (hω a)
  have h := congrArg (aux_sym_42 O) (aeval_sum_lem_7 𝓑 l k)
  rw [hmul _ (h_step_39298 (k + 1)).1 _ (h_step_25556 k), (h_step_39298 (k + 1)).2,
    (sum_lem_261 hV O Finset.univ _ h_step_12338).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (aeval_eq_lem_55 hV O ht _).1 _ (hω a), (aeval_eq_lem_55 hV O ht _).2]

end Values

theorem aux_lem_6140 : auxDef_5717 := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨aux_sym_9857, hdisc, h_step_27226⟩ := hP
  obtain ⟨h_step_38711, h_step_9845⟩ := h_step_27226 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (aux_sym_42 O (𝓑.ω a)) ≤ H := fun a =>
    h_step_27226 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have h_step_35907 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_step_27226 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (aux_sym_6339 _).trans h_step_9845
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.poly_fld_10 l l' a h
      have := hS.aux_sym_1636 l
      have := hS.aux_sym_1636 l'
      omega
  rw [eval_sum_lem hV 𝓑 O aux_sym_9857 h_step_38711 (fun a => (hω a).1) h_step_35907 hdisc l k]
  refine (eval_sum_le_of_poly_lem hL.1 𝓑.m 𝓑.table g H (aux_sym_42 O 𝓑.t)
    (fun a => aux_sym_42 O (𝓑.ω a)) hm hd hS.table h_step_9845 (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end AuxNs3019.AuxNs6255
