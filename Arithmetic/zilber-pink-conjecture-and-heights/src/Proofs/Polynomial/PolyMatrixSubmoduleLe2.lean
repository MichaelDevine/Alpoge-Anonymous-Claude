module
public import Proofs.Polynomial.PolyMatrixDetEq23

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

private theorem le_of_matrix_lem_65 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [AuxStruct26.Sub.aux_eq_lem_195, h]
  have : aux_sym_47 M.W u x = c⁻¹ • aux_sym_47 M.W (c • u) x := by rw [aux_eq_lem_12521, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem aux_lem_30142 (p : K × K) (α β : K) (e : ℕ) :
    aux_sym_8762 p (e + 1) * auxDef_4167 α β e = (α * p.1 + β * p.2) • aux_sym_8762 p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [eq_of_matrix_lem_275, aux_sym_8762, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem aux_eq_lem_6647 (c : K) (p : K × K) (e : ℕ) : aux_sym_8762 (c • p) e = c ^ (e - 1) • aux_sym_8762 p e := by
  ext _ ⟨i, hi⟩
  simp only [aux_sym_8762, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem aux_eq_lem_16261 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : aux_sym_254 (auxDef_4167 α β e) (⊥ : M.Sub _) = ⊥ := by
  refine aux_sym_1805 α β e ▸ eq_of_poly_lem_5 (fun hq => h ?_) e 1 (poly_le_lem_183 α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem aux_ne_zero_lem_252 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem aux_eq_lem_10335 {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    aux_sym_6360 A = aux_sym_6360 (M := M) (A.map (aux_sym_8762 p (e + 1))) + aux_sym_6360 (M := M) (A.aux_sym_254 (auxDef_4167 p.2 (-p.1) e)) := by
  have hL := eq_of_matrix_lem_354 (auxDef_4167 p.2 (-p.1) e) (A.aux_sym_254 (auxDef_4167 p.2 (-p.1) e))
  rw [aux_eq_lem_16261 (aux_ne_zero_lem_252 hp), inf_bot_eq, aux_eq_zero_lem_1398, add_zero, AuxStruct26.Sub.aux_eq_lem_36, inf_comm,
    ← aux_eq_lem_10214 hp] at hL
  rw [hL]
  exact eq_of_matrix_lem_354 _ A

theorem aux_le_lem_1048 {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.aux_sym_254 (auxDef_4167 α β e)).map (aux_sym_8762 p e) ≤ A.map (aux_sym_8762 p (e + 1)) :=
  (le_of_matrix_lem_65 h (aux_lem_30142 p α β e) _).trans (aux_lem_91 _ ((AuxStruct26.Sub.of_matrix_lem _).l_u_le A))

theorem aux_lem_9123 {a : AuxStruct302 M} (h : a.AuxNs387) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (aux_sym_8762 p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (le_of_matrix_lem_65 hαβ (aux_lem_30142 p α β e) _).trans (aux_lem_91 _ (h α β e))

theorem aux_ne_zero_lem_1095 {s s' : OnePoint K} (h : s' ≠ s) : (aux_sym_283 s).2 * (aux_sym_283 s').1 + -(aux_sym_283 s).1 * (aux_sym_283 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [aux_sym_283, ← sub_eq_add_neg, sub_eq_zero]

theorem eventually_ne_zero_lem_5 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (aux_sym_283 s).1 + β * (aux_sym_283 s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun aux_sym_8036 => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := aux_ne_zero_lem_1095 aux_sym_8036
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (aux_sym_283 s').2 * hs - (aux_sym_283 s).2 * hs'
  · linear_combination (aux_sym_283 s).1 * hs' - (aux_sym_283 s').1 * hs

private theorem eq_of_poly_lem_128 {α β : K} {q : K[X]} {m : ℕ} (hq : AuxNs2146 q m) {e : ℕ} :
    polyMatrixCoeffDef_3 ((C α * X + C β) * q) e (e + (m + 1)) = auxDef_4167 α β (e + m) * polyMatrixCoeffDef_3 q e (e + m) := by
  rw [aux_sym_1805, eq_of_poly_lem_68 (e' := e + m) _ (by have := hq.poly_le_lem_3; omega)]
  rfl

theorem AuxNs2146.eventually_le_of_poly_lem {q : K[X]} {m : ℕ} (h : AuxNs2146 q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.aux_sym_254 (polyMatrixCoeffDef_3 q e (e + m))).map (aux_sym_8762 (aux_sym_283 s) e) ≤ A.map (aux_sym_8762 (aux_sym_283 s) (e + m)) := by
  induction h generalizing e with
  | one => simp [aux_sym_7607]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (eventually_ne_zero_lem_5 h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [eq_of_poly_lem_128 hq, ← aux_eq_lem_255]
    exact (hs _).trans (aux_le_lem_1048 hl A)

theorem aux_sym_1986 (T : Finset (OnePoint K)) : ∃ q, AuxNs2146 q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), aux_sym_6360 A ≤ ∑ s ∈ T, aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) e')) +
      aux_sym_6360 (M := M) (A.aux_sym_254 (polyMatrixCoeffDef_3 q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [aux_sym_7607]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (aux_ne_zero_lem_252 (aux_ne_zero_lem_515 s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, aux_eq_lem_10335 (aux_ne_zero_lem_515 s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact aux_sym_4351.monotone (aux_le_lem_1048 (aux_ne_zero_lem_1095 (ne_of_mem_of_not_mem ht hs)) A)
    · rw [aux_eq_lem_255, ← eq_of_poly_lem_128 hq]

theorem aux_eq_zero_lem_495 (A : M.Sub (Fin 0)) : aux_sym_6360 A = 0 :=
  le_antisymm ((aux_sym_4351.monotone le_top).trans (by simp [aux_eq_lem_930])) ENNReal.toReal_nonneg

theorem sum_le_lem_203 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    aux_sym_6360 A ≤ ∑ s ∈ T, aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) T.card)) := by
  obtain ⟨q, -, H⟩ := aux_sym_1986 (M := M) T
  simpa [aux_eq_zero_lem_495] using H 0 _ (zero_add _).symm A

theorem le_of_eventually_lem_5 [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ) : aux_sym_6360 A ≤ e * ρ := by
  have hi : {s | aux_sym_6360 (M := M) (A.map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (sum_le_lem_203 T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem aux_le_lem_3877 [Infinite K] {a : AuxStruct302 M} (h : a.AuxNs387) {ρ : ℝ}
    (aux_sym_398 : ∀ s e, aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ) (e : ℕ) : aux_sym_6360 (a.iSupProdDef e) ≤ e * ρ := by
  rw [i_sup_eq_lem_44]
  exact i_sup_le_lem_17 (aux_le_lem_8650 h e) fun x => le_of_eventually_lem_5 ((x.2.eventually_le_of_poly_lem e).mono
    fun s hs => (aux_sym_4351.monotone (hs _)).trans (aux_sym_398 s _))

theorem tendsto_nhds_of_finset_lem {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_nhds_lem_228 {a : AuxStruct302 M} (h : a.AuxNs387) {ρ C : ℝ}
    (aux_sym_398 : ∀ s e, aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ aux_sym_6360 (a e)) :
    Tendsto (fun s => aux_sym_6360 (M := M) (⨆ e, (a e).map (aux_sym_8762 (aux_sym_283 s) e))) cofinite (𝓝 ρ) := by
  have hV s := i_sup_le_lem_17 (M := M) (aux_lem_9123 h (aux_ne_zero_lem_515 s)).directed_le (aux_sym_398 s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - aux_sym_6360 (M := M) (⨆ e, (a e).map (aux_sym_8762 (aux_sym_283 s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (sum_le_lem_203 T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      aux_sym_4351.monotone (le_iSup (fun e => (a e).map (aux_sym_8762 (aux_sym_283 s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (tendsto_nhds_of_finset_lem (fun s => sub_nonneg.2 (hV s)) hT)

end AuxNs1519
end aux_sym_10033
end aux_sym_4249
