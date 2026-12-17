module
public import Proofs.Measure.MeasureZmodPrime178
import Proofs.Finset.NnrealFinsetCardEq5
import Proofs.Measure.MeasureMatrixRingHom5
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasurableMeasureIntegralEq46
import Proofs.Measure.MeasureFilterDistEq10
import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

private theorem aux_lem_13551 (hF : AuxNs2909 F) : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
    (∀ α x, Cone (S.aux_sym_1281 n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.aux_sym_1281 n (fun ω => F ω α)) x → Cone (S.aux_sym_1281 n (fun ω => F ω α')) x' →
      aux_sym_6129 x x' = 0 :=
  S.eq_zero_of_zmod_lem_25 (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem aux_lem_25377 (hF : AuxNs2909 F) (α : σ) : AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem dist_eq_lem_141 (x y : W.M.F) : dist x y ^ 2 = aux_sym_6129 x x + aux_sym_6129 y y - 2 * aux_sym_6129 x y := by
  simp only [aux_sym_6129, dist_self]
  ring

private def auxDef_363 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def zmodDef_48 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem aux_lem_20835 {E E' : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E E')) (α : σ) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem aux_lem_20846 (hF : AuxNs2909 F) {α γ : σ} (hαγ : α ≠ γ) :
    AuxNs2909 (aux_sym_352 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def aux_sym_3825 {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem aux_sym_2604 (x : W.M.F) : aux_sym_6129 x x = aux_sym_2804 x ^ 2 := by
  simp only [aux_sym_6129, dist_self]
  ring

private theorem log_eq_lem_102 : (measureEnnrealDef p).real Set.univ = Real.log p := by
  have h1 : (measureEnnrealDef p).real Set.univ = ((measureEnnrealDef p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have aux_sym_5417 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, AuxNs6342.measure_log_eq_lem, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal aux_sym_5417]

theorem aux_lem_11819 (hA : ∀ α, AuxNs5949 n (A α)) : AuxStruct273 (aux_decl_413 S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [aux_decl_413, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun α _ => (aux_sym_460 S (hA α)).eqv g _ (aux_lem_25377 hE α)
  · obtain ⟨ℒ, h_step_50765, hmem, hN, -⟩ := aux_lem_13551 S hE
    exact (hN _ (h_step_50765.aux_mem_lem_868 fun α _ => hmem α _ (aux_sym_6999 S (hA α)))).1

theorem aux_lem_11205 (hA : ∀ α, AuxNs5949 n (A α)) (hF : AuxNs2909 F) : aux_sym_34 F (aux_decl_413 S n A F) := by
  obtain ⟨ℒ, h_step_50765, hmem, hN, -⟩ := aux_lem_13551 S hF
  exact (hN _ (h_step_50765.aux_mem_lem_868 fun α _ => hmem α _ (aux_sym_6999 S (hA α)))).2

theorem aux_eq_lem_7198 (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α)) (hF : AuxNs2909 F) :
    aux_decl_413 S n (A + B) F = aux_decl_413 S n A F ⊞₂ aux_decl_413 S n B F := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := aux_lem_13551 S hF
  refine Eq.trans ?_ (h_step_50765.aux_sym_8544 (fun α _ => hmem α _ (aux_sym_6999 S (hA α))) fun α _ => hmem α _ (aux_sym_6999 S (hB α)))
  exact aux_eq_lem_11186 fun α _ => aux_eq_lem_14879 S (hA α) (hB α) (aux_lem_25377 hF α)

theorem eq_of_nnreal_lem_142 (hA : ∀ α, AuxNs5949 n (A α)) (t : ℝ≥0) (hF : AuxNs2909 F) :
    aux_decl_413 S n (t • A) F = t • aux_decl_413 S n A F := by
  simp only [aux_decl_413, aux_sym_670]
  exact aux_eq_lem_11186 fun α _ => aux_lem_17964 S (hA α) t (aux_lem_25377 hF α)

theorem sum_eq_lem_225 (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α)) (hF : AuxNs2909 F) :
    aux_sym_6129 (aux_decl_413 S n A F) (aux_decl_413 S n B F) = ∑ α, aux_decl_156 p n (A α) (B α) := by
  obtain ⟨ℒ, h_step_50765, hmem, -, h_step_6597⟩ := aux_lem_13551 S hF
  simp only [aux_decl_413]
  rw [h_step_50765.sum_eq_lem_423 (fun α _ => hmem α _ (aux_sym_6999 S (hA α))) fun α _ => hmem α _ (aux_sym_6999 S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => h_step_6597 α β _ _ (Ne.symm hβ) (aux_sym_6999 S (hA α)) (aux_sym_6999 S (hB β)))
    (by simp)]
  exact aux_eq_lem_13245 S (hA α) (hB α) (aux_lem_25377 hF α)

theorem dist_sum_eq_lem_10 (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α)) (hF : AuxNs2909 F) :
    dist (aux_decl_413 S n A F) (aux_decl_413 S n B F) ^ 2 = ∑ α, aux_sym_6029 p n (A α) (B α) := by
  rw [dist_eq_lem_141, sum_eq_lem_225 S hA hA hF, sum_eq_lem_225 S hB hB hF, sum_eq_lem_225 S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := aux_lem_25377 hF α
  rw [← dist_eq_lem_91 S (hA α) (hB α) hα, dist_eq_lem_141, aux_eq_lem_13245 S (hA α) (hA α) hα, aux_eq_lem_13245 S (hB α) (hB α) hα,
    aux_eq_lem_13245 S (hA α) (hB α) hα]

theorem eq_of_zmod_nnreal_lem_35 {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : aux_sym_1797 → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, AuxNs5949 n (A α)) (hF : AuxNs2909 F) :
    aux_decl_413 S n A F = aux_decl_413 S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      aux_decl_413 S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := aux_lem_13551 S hF
  have hu : ∀ α, zmodPrimeNnrealDef_6 S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (aux_sym_6999 S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [aux_decl_413]
  rw [huniv, h_step_50765.eq_of_finset_lem_148 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _), h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _)]
  rfl

theorem zmod_lem_109 (hA : ∀ α, AuxNs5949 n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ aux_decl_165 p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : AuxNs2909 F) :
    aux_decl_413 S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      aux_decl_413 S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : AuxNs2909 fun ω => aux_sym_3825 hαγ β c (F ω) := hF.comp (aux_lem_18682 _)
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := aux_lem_13551 S hF
  obtain ⟨ℒ', h_step_17456, h_step_25680, -, -⟩ := aux_lem_13551 S hF'
  have hγ' : (fun ω => aux_sym_3825 hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => aux_sym_3825 hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show aux_sym_4518 Finset.univ (fun j => zmodPrimeNnrealDef_6 S n (A j) fun ω => aux_sym_3825 hαγ β c (F ω) j) =
    aux_sym_4518 Finset.univ fun j => zmodPrimeNnrealDef_6 S n (A j) fun ω => F ω j
  rw [h_step_17456.finset_eq_lem_94 hαγ (fun j => h_step_25680 j _ (aux_sym_6999 S (hA j))), h_step_50765.finset_eq_lem_94 hαγ (fun j => hmem j _ (aux_sym_6999 S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact zmod_lem_72 S (hA α) (hA γ) i h β χ (aux_lem_20846 hF hαγ)
  · exact aux_eq_lem_11186 fun j hj => by
      rw [show (fun ω => aux_sym_3825 hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem aux_lem_3503 (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α))
    (h : ∀ α i, ∀ μ ∈ aux_decl_165 p, A α i μ ≤ B α i μ) : Le (aux_decl_413 S n A) (aux_decl_413 S n B) := by
  intro E E' h_step_266
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := aux_lem_13551 S (F := fun ω => auxDef_363 (E ω, E' ω))
    (h_step_266.comp (aux_lem_18682 auxDef_363))
  obtain ⟨ℒ', h_step_17456, h_step_25680, -, -⟩ := aux_lem_13551 S (F := fun ω => zmodDef_48 (E ω, E' ω))
    (h_step_266.comp (aux_lem_18682 zmodDef_48))
  refine (h_step_50765.aux_sym_8544 (s := Finset.univ) (u := fun α => zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => zmodPrimeNnrealDef_6 S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (aux_sym_6999 S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (aux_sym_6999 S (hB α)))).symm.trans (Eq.trans ?_ (h_step_17456.aux_sym_8544
    (u := fun α => zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α) (v := fun α => zmodPrimeNnrealDef_6 S n (B α) fun ω => E' ω α)
    (fun α _ => h_step_25680 (Sum.inl α) _ (aux_sym_6999 S (hA α))) (fun α _ => h_step_25680 (Sum.inr α) _ (aux_sym_6999 S (hB α)))))
  exact aux_eq_lem_11186 fun α _ => aux_sym_3613 S (hA α) (hB α) (h α) _ _ (aux_lem_20835 h_step_266 α)

theorem of_nnreal_lem_357 (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ ϱ) :
    Le (aux_decl_413 S n A) fun F => ϱ • aux_sym_9505 W F := by
  intro E E' h_step_266
  have h_step_42058 : AuxNs2909 E' := by
    have := h_step_266.comp (aux_lem_30302 (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have h_step_39879 : aux_sym_9505 W E' = aux_sym_4518 Finset.univ fun α => aux_sym_9505 W fun ω => E' ω α :=
    eq_of_finset_lem_384 (e := fun α ω => E' ω α) h_step_42058 Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := aux_lem_13551 S (F := fun ω => auxDef_363 (E ω, E' ω))
    (h_step_266.comp (aux_lem_18682 auxDef_363))
  obtain ⟨ℒ', h_step_17456, h_step_25680, -, -⟩ := aux_lem_13551 S (F := fun ω => zmodDef_48 (E ω, E' ω))
    (h_step_266.comp (aux_lem_18682 zmodDef_48))
  show aux_decl_413 S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • aux_sym_9505 W E' = aux_decl_413 S n A E ⊞₂ ϱ • aux_sym_9505 W E'
  rw [h_step_39879, aux_sym_670]
  refine (h_step_50765.aux_sym_8544 (s := Finset.univ) (u := fun α => zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • aux_sym_9505 W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (aux_sym_6999 S (hA α)))
    (fun α _ => h_step_50765.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (h_step_17456.aux_sym_8544 (u := fun α => zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • aux_sym_9505 W fun ω => E' ω α) (fun α _ => h_step_25680 (Sum.inl α) _ (aux_sym_6999 S (hA α)))
    (fun α _ => h_step_17456.smul ϱ _ (h_step_25680 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact aux_eq_lem_11186 fun α _ => of_nnreal_lem_111 S (hA α) (h α) _ _ (aux_lem_20835 h_step_266 α)

theorem dist_le_of_zmod_nnreal_lem_27 (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : aux_sym_1797 → σ → ZMod (p ^ n)} (h₁ : AuxNs2909 F₁) (h₂ : AuxNs2909 F₂) :
    dist (aux_decl_413 S n A F₁) (aux_decl_413 S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using AuxNs462 (aux_lem_11819 S hA).eqv (aux_sym_85.1 (of_nnreal_lem_357 S hA h)) h₁ h₂

theorem log_card_le_of_nnreal_lem_3 (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ aux_decl_165 p, A α 0 μ ≤ ϱ) (hF : AuxNs2909 F) :
    aux_sym_2804 (aux_decl_413 S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := log_eq_lem_102 (p := p)
  have aux_sym_5417 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (aux_sym_9833.aux_sym_23 p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [aux_sym_9833.aux_sym_23, Set.indicator, hμ]
  have hg : ∀ α, aux_decl_156 p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (A α i)) (aux_sym_9833.aux_sym_23 p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂measureEnnrealDef p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (aux_sym_9833.aux_sym_23 p (A α i) μ)
      dsimp only
      nlinarith
    calc aux_decl_156 p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : aux_sym_2804 (aux_decl_413 S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← aux_sym_2604, sum_eq_lem_225 S hA hA hF]
    calc ∑ α, aux_decl_156 p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc aux_sym_2804 (aux_decl_413 S n A F) = √(aux_sym_2804 (aux_decl_413 S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end aux_sym_9833.Cone
