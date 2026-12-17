module

public import Proofs.Measure.MeasureZmodPrime143
public import Proofs.Measure.MeasureZmodPrime141
public import Proofs.Metric.ZmodPrimeDistEqZero
public import Proofs.Measure.MeasureIntegralZmodEq3
public import Proofs.Measure.MeasureZmodPrime102

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs81

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem eq_of_nnreal_lem_426 {p : ℕ} (hW : auxDef_5356) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : aux_sym_9833.aux_sym_23 p γ μ = γ μ := by
  unfold aux_sym_9833.aux_sym_23
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem lt_of_nnreal_lem_7 {p : ℕ} (hW : auxDef_5356) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : aux_sym_9833.aux_sym_23 p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold aux_sym_9833.aux_sym_23 at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem measure_ne_lem_2 : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem eq_of_prime_nnreal_lem {p : ℕ} [Fact p.Prime] (hW : auxDef_5356) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    aux_sym_9833.Cone.aux_decl_156 p n a b = integralNnrealFinsetDef n a b := by
  rcases hhi with rfl | hhi
  · simp [aux_sym_9833.Cone.aux_decl_156, integralNnrealFinsetDef]
  unfold aux_sym_9833.Cone.aux_decl_156 integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold aux_sym_4249.AuxNs4096.integralPrimeNnrealDef
  rw [integral_eq_of_prime_lem_2 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae measure_ne_lem_2] with μ hμ
    rw [eq_of_nnreal_lem_426 hW hhi (ha m) μ hμ, eq_of_nnreal_lem_426 hW hhi (hb m) μ hμ]
  · have h1 : aux_sym_9833.aux_sym_23 p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact lt_of_nnreal_lem_7 hW h1

theorem eq_of_prime_nnreal_lem_2 {p : ℕ} [Fact p.Prime] (hW : auxDef_5356) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    aux_sym_9833.Cone.aux_sym_127 p n a = integralNnrealFinsetDef_3 n a := by
  rcases hhi with rfl | hhi
  · simp [aux_sym_9833.Cone.aux_sym_127, integralNnrealFinsetDef_3]
  unfold aux_sym_9833.Cone.aux_sym_127 integralNnrealFinsetDef_3
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold aux_sym_4249.AuxNs4096.integralPrimeNnrealDef_3
  rw [integral_eq_of_prime_lem_2 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae measure_ne_lem_2] with μ hμ
    rw [eq_of_nnreal_lem_426 hW hhi (ha m) μ hμ]
  · exact lt_of_nnreal_lem_7 hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem of_nnreal_lem_27 (n : ℕ) (r : ℝ≥0) : AuxNs5949 n (auxDef_5939 n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact le_rfl
    · simp
  · unfold auxDef_5939; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold auxDef_5939; simp [show ¬ m < n by omega]

theorem nnreal_eq_lem_7 (n : ℕ) (t : ℝ≥0) : (t • auxDef_5939 n fun _ => (1 : ℝ≥0)) = auxDef_5939 n fun _ => t := by
  funext j μ
  simp only [auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem le_of_zmod_lem_52 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, AuxNs5949 sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (aux_sym_7039 : nnrealDef_121 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_step_41347 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs2909 fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
      zc v = σ' • (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538))
    (hzi : ∃ aux_sym_1143 : (w.core P).W'.M.F, AuxNs3134 aux_sym_1143 ∧
      zc OnePoint.infty = hi.toNNReal • (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ aux_sym_1143))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {aux_sym_924 : ℝ} (h_step_2853 : ∀ v ∈ insert OnePoint.infty N, aux_sym_2804 (zc v) ≤ aux_sym_924)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (h_step_50881 : 8 * √(sc.n : ℝ) * ((N.card + 1) * aux_sym_924) ≤ (P : ℕ)) :
    N.card * σ' * nnrealSumDef_5 sc.n st + hi * nnrealSumDef_20 e sc.n st - 2 * Fintype.card Pl ≤
      aux_sym_6129 (aux_sym_312 (P : ℕ) (insert OnePoint.infty N) zc s)
        (aux_sym_4518 Finset.univ (Sum.elim
          (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have h_step_11548 : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) h_step_41347
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_5248 : 0 ≤ hi := by linarith
  have h_step_21306 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_44547 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_step_5248
  have h_step_10904 : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have h_step_25377 : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans h_step_11548 (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have h_step_23314 : ∀ α, AuxNs2909 (E α) := fun α =>
    hE.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have h_step_36968 : ∀ π, AuxNs2909 (aux_sym_352 (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (h_step_43816 → ZMod ((P : ℕ) ^ sc.n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, aux_sym_6449.up, aux_sym_6449.lo]
  have aux_sym_3652 : AuxNs2909 fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (aux_lem_18682 (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
      zc v = aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538 := by
    intro v aux_sym_6589
    obtain ⟨aux_sym_538, ⟨I, hI⟩, aux_sym_6080⟩ := hz v aux_sym_6589
    refine ⟨σ' • aux_sym_538, ⟨I, AuxNs4126.of_nnreal_lem_478 hI σ'⟩, ?_⟩
    rw [aux_sym_6080, aux_sym_7451, aux_sym_4249.aux_sym_1256.aux_sym_670]
    congr 2
    funext x
    rcases x with π | i
    · exact (AuxStruct209.eq_of_zmod_nnreal_lem_53 (w.sys P h_step_7542) (hst _) (hst _) σ' (h_step_36968 π) v).symm
    · exact (aux_lem_17964 (w.sys P h_step_7542) (hst _) σ' (h_step_23314 _)).symm
  have h_step_1589 : ∃ aux_sym_1143 : (w.core P).W'.M.F, AuxNs3134 aux_sym_1143 ∧
      zc OnePoint.infty = aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ aux_sym_1143 := by
    obtain ⟨aux_sym_1143, ⟨I, hI⟩, aux_sym_6080⟩ := hzi
    refine ⟨hi.toNNReal • aux_sym_1143, ⟨I, AuxNs4126.of_nnreal_lem_478 hI _⟩, ?_⟩
    rw [aux_sym_6080, aux_sym_7451, aux_sym_4249.aux_sym_1256.aux_sym_670]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← aux_lem_17964 (w.sys P h_step_7542) (of_nnreal_lem_27 sc.n 1) _ (h_step_23314 _), nnreal_eq_lem_7]
    · simp only [Sum.elim_inr]
      rw [← aux_lem_17964 (w.sys P h_step_7542) (of_nnreal_lem_27 sc.n 1) _ (h_step_23314 _), nnreal_eq_lem_7]
  have h_step_7629 : 8 * √(sc.n : ℝ) * aux_sym_2804 (aux_sym_312 (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := ZmodPrimeNs6.sum_le_of_zmod_prime_lem_2 (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, aux_sym_2804 (zc v) ≤ (N.card + 1) * aux_sym_924 := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => aux_sym_2804 (zc v)) aux_sym_924 h_step_2853
      rw [Finset.card_insert_of_notMem h_step_45899, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans h_step_50881
  have key := AuxNs3042.finset_card_le_of_zmod_lem_4 (w.sys P h_step_7542) w.aux_sym_545 (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(aux_sym_7039 π m μ).1, (aux_sym_7039 π m μ).2.1⟩) (fun π m μ => (aux_sym_7039 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_step_21306]; simpa using h_step_11548)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_step_21306, h_step_44547]; exact hhi)
    (fun π m μ h => by rw [h_step_21306, h_step_44547]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_step_21306, h_step_44547]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) aux_sym_3652 N h_step_45899 hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_step_21306]; exact h_step_41347) (by rw [h_step_44547]; exact hp) zc
    hz' h_step_1589 s hs h_step_7629
  have hg : ∀ α, aux_decl_156 (P : ℕ) sc.n (st α) (st α) = integralNnrealFinsetDef sc.n (st α) (st α) :=
    fun α => eq_of_prime_nnreal_lem w.aux_sym_545 h_step_10904 (h_step_25377 α) (h_step_25377 α)
  have hm : ∀ α, aux_sym_9833.Cone.aux_sym_127 (P : ℕ) sc.n (st α) = integralNnrealFinsetDef_3 sc.n (st α) :=
    fun α => eq_of_prime_nnreal_lem_2 w.aux_sym_545 h_step_10904 (h_step_25377 α)
  have h_step_8739 : ∑ π, primeNnrealDef_5 (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, aux_decl_156 (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = nnrealSumDef_5 sc.n st := by
    unfold nnrealSumDef_5 primeNnrealDef_5
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, aux_sym_6449.up, aux_sym_6449.lo]
  have h_step_42243 : ∑ π, aux_sym_9833.Cone.aux_sym_127 (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, aux_sym_9833.Cone.aux_sym_127 (P : ℕ) sc.n (st (e (Sum.inr i))) = nnrealSumDef_20 e sc.n st := by
    unfold nnrealSumDef_20
    simp only [hm]
  beta_reduce at key
  rw [h_step_8739, h_step_42243, h_step_44547] at key
  exact key

end aux_sym_10207.AuxNs124.MeasureZmodNs81

