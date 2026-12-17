import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Derivation.DerivationMvpolyMatrixEq29
import Proofs.Derivation.DerivationMvpolyPolyEq7
import Proofs.Matrix.MatrixDetLinearMapEq2
import Proofs.Topology.ComplexFilterDistLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs1702

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem aux_lem_21243 : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem aux_sym_1414 : IsOpen aux_sym_1422.AuxNs14 := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem of_complex_lem_619 {O : Set ℂ} (h : IsOpen O) (aux_sym_8036 : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume aux_sym_8036).ne' (hc.measure_zero MeasureTheory.volume)

theorem mem_of_complex_lem_6 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) : aux_sym_1422.aux_sym_1354 g z ∈ aux_sym_1422.AuxNs14 := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show aux_sym_1422.aux_sym_1354 g (τ : ℂ) ∈ aux_sym_1422.AuxNs14
  rw [aux_sym_1422.I.complex_eq_lem_405]
  exact (g • τ).2

theorem of_complex_lem_307 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) :
    aux_sym_1422.aux_sym_1354 (g * h) z = aux_sym_1422.aux_sym_1354 g (aux_sym_1422.aux_sym_1354 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show aux_sym_1422.aux_sym_1354 (g * h) (τ : ℂ) = aux_sym_1422.aux_sym_1354 g (aux_sym_1422.aux_sym_1354 h (τ : ℂ))
  rw [aux_sym_1422.I.complex_eq_lem_405, aux_sym_1422.I.complex_eq_lem_405, aux_sym_1422.I.complex_eq_lem_405, mul_smul]

theorem eq_of_complex_lem_213 (z : ℂ) : aux_sym_1422.aux_sym_1354 1 z = z := by
  simp [aux_sym_1422.aux_sym_1354]

theorem eq_of_complex_lem_737 (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ aux_sym_1422.AuxNs14) : aux_sym_1422.aux_sym_1354 h (aux_sym_1422.aux_sym_1354 h⁻¹ w) = w := by
  rw [← of_complex_lem_307 _ _ hw, mul_inv_cancel, eq_of_complex_lem_213]

theorem continuous_lem_196 (g : SL(2, ℤ)) : ContinuousOn (aux_sym_1422.aux_sym_1354 g) aux_sym_1422.AuxNs14 := by
  unfold aux_sym_1422.aux_sym_1354
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact complex_ne_zero_lem_59 g hz

theorem continuous_lem_221 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) aux_sym_1422.AuxNs14 := by
  have hee : Continuous aux_sym_1422.aux_sym_2758 := by
    unfold aux_sym_1422.aux_sym_2758
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (aux_sym_1422.aux_sym_2758 u)) aux_sym_1422.AuxNs14 :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => aux_sym_1422.P.AuxNs1651.complex_dist_mem_lem_9 hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (aux_sym_1422.aux_sym_2758 u)) aux_sym_1422.AuxNs14
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem continuous_lem_213 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : aux_sym_1422.AuxStruct203 n) (i : Fin n) :
    ContinuousOn (fun u => aux_sym_1422.I.complexDef_44 γ P u i) aux_sym_1422.AuxNs14 := by
  show ContinuousOn (fun u => aux_sym_1422.aux_sym_1354 (γ i) (P.β u i)) aux_sym_1422.AuxNs14
  exact (continuous_lem_196 (γ i)).comp (continuous_lem_221 P i)
    (fun u hu => aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu i)

theorem aux_lt_lem_927 (hJ1 : aux_sym_1422.P.aux_sym_6704) (h_step_44956 : aux_sym_1422.P.aux_decl_800) (h_step_52498 : aux_sym_1422.I.complexDef_636) (h2 : aux_sym_1422.I.aux_sym_10340)
    {n : ℕ} (X : aux_sym_1422.I.AuxStruct10 n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : aux_sym_1422.AuxStruct203 n) (m : ℤ), aux_sym_1422.Over P X.C ∧
      aux_sym_1422.I.aux_sym_8606 X.α0 (aux_sym_1422.I.complexDef_44 γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.fld_2799 hi
  obtain ⟨Y, B, h_step_19817, h_step_1525, h_step_33649, -⟩ := h_step_44956 n X.C i hiS
  let U : Set ℂ := aux_sym_1422.AuxNs14 ∩ aux_sym_1422.aux_sym_1354 h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (continuous_lem_196 h⁻¹).isOpen_inter_preimage aux_sym_1414
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ aux_sym_1422.AuxNs14 := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : aux_sym_1422.aux_sym_1354 h t ∈ U := by
    refine ⟨mem_of_complex_lem_6 h ht, ?_⟩
    show Y < (aux_sym_1422.aux_sym_1354 h⁻¹ (aux_sym_1422.aux_sym_1354 h t)).im
    rw [← of_complex_lem_307 _ _ ht, inv_mul_cancel, eq_of_complex_lem_213]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have aux_sym_446 := h2 n X i hiS (mem_of_complex_lem_6 h ht)
  obtain ⟨z, h_step_25586, hz⟩ := mem_closure_iff.1 aux_sym_446 U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨h_step_89, h_step_52160⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨h_step_11246, h_step_9322, h_step_54263, rfl⟩ := h_step_89
  let O : Set ℂ := aux_sym_1422.AuxNs14 ∩ (fun v => aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v i) ⁻¹' U
  have hOo : IsOpen O := (continuous_lem_213 h_step_11246 h_step_9322 i).isOpen_inter_preimage aux_sym_1414 hUo
  have h_step_20183 : ¬ O.Countable := of_complex_lem_619 hOo ⟨u0, hu0, h_step_25586⟩
  have h_step_31253 : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ aux_sym_1422.AuxNs14,
        aux_sym_1422.I.complexDef_44 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v := by
    intro v aux_sym_6589
    have h_step_738 : v ∈ aux_sym_1422.AuxNs14 := aux_sym_6589.1
    have ha : ∀ k, aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v k ∈ aux_sym_1422.AuxNs14 :=
      fun k => mem_of_complex_lem_6 _ (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 h_step_9322 h_step_738 k)
    let z' : Fin n → ℂ :=
      Function.update (aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v) i (aux_sym_1422.aux_sym_1354 h⁻¹ (aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v i))
    have hz' : ∀ k, z' k ∈ aux_sym_1422.AuxNs14 := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact mem_of_complex_lem_6 _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have h_step_14654 : aux_sym_1422.aux_sym_3524 z' = aux_sym_1422.aux_sym_3524 (h_step_9322.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [aux_sym_1422.aux_sym_3524, z', Function.update_self]
        rw [aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 _ (ha i)]
        exact aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 _ (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 h_step_9322 h_step_738 i)
      · simp only [aux_sym_1422.aux_sym_3524, z', Function.update_of_ne hk]
        exact aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 _ (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 h_step_9322 h_step_738 k)
    have hzV : aux_sym_1422.aux_sym_3524 z' ∈ X.C.V := by
      rw [h_step_14654]
      exact h_step_54263.1 v h_step_738
    have h_step_8591 : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact aux_sym_6589.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := h_step_33649 z' hz' hzV h_step_8591
    have h_step_39305 : u' ∈ aux_sym_1422.AuxNs14 := aux_sym_1422.aux_subset_lem_185 hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', h_step_39305, ?_⟩
    funext k
    have e1 : z' k = aux_sym_1422.aux_sym_1354 (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show aux_sym_1422.aux_sym_1354 (Function.update γ' i (h * γ' i) i) (β.β u' i) = aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v i
      rw [Function.update_self, of_complex_lem_307 _ _ (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 β h_step_39305 i), ← e1,
        eq_of_complex_lem_737 h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show aux_sym_1422.aux_sym_1354 (Function.update γ' i (h * γ' i) k) (β.β u' k) = aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := aux_lem_21243
  have : Countable B := h_step_19817.countable.to_subtype
  obtain ⟨x0, -⟩ := h_step_31253 u0 ⟨hu0, h_step_25586⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ aux_sym_1422.AuxNs14,
      aux_sym_1422.I.complexDef_44 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322 v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if aux_sym_6589 : ∃ x, spec v x then Classical.choose aux_sym_6589 else Classical.arbitrary _
  have h_step_46044 : ∀ v ∈ O, spec v (pick v) := by
    intro v aux_sym_6589
    have hex : ∃ x, spec v x := h_step_31253 v aux_sym_6589
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    aux_sym_1422.I.complexDef_44 (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, aux_sym_1422.I.auxDef_9398 X.C (A x) := fun x => ⟨_, x.2.1, (h_step_1525 x.2.1 x.2.2).1, rfl⟩
  have h_step_40890 := h_step_52498 n X.C X.α0 (aux_sym_1422.I.complexDef_44 h_step_11246 h_step_9322) ⟨i, hiS⟩ ⟨h_step_11246, h_step_9322, h_step_54263, rfl⟩ h_step_52160
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v aux_sym_6589 => aux_sym_6589.1)
    (fun v aux_sym_6589 _ => (h_step_46044 v aux_sym_6589).2)
  obtain ⟨v, h_step_43541, h_step_32341⟩ : ∃ v ∈ O, aux_sym_1422.I.aux_sym_8606 X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply h_step_20183
    refine Set.Countable.mono ?_ h_step_40890
    intro v aux_sym_6589
    exact ⟨aux_sym_6589, Or.inr (hcon v aux_sym_6589)⟩
  obtain ⟨hT, -⟩ := h_step_46044 v h_step_43541
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (h_step_1525 _ (pick v).2.2).1, h_step_32341, (h_step_1525 _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end aux_sym_1422.I.AuxNs1702

namespace aux_sym_1422.I

open scoped MatrixGroups

theorem aux_lem_5767 (hJ1 : aux_sym_1422.P.aux_sym_6704) (h_step_44956 : aux_sym_1422.P.aux_decl_800) (h_step_52498 : aux_sym_1422.I.complexDef_636) (h2 : aux_sym_1422.I.aux_sym_10340) :
    aux_sym_1422.I.auxDef_13372 := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, h_step_18509, hg, he, hγ⟩ := AuxNs1702.aux_lt_lem_927 hJ1 h_step_44956 h_step_52498 h2 X i hi 1
    refine ⟨γ, P, h_step_18509, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [aux_sym_1422.I.finsetDef_92]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [aux_sym_1422.I.aux_sym_273]
  · obtain ⟨γ, P, m, h_step_18509, hg, he, hγ⟩ :=
      AuxNs1702.aux_lt_lem_927 hJ1 h_step_44956 h_step_52498 h2 X i hi ModularGroup.S
    refine ⟨γ, P, h_step_18509, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [aux_sym_1422.I.finsetDef_92]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [aux_sym_1422.I.aux_sym_273, Matrix.mul_apply, Fin.sum_univ_two]

theorem aux_lem_30379 (h_step_37123 : aux_sym_1422.I.auxDef_13372) : aux_sym_1422.I.auxDef_12022 :=
  aux_sym_1422.I.aux_lem_21721 aux_sym_1422.I.aux_lem_5618 aux_sym_1422.I.aux_lem_16478 h_step_37123

end aux_sym_1422.I
