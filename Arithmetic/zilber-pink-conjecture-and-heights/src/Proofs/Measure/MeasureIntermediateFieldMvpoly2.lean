module
public import Proofs.Measure.MeasureNumberFieldKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

namespace MeasureIntermediateFieldNs3

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev auxDef_7016 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) : (Fin g → ℂ) → ℂ :=
  mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev mvpolyMatrixRingHomDef_9 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem eq_of_mvpoly_complex_lem_47 (P Q : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    auxDef_7016 i τ (P * Q) z = auxDef_7016 i τ P z * auxDef_7016 i τ Q z := by
  simp [auxDef_7016, mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_mul]

theorem eq_of_mvpoly_complex_lem_23 (P Q : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    auxDef_7016 i τ (P + Q) z = auxDef_7016 i τ P z + auxDef_7016 i τ Q z := by
  simp [auxDef_7016, mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_add]

theorem eq_zero_of_mvpoly_complex_lem_7 (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ)
    {P : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    auxDef_7016 i τ P z = 0 := by
  have hP : P ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← show RingHom.ker ρ = mvpolyMatrixIdealDef_10 L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [auxDef_7016, mvpolyMatrixRingHomDef_3, Equiv.refl_apply, one_mul]
  rw [show (fun c => aux_sym_3667 M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => aux_sym_3667 M τ z c) from rfl, ← h2]
  simpa using h1

theorem complex_deriv_of_mvpoly_lem_21
    (hθ : ∀ c, Differentiable ℂ fun z => aux_sym_3667 M τ z c)
    (P : MvPolynomial (aux_sym_10374 g M) L) : Differentiable ℂ (auxDef_7016 i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : auxDef_7016 i τ (MvPolynomial.C a : MvPolynomial (aux_sym_10374 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [mvpolyMatrixRingHomDef_3]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : auxDef_7016 i τ (p + q) = fun z => auxDef_7016 i τ p z + auxDef_7016 i τ q z :=
      funext fun z => eq_of_mvpoly_complex_lem_23 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : auxDef_7016 i τ (p * MvPolynomial.X c) =
        fun z => auxDef_7016 i τ p z * aux_sym_3667 M τ z c := by
      funext z
      rw [eq_of_mvpoly_complex_lem_47]
      simp [auxDef_7016, mvpolyMatrixRingHomDef_3]
    rw [this]
    exact hp.mul (hθ c)

theorem aux_lem_5079 {hM : 0 < M} (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure AuxNs1802 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) : Prop where
  cone : mvpolyMatrixRingHomDef_8 L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => aux_sym_3667 M τ z c
  fld_2177 : ∀ Q, Q ∉ mvpolyMatrixIdealDef_10 L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) Q ≠ 0

def measureComplexFilterDef (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, h_step_51736, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 h_step_51736,
      Set.inter_subset_inter hs ht⟩

theorem eventually_nhds_of_complex_lem_8 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in measureComplexFilterDef g, p z) :
    ∀ᶠ z in measureComplexFilterDef g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem of_complex_eventually_lem_4 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in measureComplexFilterDef g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem eventually_ne_zero_of_mvpoly_lem_2 (hS : AuxNs1802 i τ ρ)
    {Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in measureComplexFilterDef g, auxDef_7016 i τ Q z ≠ 0 := by
  have hrel : Q ∉ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← show RingHom.ker ρ = mvpolyMatrixIdealDef_10 L i τ M from hS.cone]
    exact hQ
  have hae := hS.fld_2177 Q hrel
  have heq : ∀ z, auxDef_7016 i τ Q z =
      MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) Q := fun z => by
    simp [auxDef_7016, mvpolyMatrixRingHomDef_3]
  refine ⟨{z | auxDef_7016 i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (complex_deriv_of_mvpoly_lem_21 hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem eventually_ne_zero_of_mvpoly_lem (hS : AuxNs1802 i τ ρ) {k : F}
    {P Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in measureComplexFilterDef g, auxDef_7016 i τ Q z ≠ 0 ∧
      mvpolyMatrixRingHomDef_9 i τ ρ k z = auxDef_7016 i τ P z / auxDef_7016 i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, mvpolyMatrixRingHomDef_9 i τ ρ k z =
      auxDef_7016 i τ hex.choose.1 z / auxDef_7016 i τ hex.choose.2 z := by
    intro z
    simp only [mvpolyMatrixRingHomDef_9, mvpolyMatrixRingHomDef_22]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, auxDef_7016 i τ hex.choose.1 z * auxDef_7016 i τ Q z =
      auxDef_7016 i τ P z * auxDef_7016 i τ hex.choose.2 z := by
    intro z
    have h0 := eq_zero_of_mvpoly_complex_lem_7 hS.cone hρ z
    rw [← eq_of_mvpoly_complex_lem_47, ← eq_of_mvpoly_complex_lem_47]
    rw [← sub_eq_zero]
    simpa [auxDef_7016, mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_sub] using h0
  filter_upwards [eventually_ne_zero_of_mvpoly_lem_2 hS hQ, eventually_ne_zero_of_mvpoly_lem_2 hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev matrixRingHomComplexDef_15 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : (Fin g → ℂ) → ℂ :=
  mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem eq_of_mvpoly_complex_lem_35 (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    auxDef_7016 i τ (-P) z = -auxDef_7016 i τ P z := by
  simp [auxDef_7016, mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_neg]

theorem mvpoly_eq_of_complex_lem_5 (l : L) (z : Fin g → ℂ) :
    auxDef_7016 i τ (MvPolynomial.C l : MvPolynomial (aux_sym_10374 g M) L) z = i l := by
  simp [auxDef_7016, mvpolyMatrixRingHomDef_3]

theorem eventually_eq_lem_6 (hS : AuxNs1802 i τ ρ) (a b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (a + b) z = matrixRingHomComplexDef_15 i τ a z + matrixRingHomComplexDef_15 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := aux_lem_5079 a
  obtain ⟨P', Q', hQ', hb⟩ := aux_lem_5079 b
  have h_step_2166 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [eventually_ne_zero_of_mvpoly_lem hS hQ ha, eventually_ne_zero_of_mvpoly_lem hS hQ' hb,
    eventually_ne_zero_of_mvpoly_lem hS h_step_2166 hab] with z h1 h2 h3
  change mvpolyMatrixRingHomDef_9 i τ ρ _ z = mvpolyMatrixRingHomDef_9 i τ ρ _ z + mvpolyMatrixRingHomDef_9 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, eq_of_mvpoly_complex_lem_23, eq_of_mvpoly_complex_lem_47, eq_of_mvpoly_complex_lem_47, eq_of_mvpoly_complex_lem_47]
  have := h1.1
  have := h2.1
  field_simp

theorem eventually_eq_lem_32 (hS : AuxNs1802 i τ ρ) (a b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (a * b) z = matrixRingHomComplexDef_15 i τ a z * matrixRingHomComplexDef_15 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := aux_lem_5079 a
  obtain ⟨P', Q', hQ', hb⟩ := aux_lem_5079 b
  have h_step_2166 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [eventually_ne_zero_of_mvpoly_lem hS hQ ha, eventually_ne_zero_of_mvpoly_lem hS hQ' hb,
    eventually_ne_zero_of_mvpoly_lem hS h_step_2166 hab] with z h1 h2 h3
  change mvpolyMatrixRingHomDef_9 i τ ρ _ z = mvpolyMatrixRingHomDef_9 i τ ρ _ z * mvpolyMatrixRingHomDef_9 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, eq_of_mvpoly_complex_lem_47, eq_of_mvpoly_complex_lem_47, mul_div_mul_comm]

theorem eventually_eq_lem_20 (hS : AuxNs1802 i τ ρ) (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (-a) z = -matrixRingHomComplexDef_15 i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := aux_lem_5079 a
  have hna : ((-a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [eventually_ne_zero_of_mvpoly_lem hS hQ ha, eventually_ne_zero_of_mvpoly_lem hS hQ hna] with z h1 h2
  change mvpolyMatrixRingHomDef_9 i τ ρ _ z = -mvpolyMatrixRingHomDef_9 i τ ρ _ z
  rw [h1.2, h2.2, eq_of_mvpoly_complex_lem_35, neg_div]

theorem eventually_eq_lem_27 (hS : AuxNs1802 i τ ρ) (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ a⁻¹ z = (matrixRingHomComplexDef_15 i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := aux_lem_5079 a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : intermediateFieldMvpolyAlgHomDef_5    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have h_step_42554 : ρ (1 : MvPolynomial (aux_sym_10374 g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [eventually_ne_zero_of_mvpoly_lem       hS h_step_42554 ha', eventually_ne_zero_of_mvpoly_lem hS h_step_42554 hia] with z h1 h2
    change mvpolyMatrixRingHomDef_9 i τ ρ _ z =    (mvpolyMatrixRingHomDef_9 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [auxDef_7016, mvpolyMatrixRingHomDef_3]
  · have hia : ((a⁻¹ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [eventually_ne_zero_of_mvpoly_lem hS hQ ha, eventually_ne_zero_of_mvpoly_lem hS hP hia] with z h1 h2
    change mvpolyMatrixRingHomDef_9 i τ ρ _ z = (mvpolyMatrixRingHomDef_9 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem alg_hom_eventually_eq_lem_4 (hS : AuxNs1802 i τ ρ) (l : L) :
    ∀ᶠ z in measureComplexFilterDef g,
      matrixRingHomComplexDef_15 i τ (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) l) z = i l := by
  have h_step_42554 : ρ (1 : MvPolynomial (aux_sym_10374 g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) l : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [eventually_ne_zero_of_mvpoly_lem hS h_step_42554 hl] with z h1
  change mvpolyMatrixRingHomDef_9 i τ ρ _ z = _
  rw [h1.2, mvpoly_eq_of_complex_lem_5]
  simp [auxDef_7016, mvpolyMatrixRingHomDef_3]

theorem eventually_ne_zero_lem_2 (hS : AuxNs1802 i τ ρ) {a : intermediateFieldMvpolyAlgHomDef_5 hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := aux_lem_5079 a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [eventually_ne_zero_of_mvpoly_lem hS hQ hPQ, eventually_ne_zero_of_mvpoly_lem_2 hS hP] with z h1 h2
  change mvpolyMatrixRingHomDef_9 i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem complex_deriv_lem_160 (hS : AuxNs1802 i τ ρ) (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, DifferentiableAt ℂ (matrixRingHomComplexDef_15 i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := aux_lem_5079 a
  filter_upwards [eventually_nhds_of_complex_lem_8 (eventually_ne_zero_of_mvpoly_lem hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => auxDef_7016 i τ P w * (auxDef_7016 i τ Q w)⁻¹) z :=
    ((complex_deriv_of_mvpoly_lem_21 hS.differentiable P) z).mul
      (((complex_deriv_of_mvpoly_lem_21 hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change mvpolyMatrixRingHomDef_9 i τ ρ _ w = auxDef_7016 i τ P w * (auxDef_7016 i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem eventually_sum_eq_of_finset_lem_4 (hS : AuxNs1802 i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, matrixRingHomComplexDef_15 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, eventually_eq_lem_6 hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem eventually_prod_eq_of_finset_lem (hS : AuxNs1802 i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, matrixRingHomComplexDef_15 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, eventually_eq_lem_32 hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem eventually_eq_lem_8 (hS : AuxNs1802 i τ ρ) (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (n : ℕ) :
    ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ (a ^ n) z = matrixRingHomComplexDef_15 i τ a z ^ n := by
  filter_upwards [eventually_prod_eq_of_finset_lem hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem matrix_det_eq_lem_49 (hS : AuxNs1802 i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :
    ∀ᶠ z in measureComplexFilterDef g,
      matrixRingHomComplexDef_15 i τ A.det z = (Matrix.of fun j k => matrixRingHomComplexDef_15 i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in measureComplexFilterDef g, ∀ σ : Equiv.Perm (Fin n),
      matrixRingHomComplexDef_15 i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, matrixRingHomComplexDef_15 i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [eventually_prod_eq_of_finset_lem hS Finset.univ (fun j => A (σ j) j),
      eventually_eq_lem_20 hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, eventually_sum_eq_of_finset_lem_4 hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end MeasureIntermediateFieldNs3

end aux_sym_5167.aux_sym_6953
