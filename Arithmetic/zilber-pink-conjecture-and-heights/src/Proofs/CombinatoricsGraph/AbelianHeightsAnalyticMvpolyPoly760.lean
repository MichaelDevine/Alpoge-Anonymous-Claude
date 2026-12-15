module
public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

namespace CombinatoricsGraphAnalyticNs4

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev mvpolyPolyDef_760 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : (Fin g → ℂ) → ℂ :=
  mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev mvpolyPolyDef_244 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_82 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_760 i τ (P * Q) z = mvpolyPolyDef_760 i τ P z * mvpolyPolyDef_760 i τ Q z := by
  simp [mvpolyPolyDef_760, mvpolyPolyDef_88, MvPolynomial.eval₂_mul]

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_46 (P Q : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_760 i τ (P + Q) z = mvpolyPolyDef_760 i τ P z + mvpolyPolyDef_760 i τ Q z := by
  simp [mvpolyPolyDef_760, mvpolyPolyDef_88, MvPolynomial.eval₂_add]

theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem_6 (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ)
    {P : MvPolynomial (CoreArithmeticNs3768 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvpolyPolyDef_760 i τ P z = 0 := by
  have hP : P ∈ mvpolyPolyIdealDef_176 L i τ M := by
    rw [← show RingHom.ker ρ = mvpolyPolyIdealDef_176 L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => matrixDef_362 M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [mvpolyPolyDef_760, mvpolyPolyDef_88, Equiv.refl_apply, one_mul]
  rw [show (fun c => matrixDef_362 M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => matrixDef_362 M τ z c) from rfl, ← h2]
  simpa using h1

theorem diff_prop_of_mvpoly_poly_lem_6
    (hθ : ∀ c, Differentiable ℂ fun z => matrixDef_362 M τ z c)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : Differentiable ℂ (mvpolyPolyDef_760 i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyPolyDef_760 i τ (MvPolynomial.C a : MvPolynomial (CoreArithmeticNs3768 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [mvpolyPolyDef_88]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvpolyPolyDef_760 i τ (p + q) = fun z => mvpolyPolyDef_760 i τ p z + mvpolyPolyDef_760 i τ q z :=
      funext fun z => combinatorics_graph_eq_of_mvpoly_poly_lem_46 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvpolyPolyDef_760 i τ (p * MvPolynomial.X c) =
        fun z => mvpolyPolyDef_760 i τ p z * matrixDef_362 M τ z c := by
      funext z
      rw [combinatorics_graph_eq_of_mvpoly_poly_lem_82]
      simp [mvpolyPolyDef_760, mvpolyPolyDef_88]
    rw [this]
    exact hp.mul (hθ c)

theorem mvpoly_poly_ne_zero_lem_52 {hM : 0 < M} (k : mvpolyPolyDef_804 hM ρ) :
    ∃ P Q : MvPolynomial (CoreArithmeticNs3768 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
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

structure MatrixLinearNs708 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) : Prop where
  cone : IsMvpolyPolyPropPred40 L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => matrixDef_362 M τ z c
  prop_fld_1718 : ∀ Q, Q ∉ mvpolyPolyIdealDef_176 L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) Q ≠ 0

def combinatoricsGraphDef_524 (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, h_deriv_hyp_28, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 h_deriv_hyp_28,
      Set.inter_subset_inter hs ht⟩

theorem combinatorics_graph_eventually_lem_38 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in combinatoricsGraphDef_524 g, p z) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem combinatorics_graph_prop_lem_462 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in combinatoricsGraphDef_524 g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem combinatorics_graph_eventually_of_mvpoly_poly_lem_2 (hS : MatrixLinearNs708 i τ ρ)
    {Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, mvpolyPolyDef_760 i τ Q z ≠ 0 := by
  have hrel : Q ∉ mvpolyPolyIdealDef_176 L i τ M := by
    rw [← show RingHom.ker ρ = mvpolyPolyIdealDef_176 L i τ M from hS.cone]
    exact hQ
  have hae := hS.prop_fld_1718 Q hrel
  have heq : ∀ z, mvpolyPolyDef_760 i τ Q z =
      MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) Q := fun z => by
    simp [mvpolyPolyDef_760, mvpolyPolyDef_88]
  refine ⟨{z | mvpolyPolyDef_760 i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (diff_prop_of_mvpoly_poly_lem_6 hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem combinatorics_graph_eventually_of_mvpoly_poly_lem (hS : MatrixLinearNs708 i τ ρ) {k : F}
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, mvpolyPolyDef_760 i τ Q z ≠ 0 ∧
      mvpolyPolyDef_244 i τ ρ k z = mvpolyPolyDef_760 i τ P z / mvpolyPolyDef_760 i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, mvpolyPolyDef_244 i τ ρ k z =
      mvpolyPolyDef_760 i τ hex.choose.1 z / mvpolyPolyDef_760 i τ hex.choose.2 z := by
    intro z
    simp only [mvpolyPolyDef_244, mvpolyPolyDef_1036]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, mvpolyPolyDef_760 i τ hex.choose.1 z * mvpolyPolyDef_760 i τ Q z =
      mvpolyPolyDef_760 i τ P z * mvpolyPolyDef_760 i τ hex.choose.2 z := by
    intro z
    have h0 := combinatorics_graph_eq_zero_of_mvpoly_poly_lem_6 hS.cone hρ z
    rw [← combinatorics_graph_eq_of_mvpoly_poly_lem_82, ← combinatorics_graph_eq_of_mvpoly_poly_lem_82]
    rw [← sub_eq_zero]
    simpa [mvpolyPolyDef_760, mvpolyPolyDef_88, MvPolynomial.eval₂_sub] using h0
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem_2 hS hQ, combinatorics_graph_eventually_of_mvpoly_poly_lem_2 hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev matrixDef_862 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : mvpolyPolyDef_804 hM ρ) : (Fin g → ℂ) → ℂ :=
  mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_62 (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_760 i τ (-P) z = -mvpolyPolyDef_760 i τ P z := by
  simp [mvpolyPolyDef_760, mvpolyPolyDef_88, MvPolynomial.eval₂_neg]

theorem mvpoly_poly_eq_lem_772 (l : L) (z : Fin g → ℂ) :
    mvpolyPolyDef_760 i τ (MvPolynomial.C l : MvPolynomial (CoreArithmeticNs3768 g M) L) z = i l := by
  simp [mvpolyPolyDef_760, mvpolyPolyDef_88]

theorem combinatorics_graph_eventually_lem_2 (hS : MatrixLinearNs708 i τ ρ) (a b : mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (a + b) z = matrixDef_862 i τ a z + matrixDef_862 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := mvpoly_poly_ne_zero_lem_52 a
  obtain ⟨P', Q', hQ', hb⟩ := mvpoly_poly_ne_zero_lem_52 b
  have h_step_hyp_2524 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : mvpolyPolyDef_804 hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ ha, combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ' hb,
    combinatorics_graph_eventually_of_mvpoly_poly_lem hS h_step_hyp_2524 hab] with z h1 h2 h3
  change mvpolyPolyDef_244 i τ ρ _ z = mvpolyPolyDef_244 i τ ρ _ z + mvpolyPolyDef_244 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, combinatorics_graph_eq_of_mvpoly_poly_lem_46, combinatorics_graph_eq_of_mvpoly_poly_lem_82, combinatorics_graph_eq_of_mvpoly_poly_lem_82, combinatorics_graph_eq_of_mvpoly_poly_lem_82]
  have := h1.1
  have := h2.1
  field_simp

theorem combinatorics_graph_eventually_lem_18 (hS : MatrixLinearNs708 i τ ρ) (a b : mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (a * b) z = matrixDef_862 i τ a z * matrixDef_862 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := mvpoly_poly_ne_zero_lem_52 a
  obtain ⟨P', Q', hQ', hb⟩ := mvpoly_poly_ne_zero_lem_52 b
  have h_step_hyp_2524 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : mvpolyPolyDef_804 hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ ha, combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ' hb,
    combinatorics_graph_eventually_of_mvpoly_poly_lem hS h_step_hyp_2524 hab] with z h1 h2 h3
  change mvpolyPolyDef_244 i τ ρ _ z = mvpolyPolyDef_244 i τ ρ _ z * mvpolyPolyDef_244 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, combinatorics_graph_eq_of_mvpoly_poly_lem_82, combinatorics_graph_eq_of_mvpoly_poly_lem_82, mul_div_mul_comm]

theorem combinatorics_graph_eventually_lem_12 (hS : MatrixLinearNs708 i τ ρ) (a : mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (-a) z = -matrixDef_862 i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := mvpoly_poly_ne_zero_lem_52 a
  have hna : ((-a : mvpolyPolyDef_804 hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ ha, combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ hna] with z h1 h2
  change mvpolyPolyDef_244 i τ ρ _ z = -mvpolyPolyDef_244 i τ ρ _ z
  rw [h1.2, h2.2, combinatorics_graph_eq_of_mvpoly_poly_lem_62, neg_div]

theorem combinatorics_graph_eventually_lem_14 (hS : MatrixLinearNs708 i τ ρ) (a : mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ a⁻¹ z = (matrixDef_862 i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := mvpoly_poly_ne_zero_lem_52 a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : mvpolyPolyDef_804    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have h_step_hyp_48100 : ρ (1 : MvPolynomial (CoreArithmeticNs3768 g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem       hS h_step_hyp_48100 ha', combinatorics_graph_eventually_of_mvpoly_poly_lem hS h_step_hyp_48100 hia] with z h1 h2
    change mvpolyPolyDef_244 i τ ρ _ z =    (mvpolyPolyDef_244 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [mvpolyPolyDef_760, mvpolyPolyDef_88]
  · have hia : ((a⁻¹ : mvpolyPolyDef_804 hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ ha, combinatorics_graph_eventually_of_mvpoly_poly_lem hS hP hia] with z h1 h2
    change mvpolyPolyDef_244 i τ ρ _ z = (mvpolyPolyDef_244 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem combinatorics_graph_eventually_lem_32 (hS : MatrixLinearNs708 i τ ρ) (l : L) :
    ∀ᶠ z in combinatoricsGraphDef_524 g,
      matrixDef_862 i τ (algebraMap L (mvpolyPolyDef_804 hM ρ) l) z = i l := by
  have h_step_hyp_48100 : ρ (1 : MvPolynomial (CoreArithmeticNs3768 g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (mvpolyPolyDef_804 hM ρ) l : mvpolyPolyDef_804 hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS h_step_hyp_48100 hl] with z h1
  change mvpolyPolyDef_244 i τ ρ _ z = _
  rw [h1.2, mvpoly_poly_eq_lem_772]
  simp [mvpolyPolyDef_760, mvpolyPolyDef_88]

theorem combinatorics_graph_eventually_lem (hS : MatrixLinearNs708 i τ ρ) {a : mvpolyPolyDef_804 hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := mvpoly_poly_ne_zero_lem_52 a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ hPQ, combinatorics_graph_eventually_of_mvpoly_poly_lem_2 hS hP] with z h1 h2
  change mvpolyPolyDef_244 i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem diff_eventually_lem_10 (hS : MatrixLinearNs708 i τ ρ) (a : mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, DifferentiableAt ℂ (matrixDef_862 i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := mvpoly_poly_ne_zero_lem_52 a
  filter_upwards [combinatorics_graph_eventually_lem_38 (combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => mvpolyPolyDef_760 i τ P w * (mvpolyPolyDef_760 i τ Q w)⁻¹) z :=
    ((diff_prop_of_mvpoly_poly_lem_6 hS.differentiable P) z).mul
      (((diff_prop_of_mvpoly_poly_lem_6 hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change mvpolyPolyDef_244 i τ ρ _ w = mvpolyPolyDef_760 i τ P w * (mvpolyPolyDef_760 i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem sum_eventually_lem_12 (hS : MatrixLinearNs708 i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, matrixDef_862 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, combinatorics_graph_eventually_lem_2 hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem prod_eventually_lem_2 (hS : MatrixLinearNs708 i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → mvpolyPolyDef_804 hM ρ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, matrixDef_862 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, combinatorics_graph_eventually_lem_18 hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem combinatorics_graph_eventually_lem_6 (hS : MatrixLinearNs708 i τ ρ) (a : mvpolyPolyDef_804 hM ρ) (n : ℕ) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (a ^ n) z = matrixDef_862 i τ a z ^ n := by
  filter_upwards [prod_eventually_lem_2 hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem matrix_det_eventually_lem (hS : MatrixLinearNs708 i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (mvpolyPolyDef_804 hM ρ)) :
    ∀ᶠ z in combinatoricsGraphDef_524 g,
      matrixDef_862 i τ A.det z = (Matrix.of fun j k => matrixDef_862 i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ σ : Equiv.Perm (Fin n),
      matrixDef_862 i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, matrixDef_862 i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [prod_eventually_lem_2 hS Finset.univ (fun j => A (σ j) j),
      combinatorics_graph_eventually_lem_12 hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, sum_eventually_lem_12 hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end CombinatoricsGraphAnalyticNs4

end Arithmetic2.AbelianHeights
