import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X X' : Type} {n : ℕ}

private lemma aux_sym_6856 (U : aux_sym_2191 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.aux_sym_127 g ≤ U.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma norm_log_of_complex_lem_2 {U : aux_sym_2191 X n} {f : X → ℂ} (hf : U.AuxNs3221 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.AuxNs670 fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : aux_sym_5167.aux_sym_7962.aux_sym_273 (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma sum_mem_of_finset_lem (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.AuxNs670 (B i)) : U.AuxNs670 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, aux_sym_1264, -⟩ := l.aux_sym_11016 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aux_sym_1264 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma aux_lem_9344 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {B : X → ℝ} (h : U.AuxNs670 B)
    (k : ℕ) : U.AuxNs670 ((k : ℝ) • B) := by
  have := sum_mem_of_finset_lem l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma aux_lem_18399 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {B : X → ℝ} (h : U.AuxNs670 B) :
    U.AuxNs179 B :=
  ⟨B, 0, h, (l.aux_sym_11016 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma aux_lem_18799 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (hφ : U.AuxNs179 φ)
    (hψ : U.AuxNs179 ψ) : U.AuxNs179 (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1264, -⟩ := l.aux_sym_11016 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', aux_sym_1264 _ _ hB hC, aux_sym_1264 _ _ hB' hC', by abel⟩

private lemma aux_lem_664 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (hφ : U.AuxNs179 φ)
    (hψ : U.AuxNs179 ψ) : U.AuxNs179 (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1264, -⟩ := l.aux_sym_11016 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, aux_sym_1264 _ _ hB hC', aux_sym_1264 _ _ hB' hC, by abel⟩

private lemma aux_lem_23556 {U : aux_sym_2191 X n} {φ : X → ℝ} (h : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma aux_lem_23132 {n' : ℕ} {U : aux_sym_2191 X n} {U' : aux_sym_2191 X n'} (h_step_31574 : ∀ B, U.AuxNs670 B → U'.AuxNs670 B) {φ : X → ℝ}
    (h : U.AuxNs179 φ) : U'.AuxNs179 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', h_step_31574 B hB, h_step_31574 B' hB', rfl⟩

private lemma aux_lem_24008 {U U' : aux_sym_2191 X n} (h_step_54887 : U'.Ω ⊆ U.Ω) (aux_sym_3024 : ∀ f, U.AuxNs3221 f → U'.AuxNs3221 f)
    {B : X → ℝ} (h : U.AuxNs670 B) : U'.AuxNs670 B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => aux_sym_3024 _ (hW i), fun x hx => hpos x (h_step_54887 hx)⟩


private lemma norm_exp_lt_of_complex_lem (l : AuxNs263) {e : ℕ} {U V : aux_sym_2191 X n} {J : X → ℂ} {π : X' → X}
    (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V J) (hπ : U.AuxNs151 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (h_step_42243 : U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_step_23956 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).aux_sym_127 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_step_38912, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_step_21602, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_step_38912 _ hg]
  calc (U.pull π).aux_sym_127 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).aux_sym_127 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine aux_sym_6856 _ fun z hz => ?_
        by_cases aux_sym_5952 : J (π z) = 0
        · simp [aux_sym_5952]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 aux_sym_5952) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_step_23956 z hz])
    _ = U.aux_sym_127 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_step_21602 _
    _ ≤ U.aux_sym_127 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine aux_sym_6856 _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold aux_sym_2191.aux_sym_127
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) h_step_42243


private lemma mvpoly_eval_eq_zero_of_complex_lem {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have h_step_485 : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot h_step_485).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma mvpoly_complex_ne_zero_lem_8 (l : AuxNs263) {U : aux_sym_2191 X n} (hU : U.auxDef_10289) {h : X → ℂ}
    (hh : U.AuxNs3221 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.aux_sym_11016 n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun h_step_17208 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, aux_sym_8526, -⟩ := l.aux_sym_8886 n X U hU.1
    have h_step_30039 := (aux_sym_8526 hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, h_step_19607⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) h_step_30039)
      by_contra h_step_19607
      exact hc ⟨ξ, hξ, h_step_19607⟩
    have h1 := hQ ξ hξ
    rw [h_step_17208, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact h_step_19607 ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma ne_zero_of_complex_lem_67 (l : AuxNs263) {U V : aux_sym_2191 X n} {J : X → ℂ} (hU : U.auxDef_10289)
    (hUV : U.auxDef_8378 V J) {h : X → ℂ} (hh : U.AuxNs3221 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, aux_sym_6589⟩, ⟨g, hg, h_step_38991, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, aux_sym_8526, -⟩ := l.aux_sym_8886 n X U hU.1
  have aux_sym_446 := (aux_sym_8526 hU.2.isPreconnected h hh.1 h0).1
  rw [h_step_38991] at aux_sym_6589 ⊢
  obtain ⟨W, h_step_51250, h_step_34266⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have h_step_144 : v ∈ W ∩ U.Ω := by
    rw [← h_step_34266]
    exact ⟨aux_sym_6589.2, aux_sym_6589.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (aux_sym_446 aux_sym_6589.1) W h_step_51250 h_step_144.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [h_step_34266]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma mvpoly_complex_eq_zero_lem_11 (l : AuxNs263) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in aux_sym_51 n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : aux_sym_2191 (AuxStruct22 (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.mvpolyEvalDef_9 := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (mvpoly_eval_eq_zero_of_complex_lem hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem aux_lem_28059 : auxDef_4772 := by
  intro l c E aux_sym_5243 al aux_sym_572 n X _ A U V J κ θ hU hκ hθ h_step_5122 h_step_42243 hUV η hη
  have hUs : U.mvpolyEvalDef_9 := hU.1
  have hVs : V.mvpolyEvalDef_9 := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_54887, -⟩ := hUV.2.2.1
    rw [h_step_54887]
    exact fun x hx => hx.1
  have h_step_49833 : V.AuxNs3221 J := hUV.2.2.2.2.1
  have h_step_35628 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, h_step_6745, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.AuxNs3221 fun x => U.p x i := fun i => by
    simpa using (l.aux_sym_11016 (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, h_step_11881⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.aux_sym_8850 θ / m ≤ η := by
    refine ⟨2 * |V.aux_sym_8850 θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.aux_sym_8850 θ| / η * η = 2 * |V.aux_sym_8850 θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.aux_sym_8850 θ)]
  obtain ⟨h, h_step_8225, aux_sym_8602, aux_sym_398⟩ := h_step_5122
  obtain ⟨Q, h_step_17208, hQ⟩ := mvpoly_complex_ne_zero_lem_8 l hV (hUV.2.2.2.1 h h_step_8225)
    (ne_zero_of_complex_lem_67 l hU hUV h_step_8225 aux_sym_8602)
  filter_upwards [aux_sym_398 m] with j hj
  obtain ⟨-, h_step_29742, -⟩ := aux_sym_5243 X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.AuxNs151 π e := h_step_29742 (n + 1) U
  obtain ⟨h_step_35884, -, h_step_20997, -, -⟩ := hcov (A.AuxNs345 j) π e hπ
  obtain ⟨h_step_30760, -, -, h_step_42660, h_step_25093, -, -, -, -, -⟩ := l.cover (n + 1) X (A.AuxNs345 j) U π e hUs hπ
  obtain ⟨hWs, -, -, h_step_23375, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.AuxNs345 j) V π e hVs h_step_35884
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have h_step_4850 : ∀ φ, U.AuxNs179 φ → (V.pull π).AuxNs179 (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', h_step_681⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, aux_lem_24008 hWU h_step_20997 (h_step_25093 B hB),
      aux_lem_24008 hWU h_step_20997 (h_step_25093 B' hB'), ?_⟩
    rw [h_step_681]
    rfl
  have h_step_54311 : (V.pull π).AuxNs179 (κ ∘ π) := h_step_4850 κ hκ
  have h_step_45799 : (V.pull π).AuxNs179 (θ ∘ π) := h_step_4850 θ hθ
  have h_step_52312 : (V.pull π).AuxNs670 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    norm_log_of_complex_lem_2 (h_step_23375 J h_step_49833) fun z hz => h_step_35628 _ hz
  have h_step_23303 : (V.pull π).AuxNs627 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := aux_lem_23556 (aux_lem_664 l hWs h_step_54311 (aux_lem_18399 l hWs h_step_52312))
    have h2 := Submodule.smul_mem _ (1 / m) (aux_lem_23556 h_step_45799)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have h_step_29639 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.aux_sym_11016 (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ h_step_23303).1
  have h_step_10052 := norm_exp_lt_of_complex_lem l hU hUV hπ (h_step_42243 (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) h_step_29639
  have h_step_11883 : V.AuxNs627 κ := h_step_6745 κ (aux_lem_23556 hκ)
  have h_step_35864 : V.AuxNs627 θ := h_step_6745 θ (aux_lem_23556 hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.aux_sym_8654 n X V hVs).1 κ h_step_11883).1, ((E.aux_sym_8654 n X V hVs).1 θ h_step_35864).1,
    c.aux_sym_5147 n _ (V.pull π) _ hWs h_step_29639 h_step_10052, mvpoly_complex_eq_zero_lem_11 l h_step_17208]
    with L h_step_47016 aux_sym_7648 h_step_46578 h_step_36284 h_step_53199 h_step_48615
  obtain ⟨h_step_54344, h_step_42747, -, -, -, h_step_40629, -, -⟩ := h_step_47016
  obtain ⟨hCs, -, -, h_step_154, h_step_48957, -, -, -⟩ := aux_sym_7648
  have hC : (V.pull π).aux_sym_215 L = (V.aux_sym_215 L).pull π := rfl
  have h_step_11493 : (V.aux_sym_215 L).AuxNs151 π e := ⟨fun x hx => h_step_35884.1 x hx.1, fun x hx => h_step_35884.2 x hx.1⟩
  obtain ⟨-, h_step_40226, -, -, -, h_step_12996, -, -, -, -⟩ := l.cover 1 X _ (V.aux_sym_215 L) π e h_step_54344 h_step_11493
  obtain ⟨-, -, -, -, h_step_17765⟩ := l.degree X (V.aux_sym_215 L) h_step_54344
  obtain ⟨-, h_step_5911, h_step_11287, -, h_step_43137⟩ := l.degree _ ((V.pull π).aux_sym_215 L) hCs
  obtain ⟨-, -, -, -, -, -, h_step_13895, -, -⟩ := l.aux_sym_11016 1 _ ((V.pull π).aux_sym_215 L) hCs
  set C := (V.pull π).aux_sym_215 L
  have h_step_7316 : C.AuxNs627 (κ ∘ π) := by rw [hC]; exact h_step_12996 κ (h_step_40629 κ h_step_11883)
  have h_step_39674 : C.AuxNs627 (θ ∘ π) := by rw [hC]; exact h_step_12996 θ (h_step_40629 θ h_step_35864)
  have hJC : C.AuxNs670 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_step_48957 _ h_step_52312
  have h_step_1050 : C.AuxNs179 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    aux_lem_18799 l hCs (aux_lem_664 l hCs (aux_lem_23132 h_step_48957 h_step_54311)
      (aux_lem_18399 l hCs hJC)) (aux_lem_18399 l hCs (aux_lem_9344 l hCs h_step_13895 n))
  have h_step_13793 : C.aux_sym_327 (κ ∘ π) = e * V.aux_sym_8850 κ := by
    rw [hC, (h_step_17765 κ (h_step_40629 κ h_step_11883)).2.2.2 _ π e h_step_11493, h_step_46578]
  have h_step_35984 : C.aux_sym_327 (θ ∘ π) = e * V.aux_sym_8850 θ := by
    rw [hC, (h_step_17765 θ (h_step_40629 θ h_step_35864)).2.2.2 _ π e h_step_11493, h_step_36284]
  have h_step_53473 : C.aux_sym_327 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_step_11287 (J ∘ π) (h_step_154 _ (h_step_23375 J h_step_49833)) fun z hz => h_step_35628 _ hz.1
  have h_step_7792 : C.aux_sym_327 C.α = e * V.aux_sym_377 := by
    rw [h_step_5911, hC, h_step_40226, h_step_42747]
    push_cast
    ring
  have hJt : C.AuxNs627 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := aux_lem_23556 (aux_lem_18399 l hCs hJC)
  have hαt : C.AuxNs627 ((n : ℝ) • C.α) :=
    aux_lem_23556 (aux_lem_18399 l hCs (aux_lem_9344 l hCs h_step_13895 n))
  have h_step_7552 : C.aux_sym_327 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.aux_sym_8850 κ + e * n * V.aux_sym_377 := by
    have h1 := ((h_step_43137 _ (Submodule.sub_mem _ h_step_7316 hJt)).2.2.1 _ hJt).1
    have h2 := ((h_step_43137 _ (Submodule.sub_mem _ h_step_7316 hJt)).2.2.1 _ hαt).1
    have h3 := (h_step_43137 _ (aux_lem_23556 (aux_lem_18399 l hCs h_step_13895))).2.1 n
    rw [sub_add_cancel, h_step_13793, h_step_53473] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_step_7792]
    linarith
  have h_step_38998 : ∀ σ a, C.auxDef_9398 σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → complexEventuallyNhdsDef_13 σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ h_step_44372 h_step_35766
    have h_step_21001 : (U.pull π).auxDef_9398 σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have h_step_39875 : C.AuxNs3221 fun z => U.p (π z) i := h_step_154 _ (h_step_20997 _ (h_step_42660 _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ h_step_39875
    refine hj σ a h_step_21001 ?_ h_step_35766
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite h_step_48615).2 fun t _ =>
        (h_step_44372 fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, aux_sym_4074⟩ := (h1.and h2).exists
    exact aux_sym_4074 _ hs1 rfl
  have h_step_38663 : C.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert h_step_53199 using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := aux_sym_572 _ C _ (θ ∘ π) m hCs h_step_1050 h_step_39674 hm h_step_38998 h_step_38663
  rw [h_step_7552, h_step_35984] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_step_2030 : (e : ℝ) * (2 * V.aux_sym_8850 θ / m) ≤ e * η := mul_le_mul_of_nonneg_left h_step_11881 he
  have hsplit : 2 * (e * V.aux_sym_8850 θ) / m = (e : ℝ) * (2 * V.aux_sym_8850 θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end aux_sym_5167.aux_sym_7962.Core
