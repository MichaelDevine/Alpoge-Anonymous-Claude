import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs3296

theorem aux_sym_10235 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x = g' x) : U.aux_sym_127 g = U.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  congr 1
  funext ξ
  exact tsum_congr fun x => hg x.1 x.2.1

theorem aux_sym_6856 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ g' x) : U.aux_sym_127 g ≤ U.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => hg x.1 x.2.1

theorem aux_eq_lem_3022 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.aux_sym_127 (fun x => c * g x) = c * U.aux_sym_127 g := by
  unfold aux_sym_2191.aux_sym_127
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem eq_of_ennreal_nnreal_lem_7 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.aux_sym_127 (fun x => g x * c) = U.aux_sym_127 g * c := by
  rw [mul_comm, ← aux_eq_lem_3022 U c hc]
  congr 1
  funext x
  exact mul_comm _ _

theorem complex_deriv_mem_of_finset_lem_3 {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → AuxStruct22 m → ℂ} {w₀ : AuxStruct22 m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) w₀ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem complex_deriv_mem_of_finset_lem_5 {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → AuxStruct22 m → ℂ} {w₀ : AuxStruct22 m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) w₀ :=
  DifferentiableAt.fun_sum hf

theorem complex_deriv_lem_108 {m : ℕ} (a b : Fin m) (w₀ : AuxStruct22 m) :
    DifferentiableAt ℂ (fun w : AuxStruct22 m => (![w a, w b] : AuxStruct22 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) a w₀
  · exact differentiableAt_apply (𝕜 := ℂ) b w₀

theorem complex_deriv_lem_81 (c : ℂ) (w₀ : AuxStruct22 1) :
    DifferentiableAt ℂ (fun w : AuxStruct22 1 => (![w 0, c] : AuxStruct22 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
  · exact differentiableAt_const c

theorem det_complex_of_matrix_lem_6 {g : ℕ} {M : AuxStruct22 1 → Matrix (Fin g) (Fin g) ℂ} {w₀ : AuxStruct22 1}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) w₀) :
    DifferentiableAt ℂ (fun w => (M w).det) w₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact complex_deriv_mem_of_finset_lem_5 _ fun s _ =>
    (differentiableAt_const _).mul (complex_deriv_mem_of_finset_lem_3 _ fun i _ => hM _ _)

def matrixDetComplexDef_73 {Y : Type} {g : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) : ℂ :=
  (Matrix.of fun i j => h i (y j)).det

theorem continuous_norm_of_complex_lem_3 {X : Type} [TopologicalSpace X] {s : Set X} {F : X → ℂ} {r : X → ℝ}
    (hF : ContinuousOn F s) (hr : ContinuousOn r s) :
    ContinuousOn (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) s := by
  have he : (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) =
      fun z => ((‖F z‖₊ ^ 2 * (r z).toNNReal : NNReal) : ℝ≥0∞) := by
    funext z
    simp [ENNReal.ofReal, enorm_eq_nnnorm]
  rw [he]
  exact ENNReal.continuous_coe.comp_continuousOn
    (((continuous_nnnorm.comp_continuousOn hF).pow 2).mul
      (continuous_real_toNNReal.comp_continuousOn hr))

theorem aux_eq_lem_14099 (h_step_45126 : mvpolyComplexDerivDef_4) {X : Type} [TopologicalSpace X] {n : ℕ}
    {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.auxDef_2664 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := h_step_45126 n X U hU
  have h0 : U.aux_sym_8435 fun _ => 0 := fun O σ _ => differentiableOn_const (0 : ℂ)
  obtain ⟨O, σ, h1, h2, h3, -⟩ := (h5 _).1 h0 x hx
  exact ⟨O, σ, h1, h2, h3⟩

theorem complex_deriv_of_eventually_lem_7 (h_step_45126 : mvpolyComplexDerivDef_4) {X : Type} [TopologicalSpace X] {n m : ℕ} {U : aux_sym_2191 X n}
    (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.aux_sym_8435 f) {ρ : AuxStruct22 m → X} {A : AuxStruct22 m → AuxStruct22 n}
    {w₀ : AuxStruct22 m} (hρ : ContinuousAt ρ w₀) (hA : DifferentiableAt ℂ A w₀)
    (aux_sym_398 : ∀ᶠ w in 𝓝 w₀, ρ w ∈ U.Ω ∧ U.p (ρ w) = A w) :
    DifferentiableAt ℂ (fun w => f (ρ w)) w₀ := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := h_step_45126 n X U hU
  have hx : ρ w₀ ∈ U.Ω := aux_sym_398.self_of_nhds.1
  obtain ⟨O, σ, hσ, h_step_9840, h_step_28580, hd⟩ := (h5 f).1 hf (ρ w₀) hx
  have h_step_37854 : A w₀ = U.p (ρ w₀) := aux_sym_398.self_of_nhds.2.symm
  have ht : Tendsto ρ (𝓝 w₀) (𝓝[U.Ω] (ρ w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ, aux_sym_398.mono fun w hw => hw.1⟩
  have h_step_6129 : ∀ᶠ x in 𝓝[U.Ω] (ρ w₀), σ (U.p x) = x := by
    have := h4 O σ hσ _ h_step_9840
    rwa [h_step_28580] at this
  have h_step_50526 : DifferentiableAt ℂ (f ∘ σ) (A w₀) := by
    rw [h_step_37854]
    exact hd.differentiableAt (hσ.1.mem_nhds h_step_9840)
  refine (h_step_50526.comp w₀ hA).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually h_step_6129, aux_sym_398] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h2.2, h1]

theorem aux_eq_lem_3671 (h_step_45126 : mvpolyComplexDerivDef_4) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : aux_sym_2191 B 1} {T : aux_sym_2191 Y 2} {q : Y → B} (hS : AuxNs4917 C T q)
    {O : Set (AuxStruct22 1)} {σ : AuxStruct22 1 → B} (hσ : C.auxDef_2664 O σ) {w₀ : AuxStruct22 1} (hw₀ : w₀ ∈ O)
    {y₁ : Y} (hy₁ : y₁ ∈ T.Ω) (hq : q y₁ = σ w₀) :
    ∃ τ : AuxStruct22 1 → Y, τ w₀ = y₁ ∧ ContinuousAt τ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, τ w ∈ T.Ω ∧ q (τ w) = σ w ∧ T.p (τ w) = ![w 0, T.p y₁ 1] := by
  obtain ⟨hC, hT, hqc, h_step_45494, -⟩ := hS
  obtain ⟨O', τ', hτ', h_step_54869, h_step_41015⟩ := aux_eq_lem_14099 h_step_45126 hT hy₁
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := h_step_45126 1 B C hC
  have h_step_27308 : C.p (σ w₀) = w₀ := (hσ.2.2 w₀ hw₀).2
  let L : AuxStruct22 1 → AuxStruct22 2 := fun w => ![w 0, T.p y₁ 1]
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have h_step_14704 : L w₀ = T.p y₁ := by
    funext i
    fin_cases i
    · show w₀ 0 = T.p y₁ 0
      rw [(h_step_45494 y₁ hy₁).2, hq, h_step_27308]
    · rfl
  have h_step_27837 : O' ∈ 𝓝 (L w₀) := hτ'.1.mem_nhds (h_step_14704 ▸ h_step_54869)
  have aux_sym_398 : ∀ᶠ w in 𝓝 w₀, L w ∈ O' := hLc.continuousAt.preimage_mem_nhds h_step_27837
  have h_step_13612 : ContinuousAt (fun w => τ' (L w)) w₀ :=
    (hτ'.2.1.continuousAt h_step_27837).comp hLc.continuousAt
  have h_step_31128 : τ' (L w₀) = y₁ := by rw [h_step_14704, h_step_41015]
  have h_step_56060 : ∀ᶠ w in 𝓝 w₀, τ' (L w) ∈ T.Ω ∧ T.p (τ' (L w)) = L w :=
    aux_sym_398.mono fun w hw => hτ'.2.2 _ hw
  have h_step_48525 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝 y₁) := by
    rw [← h_step_31128]
    exact h_step_13612
  have h1 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝[T.Ω] y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨h_step_48525, h_step_56060.mono fun w hw => hw.1⟩
  have ht : Tendsto (fun w => q (τ' (L w))) (𝓝 w₀) (𝓝[C.Ω] (σ w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_step_56060.mono fun w hw => (h_step_45494 _ hw.1).1⟩
    rw [← hq]
    exact (hqc y₁ hy₁).tendsto.comp h1
  refine ⟨fun w => τ' (L w), h_step_31128, h_step_13612, ?_⟩
  filter_upwards [h_step_56060, ht.eventually (h4 O σ hσ w₀ hw₀)] with w hw hw'
  refine ⟨hw.1, ?_, hw.2⟩
  have hp : C.p (q (τ' (L w))) = w := by
    funext i
    rw [Fin.fin_one_eq_zero i, ← (h_step_45494 _ hw.1).2, hw.2]
    rfl
  rw [← hw', hp]

theorem eventually_nhds_eq_lem_14 (h_step_45126 : mvpolyComplexDerivDef_4) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : aux_sym_2191 B 1} {T : aux_sym_2191 Y 2} {q : Y → B} (hS : AuxNs4917 C T q)
    {O : Set (AuxStruct22 1)} {σ : AuxStruct22 1 → B} (hσ : C.auxDef_2664 O σ) {w₀ : AuxStruct22 1} (hw₀ : w₀ ∈ O)
    {ι : Type} [Finite ι] {y : ι → Y} (hy : ∀ j, y j ∈ T.Ω ∧ q (y j) = σ w₀) :
    ∃ aux_sym_6666 : AuxStruct22 1 → ι → Y, aux_sym_6666 w₀ = y ∧ ContinuousAt aux_sym_6666 w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ j,
      aux_sym_6666 w j ∈ T.Ω ∧ q (aux_sym_6666 w j) = σ w ∧ T.p (aux_sym_6666 w j) = ![w 0, T.p (y j) 1] := by
  choose τ h1 h2 h3 using fun j => aux_eq_lem_3671 h_step_45126 hS hσ hw₀ (hy j).1 (hy j).2
  exact ⟨fun w j => τ j w, funext h1, continuousAt_pi.2 h2, eventually_all.2 h3⟩

theorem complex_deriv_of_eventually_lem_3 (h_step_45126 : mvpolyComplexDerivDef_4) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : aux_sym_2191 B 1} {T : aux_sym_2191 Y 2} {q : Y → B} {N : ℕ}
    (hP : (mvpolyProdDef_15 C T q N).mvpolyEvalDef_9) {F : B × (Fin N → Y) → ℂ}
    (hF : (mvpolyProdDef_15 C T q N).aux_sym_8435 F) {O : Set (AuxStruct22 1)} {σ : AuxStruct22 1 → B}
    (hσ : C.auxDef_2664 O σ) {w₀ : AuxStruct22 1} (hw₀ : w₀ ∈ O) {aux_sym_6666 : AuxStruct22 1 → Fin N → Y}
    {c : Fin N → ℂ} (hc : ContinuousAt aux_sym_6666 w₀)
    (aux_sym_398 : ∀ᶠ w in 𝓝 w₀, ∀ j, aux_sym_6666 w j ∈ T.Ω ∧ q (aux_sym_6666 w j) = σ w ∧ T.p (aux_sym_6666 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => F (σ w, aux_sym_6666 w)) w₀ := by
  have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
  refine complex_deriv_of_eventually_lem_7 h_step_45126 hP hF (ρ := fun w => (σ w, aux_sym_6666 w))
    (A := fun w => (Fin.cons (w 0) c : AuxStruct22 (N + 1)))
    ((hσ.2.1.continuousAt hO).prodMk hc) ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
    · simpa using differentiableAt_const (c j)
  · filter_upwards [aux_sym_398, hO] with w h1 h2
    obtain ⟨h3, h4⟩ := hσ.2.2 w h2
    refine ⟨⟨h3, fun j => ⟨(h1 j).1, (h1 j).2.1⟩⟩, ?_⟩
    show (Fin.cons (C.p (σ w) 0) fun j => T.p (aux_sym_6666 w j) 1 : AuxStruct22 (N + 1)) = Fin.cons (w 0) c
    rw [h4]
    congr 1
    funext j
    exact (h1 j).2.2

theorem complex_deriv_of_eventually_lem_9 (h_step_45126 : mvpolyComplexDerivDef_4) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : aux_sym_2191 B 1} {T : aux_sym_2191 Y 2} {q : Y → B} {g l : ℕ}
    (hP : (mvpolyProdDef_15 C T q (l * g)).mvpolyEvalDef_9) {F : B × (Fin (l * g) → Y) → ℂ}
    (hF : (mvpolyProdDef_15 C T q (l * g)).aux_sym_8435 F) {O : Set (AuxStruct22 1)} {σ : AuxStruct22 1 → B}
    (hσ : C.auxDef_2664 O σ) {w₀ : AuxStruct22 1} (hw₀ : w₀ ∈ O) {aux_sym_6666 : AuxStruct22 1 → Fin g → Y}
    {c : Fin g → ℂ} (hc : ContinuousAt aux_sym_6666 w₀)
    (aux_sym_398 : ∀ᶠ w in 𝓝 w₀, ∀ j, aux_sym_6666 w j ∈ T.Ω ∧ q (aux_sym_6666 w j) = σ w ∧ T.p (aux_sym_6666 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => aux_sym_144 (l := l) (fun z => F (σ w, z)) (aux_sym_6666 w)) w₀ := by
  unfold aux_sym_144
  refine complex_deriv_mem_of_finset_lem_5 _ fun s _ => DifferentiableAt.const_mul ?_ _
  exact complex_deriv_of_eventually_lem_3 h_step_45126 hP hF hσ hw₀
    (aux_sym_6666 := fun w j => aux_sym_6666 w (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (c := fun j => c (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (continuousAt_pi.2 fun j => continuousAt_pi.1 hc _) (aux_sym_398.mono fun w hw j => hw _)

theorem complex_deriv_of_eventually_lem_12 (h_step_45126 : mvpolyComplexDerivDef_4) {Y : Type} [TopologicalSpace Y] {T : aux_sym_2191 Y 2}
    (hT : T.mvpolyEvalDef_9) {g : ℕ} {h : Fin g → Y → ℂ} (hh : ∀ i, T.aux_sym_8435 (h i))
    {aux_sym_6666 : AuxStruct22 1 → Fin g → Y} {c : Fin g → ℂ} {w₀ : AuxStruct22 1} (hc : ContinuousAt aux_sym_6666 w₀)
    (aux_sym_398 : ∀ᶠ w in 𝓝 w₀, ∀ j, aux_sym_6666 w j ∈ T.Ω ∧ T.p (aux_sym_6666 w j) = ![w 0, c j]) :
    DifferentiableAt ℂ (fun w => matrixDetComplexDef_73 h (aux_sym_6666 w)) w₀ :=
  det_complex_of_matrix_lem_6 (M := fun w => Matrix.of fun i j => h i (aux_sym_6666 w j)) fun i j =>
    complex_deriv_of_eventually_lem_7 h_step_45126 hT (hh i) (continuousAt_pi.1 hc j) (complex_deriv_lem_81 (c j) w₀)
      (aux_sym_398.mono fun w hw => hw j)

theorem prod_of_complex_lem_5 {Y : Type} {g l : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) :
    aux_sym_144 (l := l) (fun z : Fin (l * g) → Y => ∏ j, h (finProdFinEquiv.symm j).2 (z j)) y =
      matrixDetComplexDef_73 h y ^ l := by
  unfold aux_sym_144 matrixDetComplexDef_73
  have key : ∀ s : Fin l → Equiv.Perm (Fin g),
      (∏ j : Fin (l * g), h (finProdFinEquiv.symm j).2
        (y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) =
        ∏ m, ∏ i, h i (y (s m i)) := by
    intro s
    rw [Equiv.prod_comp finProdFinEquiv.symm (fun p => h p.2 (y (s p.1 p.2))),
      Fintype.prod_prod_type]
  simp_rw [key, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (m : Fin l) (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ i, h i (y (τ i)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Matrix.det_transpose,
    Matrix.det_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end AuxNs3296

theorem AuxNs3296 : auxDef_11473 := by
  intro hL h_step_31046 hPL hAB g l B Y _ _ C T q h H hS hh hbasis t
  classical
  have h_step_45126 := hL.aux_sym_8886
  have aux_sym_8119 := hL.slice
  have hC := hS.1
  have hT := hS.2.1
  have h_step_45494 := hS.2.2.2.1
  obtain ⟨hP, h_step_18034, hPx⟩ := hPL (l * g) B Y C T q hS
  by_cases aux_sym_8036 : (C.aux_sym_124 t).Nonempty
  swap
  · refine ⟨fun _ => 0, fun O σ _ => differentiableOn_const (0 : ℂ),
      fun x hx => absurd ⟨x, hx⟩ aux_sym_8036, ?_⟩
    simp [aux_sym_2191.aux_sym_127]
  obtain ⟨x₀, h_step_6873, h_step_33774⟩ := aux_sym_8036
  obtain ⟨-, -, h_step_47906, -, h_step_32229⟩ := hPx x₀ h_step_6873
  set P := mvpolyProdDef_15 C T q (l * g) with h_step_45036
  set S := P.slice (Pi.single 0 (C.p x₀ 0)) with h_step_38171
  let aux_sym_1305 : B × (Fin (l * g) → Y) → ℂ := fun z => ∏ j, h (finProdFinEquiv.symm j).2 (z.2 j)
  let f : B × (Fin (l * g) → Y) → ℂ := fun z => if z ∈ S.Ω then aux_sym_1305 z else 0
  have aux_sym_706 : P.aux_sym_8435 aux_sym_1305 := by
    intro O σ hσ w hw
    have hO : O ∈ 𝓝 w := hσ.1.mem_nhds hw
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => ∏ j, h (finProdFinEquiv.symm j).2 ((σ w).2 j)) w
    refine AuxNs3296.complex_deriv_mem_of_finset_lem_3 _ fun j _ => ?_
    refine AuxNs3296.complex_deriv_of_eventually_lem_7 h_step_45126 hT (hh _) (ρ := fun w => (σ w).2 j)
      (A := fun w => ![w 0, w j.succ])
      ((continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (hσ.2.1.continuousAt hO)))
      (AuxNs3296.complex_deriv_lem_108 0 j.succ w) ?_
    filter_upwards [hO] with v aux_sym_6589
    obtain ⟨⟨-, h2⟩, h3⟩ := hσ.2.2 v aux_sym_6589
    have h_step_38790 : C.p (σ v).1 0 = v 0 := by simpa [h_step_45036, mvpolyProdDef_15] using congrFun h3 0
    have h3s : T.p ((σ v).2 j) 1 = v j.succ := by
      simpa [h_step_45036, mvpolyProdDef_15] using congrFun h3 j.succ
    refine ⟨(h2 j).1, ?_⟩
    funext i
    fin_cases i
    · show T.p ((σ v).2 j) 0 = v 0
      rw [(h_step_45494 _ (h2 j).1).2, (h2 j).2, h_step_38790]
    · exact h3s
  have h_step_31363 : ContinuousOn aux_sym_1305 P.Ω := (h_step_45126 _ _ P hP).2.2.2.2.2.1 aux_sym_1305 aux_sym_706
  have aux_sym_3593 : S.aux_sym_8435 f := by
    intro O σ hσ
    refine (((aux_sym_8119 _ _ P hP).2 _ h_step_47906).2.2.1 aux_sym_1305 aux_sym_706 O σ hσ).congr fun w hw => ?_
    have hm : σ w ∈ S.Ω := (hσ.2.2 w hw).1
    simp only [Function.comp_apply, f, if_pos hm]
  have hfm : S.aux_sym_127 (fun z => ‖f z‖ₑ ^ 2) < ⊤ := by
    rw [AuxNs3296.aux_sym_10235 S (g' := fun z => ‖aux_sym_1305 z‖ₑ ^ 2)
      fun z hz => by simp only [f, if_pos hz]]
    rw [h_step_32229 (fun z => ‖aux_sym_1305 z‖ₑ ^ 2) ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn h_step_31363))]
    have hfin : (C.aux_sym_124 (C.p x₀)).Finite := hC.2.2.2 _
    have := hfin.to_subtype
    have := Fintype.ofFinite (C.aux_sym_124 (C.p x₀))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun x' _ => ?_
    exact (hAB g l Y (mvpolyAevalDef_37 C T q x'.1) h (H x'.1) (hPx x'.1 x'.2.1).1
      (hbasis x'.1 x'.2.1)).2.1
  have h_step_44202 : f ∈ S.aux_decl_76 0 := by
    refine ⟨aux_sym_3593, fun z hz => by simp only [f, if_neg hz], ?_⟩
    simpa using hfm
  obtain ⟨F, h_step_14135, hFf⟩ := h_step_31046 (l * g) _ P (C.p x₀ 0) hP h_step_47906 f h_step_44202
  obtain ⟨h_step_7540, -, h_step_48354⟩ := h_step_14135
  have hFc : ContinuousOn F P.Ω := (h_step_45126 _ _ P hP).2.2.2.2.2.1 F h_step_7540
  let wt : B → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
  let m : B → ℝ≥0∞ := fun x =>
    (aux_decl_196 (mvpolyAevalDef_37 C T q x) (l * g)).aux_sym_127 fun y => ‖F (x, y)‖ₑ ^ 2
  have h_step_9448 : ∀ x, wt x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h_step_48176 : ∀ x, wt x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hk : C.aux_sym_127 (fun x => m x * wt x) < ⊤ := by
    have hG : ContinuousOn (fun z => ‖F z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) P.Ω := by
      refine AuxNs3296.continuous_norm_of_complex_lem_3 hFc ?_
      have hp : ContinuousOn (fun z => P.p z 0) P.Ω :=
        (continuous_apply 0).comp_continuousOn (h_step_45126 _ _ P hP).1
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.mul ?_))
      refine ContinuousOn.log
        (continuousOn_const.add ((continuous_norm.comp_continuousOn hp).pow 2)) ?_
      intro z _
      positivity
    have h1 := h_step_18034 _ hG
    calc C.aux_sym_127 (fun x => m x * wt x) = P.aux_sym_127 (fun z => ‖F z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) := by
          rw [h1]
          congr 1
          funext x
          rw [← AuxNs3296.eq_of_ennreal_nnreal_lem_7 _ _ (h_step_48176 x)]
          congr 1
      _ < ⊤ := h_step_48354
  have K1 : ∀ x ∈ C.Ω, m x < ⊤ → ∃ aux_sym_444 : ℂ, (∀ y : Fin g → Y,
      (∀ j, y j ∈ (mvpolyAevalDef_37 C T q x).Ω) →
        aux_sym_144 (l := l) (fun z => F (x, z)) y = aux_sym_444 * AuxNs3296.matrixDetComplexDef_73 h y ^ l) ∧
      ENNReal.ofReal (‖aux_sym_444‖ ^ 2 * (H x).det.re ^ l) ≤ g.factorial ^ l * m x := by
    intro x hx hm
    obtain ⟨hFs, -, -, h_step_50921, -⟩ := hPx x hx
    obtain ⟨-, -, h3⟩ := hAB g l Y (mvpolyAevalDef_37 C T q x) h (H x) hFs (hbasis x hx)
    obtain ⟨aux_sym_444, h4, h5⟩ := h3 (fun z => F (x, z)) (h_step_50921 F h_step_7540) hm
    exact ⟨aux_sym_444, h4, h5⟩
  have aux_sym_6304 : ∀ x ∈ C.Ω, ∀ y y' : Fin g → Y, (∀ j, y j ∈ (mvpolyAevalDef_37 C T q x).Ω) →
      (∀ j, y' j ∈ (mvpolyAevalDef_37 C T q x).Ω) →
      aux_sym_144 (l := l) (fun z => F (x, z)) y * AuxNs3296.matrixDetComplexDef_73 h y' ^ l =
        aux_sym_144 (l := l) (fun z => F (x, z)) y' * AuxNs3296.matrixDetComplexDef_73 h y ^ l := by
    intro x hx y y' hy hy'
    obtain ⟨O, σ, hσ, h_step_30374, h_step_28580⟩ := AuxNs3296.aux_eq_lem_14099 h_step_45126 hC hx
    obtain ⟨aux_sym_6666, h_step_34834, h_step_33387, h_step_25244⟩ := AuxNs3296.eventually_nhds_eq_lem_14 h_step_45126 hS hσ h_step_30374 (y := y)
      fun j => ⟨(hy j).1, (hy j).2.trans h_step_28580.symm⟩
    obtain ⟨h_step_14638, h_step_49783, h_step_24213, h_step_20561⟩ := AuxNs3296.eventually_nhds_eq_lem_14 h_step_45126 hS hσ h_step_30374 (y := y')
      fun j => ⟨(hy' j).1, (hy' j).2.trans h_step_28580.symm⟩
    have e1 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, aux_sym_6666 w j ∈ T.Ω ∧ q (aux_sym_6666 w j) = σ w ∧
        T.p (aux_sym_6666 w j) 1 = T.p (y j) 1 :=
      h_step_25244.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have h_step_44587 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, h_step_14638 w j ∈ T.Ω ∧ q (h_step_14638 w j) = σ w ∧
        T.p (h_step_14638 w j) 1 = T.p (y' j) 1 :=
      h_step_20561.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have d1 := AuxNs3296.complex_deriv_of_eventually_lem_9 h_step_45126 hP h_step_7540 hσ h_step_30374 h_step_33387 e1
    have h_step_15848 := AuxNs3296.complex_deriv_of_eventually_lem_9 h_step_45126 hP h_step_7540 hσ h_step_30374 h_step_24213 h_step_44587
    have d2 := AuxNs3296.complex_deriv_of_eventually_lem_12 h_step_45126 hT hh h_step_33387
      (h_step_25244.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have h_step_21240 := AuxNs3296.complex_deriv_of_eventually_lem_12 h_step_45126 hT hh h_step_24213
      (h_step_20561.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hΦ := (d1.mul (h_step_21240.pow l)).sub (h_step_15848.mul (d2.pow l))
    by_contra aux_sym_8036
    have h0 : aux_sym_144 (l := l) (fun z => F (σ (C.p x), z)) (aux_sym_6666 (C.p x)) *
        AuxNs3296.matrixDetComplexDef_73 h (h_step_14638 (C.p x)) ^ l -
        aux_sym_144 (l := l) (fun z => F (σ (C.p x), z)) (h_step_14638 (C.p x)) *
        AuxNs3296.matrixDetComplexDef_73 h (aux_sym_6666 (C.p x)) ^ l ≠ 0 := by
      rw [h_step_28580, h_step_34834, h_step_49783]
      exact sub_ne_zero.2 aux_sym_8036
    have aux_sym_398 := hΦ.continuousAt.eventually_ne h0
    have h_step_34892 : ∀ᶠ w in 𝓝 (C.p x), ∑' x' : C.aux_sym_124 w, m x' * wt x' = ⊤ := by
      filter_upwards [aux_sym_398, h_step_25244, h_step_20561, hσ.1.mem_nhds h_step_30374] with w hw h1 h2 h3
      obtain ⟨h4, h5⟩ := hσ.2.2 w h3
      have hmem : σ w ∈ C.aux_sym_124 w := ⟨h4, h5⟩
      refine eq_top_iff.2 (le_trans ?_ (ENNReal.le_tsum (⟨σ w, hmem⟩ : C.aux_sym_124 w)))
      show ⊤ ≤ m (σ w) * wt (σ w)
      by_cases hm : m (σ w) = ⊤
      · rw [hm, ENNReal.top_mul (h_step_9448 _)]
      · exfalso
        obtain ⟨aux_sym_444, h_step_26704, -⟩ := K1 (σ w) h4 (lt_top_iff_ne_top.2 hm)
        apply hw
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [h_step_26704 _ fun j => ⟨(h1 j).1, (h1 j).2.1⟩, h_step_26704 _ fun j => ⟨(h2 j).1, (h2 j).2.1⟩]
        ring
    obtain ⟨V, h_step_3844, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h_step_34892
    have hpos : 0 < volume V := hVo.measure_pos volume ⟨_, hxV⟩
    have htop : C.aux_sym_127 (fun x => m x * wt x) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, V.indicator (fun _ => ⊤) w := by
            rw [lintegral_indicator_const hVo.measurableSet, ENNReal.top_mul hpos.ne']
        _ ≤ C.aux_sym_127 (fun x => m x * wt x) := by
            unfold aux_sym_2191.aux_sym_127
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ V
            · rw [Set.indicator_of_mem hw]
              exact (h_step_3844 hw).ge
            · rw [Set.indicator_of_notMem hw]
              exact bot_le
    exact hk.ne htop
  have h_step_52168 : ∀ x ∈ C.Ω, ∃ y : Fin g → Y, (∀ j, y j ∈ (mvpolyAevalDef_37 C T q x).Ω) ∧
      AuxNs3296.matrixDetComplexDef_73 h y ≠ 0 := fun x hx =>
    (hAB g l Y (mvpolyAevalDef_37 C T q x) h (H x) (hPx x hx).1 (hbasis x hx)).1
  have h_step_4649 : ∃ ξ : B → ℂ, ∀ x ∈ C.Ω, ∀ y : Fin g → Y, (∀ j, y j ∈ (mvpolyAevalDef_37 C T q x).Ω) →
      AuxNs3296.matrixDetComplexDef_73 h y ≠ 0 →
        ξ x = aux_sym_144 (l := l) (fun z => F (x, z)) y / AuxNs3296.matrixDetComplexDef_73 h y ^ l := by
    refine ⟨fun x => if hx : ∃ y : Fin g → Y, (∀ j, y j ∈ (mvpolyAevalDef_37 C T q x).Ω) ∧
      AuxNs3296.matrixDetComplexDef_73 h y ≠ 0 then aux_sym_144 (l := l) (fun z => F (x, z)) hx.choose /
        AuxNs3296.matrixDetComplexDef_73 h hx.choose ^ l else 0, fun x hx y hy hd => ?_⟩
    have he : ∃ y : Fin g → Y, (∀ j, y j ∈ (mvpolyAevalDef_37 C T q x).Ω) ∧
        AuxNs3296.matrixDetComplexDef_73 h y ≠ 0 := ⟨y, hy, hd⟩
    simp only [dif_pos he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    rw [div_eq_div_iff (pow_ne_zero _ h2) (pow_ne_zero _ hd)]
    exact aux_sym_6304 x hx _ _ h1 hy
  obtain ⟨ξ, hξ⟩ := h_step_4649
  refine ⟨ξ, ?_, ?_, ?_⟩
  ·
    intro O σ hσ w₀ hw₀
    have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
    obtain ⟨hx, -⟩ := hσ.2.2 w₀ hw₀
    obtain ⟨y, hy, hd⟩ := h_step_52168 _ hx
    obtain ⟨aux_sym_6666, h_step_34834, h_step_33387, h_step_25244⟩ := AuxNs3296.eventually_nhds_eq_lem_14 h_step_45126 hS hσ hw₀ (y := y)
      fun j => ⟨(hy j).1, (hy j).2⟩
    have e1 : ∀ᶠ w in 𝓝 w₀, ∀ j, aux_sym_6666 w j ∈ T.Ω ∧ q (aux_sym_6666 w j) = σ w ∧
        T.p (aux_sym_6666 w j) 1 = T.p (y j) 1 :=
      h_step_25244.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hA := AuxNs3296.complex_deriv_of_eventually_lem_9 h_step_45126 hP h_step_7540 hσ hw₀ h_step_33387 e1
    have hD := AuxNs3296.complex_deriv_of_eventually_lem_12 h_step_45126 hT hh h_step_33387
      (h_step_25244.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have aux_sym_6653 : AuxNs3296.matrixDetComplexDef_73 h (aux_sym_6666 w₀) ≠ 0 := by rw [h_step_34834]; exact hd
    have h_step_44293 : DifferentiableAt ℂ (fun w => AuxNs3296.matrixDetComplexDef_73 h (aux_sym_6666 w) ^ l) w₀ :=
      hD.pow l
    have hx0 : AuxNs3296.matrixDetComplexDef_73 h (aux_sym_6666 w₀) ^ l ≠ 0 := pow_ne_zero _ aux_sym_6653
    have hR : DifferentiableAt ℂ (fun w => aux_sym_144 (l := l) (fun z => F (σ w, z)) (aux_sym_6666 w) /
        AuxNs3296.matrixDetComplexDef_73 h (aux_sym_6666 w) ^ l) w₀ := by
      simp only [div_eq_mul_inv]
      exact hA.mul (h_step_44293.fun_inv hx0)
    refine (hR.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO, h_step_25244, hD.continuousAt.eventually_ne aux_sym_6653] with w hw h1 h2
    exact hξ _ (hσ.2.2 w hw).1 _ (fun j => ⟨(h1 j).1, (h1 j).2.1⟩) h2
  ·
    intro x hxt
    obtain ⟨hx, hxp⟩ := hxt
    obtain ⟨y, hy, hd⟩ := h_step_52168 x hx
    rw [hξ x hx y hy hd]
    have hpx : C.p x = C.p x₀ := hxp.trans h_step_33774.symm
    have halt : aux_sym_144 (l := l) (fun z => F (x, z)) y = AuxNs3296.matrixDetComplexDef_73 h y ^ l := by
      rw [← AuxNs3296.prod_of_complex_lem_5 h y]
      unfold aux_sym_144
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hmem : (x, fun j => y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
          ∈ S.Ω := by
        refine ⟨⟨hx, fun j => ⟨(hy _).1, (hy _).2⟩⟩, ?_⟩
        simp [h_step_45036, mvpolyProdDef_15, hpx]
      beta_reduce
      rw [hFf hmem]
      simp only [f, aux_sym_1305, if_pos hmem]
    rw [halt, div_self (pow_ne_zero _ hd)]
  ·
    refine lt_of_le_of_lt (AuxNs3296.aux_sym_6856 C
      (g' := fun x => (g.factorial ^ l : ℝ≥0∞) * (m x * wt x)) ?_) ?_
    · intro x hx
      by_cases hm : m x = ⊤
      · rw [hm, ENNReal.top_mul (h_step_9448 x), ENNReal.mul_top (pow_ne_zero _ (by
          exact_mod_cast (Nat.factorial_pos g).ne'))]
        exact le_top
      · obtain ⟨aux_sym_444, h_step_26704, hb⟩ := K1 x hx (lt_top_iff_ne_top.2 hm)
        obtain ⟨y, hy, hd⟩ := h_step_52168 x hx
        have he : ξ x = aux_sym_444 := by
          rw [hξ x hx y hy hd, h_step_26704 y hy, mul_div_assoc, div_self (pow_ne_zero _ hd), mul_one]
        rw [he, div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity), ← mul_assoc]
        refine mul_le_mul' hb (le_of_eq ?_)
        have hb1 : 0 < 1 + ‖C.p x 0‖ ^ 2 := by positivity
        show ENNReal.ofReal ((1 + aux_sym_1914 (C.p x)) ^ 2)⁻¹ =
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
        congr 1
        have hn : aux_sym_1914 (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [aux_sym_1914]
        rw [hn, Real.exp_neg, show 2 * Real.log (1 + ‖C.p x 0‖ ^ 2) =
          Real.log ((1 + ‖C.p x 0‖ ^ 2) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    · rw [AuxNs3296.aux_eq_lem_3022 C _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top hk

end aux_sym_5167.aux_sym_7962.aux_sym_3661
