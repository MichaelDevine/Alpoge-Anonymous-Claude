import Proofs.General.AuxLemmas649
import Proofs.Derivation.DerivationMvpolyMatrix9
import Proofs.Derivation.DerivationMvpolyMatrixIff3

noncomputable section

open Metric Set Filter Topology Module

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private def mvpolyLinearMapComplexDef_9 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    AuxStruct22 R →ₗ[ℂ] AuxStruct22 P where
  toFun := aux_decl_119 σ y
  map_add' c d := by
    funext l
    simp [aux_decl_119, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [aux_decl_119, Finset.mul_sum, mul_assoc]

private lemma eq_of_mvpoly_complex_lem_15 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (c : AuxStruct22 R) :
    mvpolyLinearMapComplexDef_9 σ y c = aux_decl_119 σ y c := rfl

private def submoduleComplexDef_4 (C : Cone N n) (y : AuxStruct22 N) : Submodule ℂ (AuxStruct22 N) where
  carrier := {V | C.AuxNs410 y V}
  add_mem' {V W} hV hW j := by
    have h1 : aux_sym_5438 (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : aux_sym_5438 (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show aux_sym_5438 (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : aux_sym_5438 (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show aux_sym_5438 (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma lin_indep_complex_of_linear_map_lem {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma linear_map_le_lem_5 {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    LinearMap.ker (mvpolyLinearMapComplexDef_9 C.value y) ≤ LinearMap.ker (mvpolyLinearMapComplexDef_9 C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, eq_of_mvpoly_complex_lem_15] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma finrank_linear_map_eq_lem {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    finrank ℂ (LinearMap.range (mvpolyLinearMapComplexDef_9 C.value y)) = n + 1 := by
  have h : mvpolyLinearMapComplexDef_9 C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, eq_of_mvpoly_complex_lem_15, Finset.sum_apply]
    simp [aux_decl_119, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma linear_map_le_lem_7 {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    LinearMap.range (mvpolyLinearMapComplexDef_9 C.field y) ≤ submoduleComplexDef_4 C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma finrank_complex_eq_lem_6 (hC : complexDef_582) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    finrank ℂ (submoduleComplexDef_4 C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, h_step_26873, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : submoduleComplexDef_4 C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)) :=
    le_antisymm (fun W hW => h_step_26873 _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma linear_map_eq_lem_39 {y : AuxStruct22 N} (hy : y ∈ C.aux_decl_300) :
    LinearMap.range (mvpolyLinearMapComplexDef_9 C.field y) = submoduleComplexDef_4 C.toCone y := by
  refine le_antisymm (C.linear_map_le_lem_7 hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma mem_of_linear_map_lem_6 {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060)
    (h : submoduleComplexDef_4 C.toCone y ≤ LinearMap.range (mvpolyLinearMapComplexDef_9 C.field y)) : y ∈ C.aux_decl_300 := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma linear_map_le_lem_8 (hC : complexDef_582) {y : AuxStruct22 N} (hy : y ∈ C.aux_decl_300) :
    LinearMap.ker (mvpolyLinearMapComplexDef_9 C.field y) ≤ LinearMap.ker (mvpolyLinearMapComplexDef_9 C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (mvpolyLinearMapComplexDef_9 C.field y)
  have aux_sym_6589 := LinearMap.finrank_range_add_finrank_ker (mvpolyLinearMapComplexDef_9 C.value y)
  rw [C.linear_map_eq_lem_39 hy, C.finrank_complex_eq_lem_6 hC hy.1] at hf
  rw [C.finrank_linear_map_eq_lem hy.1] at aux_sym_6589
  exact (Submodule.eq_of_le_of_finrank_eq (C.linear_map_le_lem_5 hy.1) (by omega)).symm.le

private lemma aux_eq_lem_11775 {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) : ∃ d : AuxStruct22 C.R,
    aux_decl_119 C.field y d = y ∧ aux_decl_119 C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma aux_eq_lem_68 {y : AuxStruct22 N} {d : AuxStruct22 C.R}
    (hd : aux_decl_119 C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → AuxStruct22 C.R) :
    C.aux_sym_77 y c = fun a => aux_decl_119 C.value y ((Fin.cons d c : Fin (n + 1) → AuxStruct22 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.aux_sym_77, hd]

private lemma aux_lem_25079 {y : AuxStruct22 N} {d : AuxStruct22 C.R} (hd : aux_decl_119 C.field y d = y)
    (c : Fin n → AuxStruct22 C.R) : (Fin.cons y fun j => aux_decl_119 C.field y (c j) : Fin (n + 1) → AuxStruct22 N) =
      fun a => aux_decl_119 C.field y ((Fin.cons d c : Fin (n + 1) → AuxStruct22 C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma sum_eq_of_matrix_complex_lem_3 {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) {m : ℕ} (d d' : Fin m → AuxStruct22 C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, aux_decl_119 C.value y (d a) = ∑ b, M a b • aux_decl_119 C.value y (d' b)) (a : Fin m) :
    aux_decl_119 C.field y (d a) = ∑ b, M a b • aux_decl_119 C.field y (d' b) := by
  have h1 : mvpolyLinearMapComplexDef_9 C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, eq_of_mvpoly_complex_lem_15]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.linear_map_le_lem_5 hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, eq_of_mvpoly_complex_lem_15] at h2
  exact sub_eq_zero.mp h2

private lemma submodule_linear_map_eq_lem_2 {y : AuxStruct22 N} {c : Fin n → AuxStruct22 C.R} (hc : C.AuxNs146 y c) :
    Submodule.span ℂ (Set.range (C.aux_sym_77 y c)) = LinearMap.range (mvpolyLinearMapComplexDef_9 C.value y) := by
  obtain ⟨d, -, hd⟩ := C.aux_eq_lem_11775 hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.aux_eq_lem_68 hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.finrank_linear_map_eq_lem hc.1]

private lemma aux_exists_lem {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) : ∃ c, C.AuxNs146 y c := by
  obtain ⟨d₀, hf, aux_sym_6589⟩ := C.aux_eq_lem_11775 hy
  have he : aux_decl_119 C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (mvpolyLinearMapComplexDef_9 C.value y) := h0
    have := C.linear_map_le_lem_5 hy hk
    rw [LinearMap.mem_ker, eq_of_mvpoly_complex_lem_15, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → AuxStruct22 C.R,
      LinearIndependent ℂ fun a => aux_decl_119 C.value y ((Fin.cons d₀ c : Fin (m + 1) → AuxStruct22 C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → AuxStruct22 C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (mvpolyLinearMapComplexDef_9 C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨aux_decl_119 C.value y ((Fin.cons d₀ c : Fin (m + 1) → AuxStruct22 C.R) a),
        LinearMap.mem_range_self (mvpolyLinearMapComplexDef_9 C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.finrank_linear_map_eq_lem hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have aux_sym_5060 := hx.map' W.subtype (Submodule.ker_subtype W)
      convert aux_sym_5060 using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, eq_of_mvpoly_complex_lem_15]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.aux_eq_lem_68 aux_sym_6589 c]; exact hc⟩

private lemma aux_lem_1574 {y : AuxStruct22 N} {c : Fin n → AuxStruct22 C.R} (hc : C.AuxNs146 y c) (b : AuxStruct22 C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), aux_decl_119 C.value y b = a₀ • C.aux_sym_77 y c 0 + ∑ j, a j • aux_decl_119 C.value y (c j) ∧
      aux_decl_119 C.field y b = a₀ • y + ∑ j, a j • aux_decl_119 C.field y (c j) := by
  obtain ⟨d₀, hf, aux_sym_6589⟩ := C.aux_eq_lem_11775 hc.1
  have hb : aux_decl_119 C.value y b ∈ Submodule.span ℂ (Set.range (C.aux_sym_77 y c)) := by
    rw [C.submodule_linear_map_eq_lem_2 hc]
    exact LinearMap.mem_range_self (mvpolyLinearMapComplexDef_9 C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have aux_sym_1515 : ∀ a : Fin (n + 1), aux_decl_119 C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        aux_decl_119 C.value y ((Fin.cons d₀ c : Fin (n + 1) → AuxStruct22 C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.aux_eq_lem_68 aux_sym_6589 c]
  have h_step_16375 := C.sum_eq_of_matrix_complex_lem_3 hc.1 (fun _ => b) (Fin.cons d₀ c) _ aux_sym_1515 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.aux_sym_77]
  · rw [h_step_16375, Fin.sum_univ_succ]
    simp [hf]

private lemma aux_iff_lem_1873 (hC : complexDef_582) {y : AuxStruct22 N} {c : Fin n → AuxStruct22 C.R} (hc : C.AuxNs146 y c) :
    y ∈ C.aux_decl_300 ↔ C.AuxNs564 y (Fin.cons y fun j => aux_decl_119 C.field y (c j)) := by
  obtain ⟨d₀, hf, aux_sym_6589⟩ := C.aux_eq_lem_11775 hc.1
  rw [C.aux_lem_25079 hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.linear_map_le_lem_7 hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.aux_eq_lem_68 aux_sym_6589 c] at hli
    exact lin_indep_complex_of_linear_map_lem (mvpolyLinearMapComplexDef_9 C.field y) (mvpolyLinearMapComplexDef_9 C.value y) (C.linear_map_le_lem_8 hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.mem_of_linear_map_lem_6 hc.1
    have hle : Submodule.span ℂ (Set.range fun a => aux_decl_119 C.field y ((Fin.cons d₀ c : Fin (n + 1) → AuxStruct22 C.R) a))
        ≤ submoduleComplexDef_4 C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.finrank_complex_eq_lem_6 hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (mvpolyLinearMapComplexDef_9 C.field y) _)

private lemma mem_of_complex_lem_203 (hC : complexDef_582) {y : AuxStruct22 N} (hy : y ∈ C.aux_decl_300) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.aux_decl_300 := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.aux_sym_8060 := (hs a ha).1
  apply C.mem_of_linear_map_lem_6 hay
  intro V hV
  have h_step_26124 : C.AuxNs410 y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (mvpolyLinearMapComplexDef_9 C.field y) := by
    rw [C.linear_map_eq_lem_39 hy]
    exact h_step_26124
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have aux_sym_5406 : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [eq_of_mvpoly_complex_lem_15, aux_decl_119, Pi.smul_apply, smul_eq_mul,
    aux_sym_5167.AuxNs5459.DerivationMvpolyNs21.eval_lem (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma continuous_lem_36 {k M : ℕ} : Continuous (aux_decl_156 : (Fin k → AuxStruct22 M) → ℝ) := by
  unfold aux_decl_156
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → AuxStruct22 M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma continuous_lem_26 {M : ℕ} : Continuous (aux_sym_1914 : AuxStruct22 M → ℝ) := by
  unfold aux_sym_1914
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma aux_lt_lem_788 {M : ℕ} {y : AuxStruct22 M} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold aux_sym_1914
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_of_mvpoly_complex_lem_3 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : AuxStruct22 R) :
    Continuous fun y : AuxStruct22 N => aux_decl_119 σ y c := by
  unfold aux_decl_119
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma continuous_lem_145 (c : Fin n → AuxStruct22 C.R) : Continuous fun x => C.aux_sym_77 x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.aux_sym_77, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.aux_sym_77, Fin.cons_succ]
    exact continuous_of_mvpoly_complex_lem_3 _ _

private lemma continuous_lem_41 (c : Fin n → AuxStruct22 C.R) :
    Continuous fun x => (Fin.cons x fun j => aux_decl_119 C.field x (c j) : Fin (n + 1) → AuxStruct22 N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using continuous_of_mvpoly_complex_lem_3 C.field (c j)

private lemma eventually_nhds_exists_lem (hG : sum_aux_7) (hC : complexDef_582) {y : AuxStruct22 N} (hy : y ∈ C.aux_decl_300) :
    ∃ A, ∀ᶠ x in 𝓝[C.aux_sym_8060] y, C.AuxNs3938 x A := by
  obtain ⟨c, hc⟩ := C.aux_exists_lem hy.1
  set F : AuxStruct22 N → Fin (n + 1) → AuxStruct22 N := fun x => Fin.cons x fun j => aux_decl_119 C.field x (c j)
  have hFc : Continuous F := C.continuous_lem_41 c
  have hVc : Continuous fun x => C.aux_sym_77 x c := C.continuous_lem_145 c
  have hq : Continuous fun x => aux_sym_1914 x ^ ((n + 1) * C.k) * aux_decl_156 (F x) :=
    (continuous_lem_26.pow _).mul (continuous_lem_36.comp hFc)
  have h_step_16711 : 0 < aux_decl_156 (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.aux_iff_lem_1873 hC hc).mp hy).2.2
  have h_step_26124 : 0 < aux_decl_156 (C.aux_sym_77 y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < aux_sym_1914 y := aux_lt_lem_788 hy.1.1
  set g := aux_decl_156 (C.aux_sym_77 y c)
  set q := aux_sym_1914 y ^ ((n + 1) * C.k) * aux_decl_156 (F y)
  have h_step_27044 : 0 < q := mul_pos (pow_pos hny _) h_step_16711
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have aux_sym_4200 : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < aux_decl_156 (C.aux_sym_77 x c) :=
    continuousAt_const.eventually_lt (continuous_lem_36.comp hVc).continuousAt h_step_26124
  have h2 : ∀ᶠ x in 𝓝 y, aux_decl_156 (C.aux_sym_77 x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (aux_sym_1914 x ^ ((n + 1) * C.k) * aux_decl_156 (F x)) := by
    refine (continuous_lem_36.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [aux_sym_4200, div_mul_cancel₀ _ h_step_27044.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x h_step_53569
  intro b
  obtain ⟨d, aux_sym_7270, h_step_37899⟩ := C.aux_eq_lem_11775 hx
  have hbx : C.AuxNs146 x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.aux_sym_77 x b a ∈ Submodule.span ℂ (Set.range (C.aux_sym_77 x c)) := by
    intro a
    rw [C.submodule_linear_map_eq_lem_2 hbx, C.aux_eq_lem_68 h_step_37899 b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have aux_sym_1515 : C.aux_sym_77 x b = fun a => ∑ e, M a e • C.aux_sym_77 x c e := funext fun a => (hM a).symm
  have h_step_16375 : (Fin.cons x fun j => aux_decl_119 C.field x (b j) : Fin (n + 1) → AuxStruct22 N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => aux_decl_119 C.field x ((Fin.cons d c : Fin (n + 1) → AuxStruct22 C.R) a) :=
      C.aux_lem_25079 aux_sym_7270 c
    rw [C.aux_lem_25079 aux_sym_7270 b, hF']
    funext a
    refine C.sum_eq_of_matrix_complex_lem_3 hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.aux_eq_lem_68 h_step_37899 b, C.aux_eq_lem_68 h_step_37899 c] at h
    exact h.symm
  rw [aux_sym_1515, h_step_16375, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * aux_decl_156 (C.aux_sym_77 x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (aux_sym_1914 x ^ ((n + 1) * C.k) * aux_decl_156 (F x))) :=
        mul_le_mul_of_nonneg_left h_step_53569.le (by positivity)
    _ = _ := by ring

private lemma det_complex_of_matrix_lem_12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma complex_analytic_of_matrix_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_complex_of_matrix_lem_12 hM).inv h₀).mul (det_complex_of_matrix_lem_12 fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma complex_analytic_eq_lem_9 (hC : complexDef_582) (χ : AuxStruct22 n → AuxStruct22 N) (t₀ : AuxStruct22 n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.aux_decl_300) (hF : ∀ᶠ t in 𝓝 t₀, C.AuxNs564 (χ t) (complexDerivDef_41 χ t)) :
    ∃ c : AuxStruct22 n → Fin n → AuxStruct22 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.AuxNs146 (χ t) (c t) ∧ ∀ j, aux_decl_119 C.field (χ t) (c t j) = fderiv ℂ χ t (aux_decl_1015 j) := by
  have hF₀ : C.AuxNs564 (χ t₀) (complexDerivDef_41 χ t₀) := hF.self_of_nhds
  have aux_sym_398 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (DerivationMvpolyNs21.aux_sym_3368 p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : AuxStruct22 C.R, aux_decl_119 C.field (χ t₀) d = complexDerivDef_41 χ t₀ a := by
    intro a
    have hmem : complexDerivDef_41 χ t₀ a ∈ submoduleComplexDef_4 C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.linear_map_eq_lem_39 hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : AuxStruct22 n → Fin (n + 1) → AuxStruct22 N := fun t a => aux_decl_119 C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = complexDerivDef_41 χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := DerivationMvpolyNs2.det_ne_zero_lem_26 (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : AuxStruct22 n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have h_step_29088 : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, aux_decl_119]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (aux_sym_398 _)
  have aux_sym_6395 : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (det_complex_of_matrix_lem_12 h_step_29088).continuousAt.eventually_ne hβ
  set w : Fin n → AuxStruct22 n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (aux_decl_1015 j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (aux_decl_1015 j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (AuxStruct22 N) (aux_decl_1015 j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → AuxStruct22 n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (complex_analytic_of_matrix_lem_2 h_step_29088 hβ b a)).mul analyticAt_const
  · filter_upwards [hF, aux_sym_6395] with t h_step_14620 hdt
    have aux_sym_2202 : χ t ∈ C.aux_sym_8060 := h_step_14620.1
    have hli : LinearIndependent ℂ (B t) := DerivationMvpolyNs2.lin_indep_of_matrix_det_lem_3 (B t) β hdt
    have h_step_26873 : Submodule.span ℂ (Set.range (B t)) = submoduleComplexDef_4 C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.linear_map_le_lem_7 aux_sym_2202 (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.finrank_complex_eq_lem_6 hC aux_sym_2202]
    have h_step_16375 : ∀ j, aux_decl_119 C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (aux_decl_1015 j) := by
      intro j
      have hmem : fderiv ℂ χ t (aux_decl_1015 j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [h_step_26873]
        have h1 := h_step_14620.2.1 j.succ
        simp only [complexDerivDef_41, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have h_step_56129 : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← h_step_56129, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← eq_of_mvpoly_complex_lem_15, map_sum]
      simp only [map_smul, eq_of_mvpoly_complex_lem_15]
      rw [hgm]
      exact hg
    refine ⟨⟨aux_sym_2202, ?_⟩, h_step_16375⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.aux_eq_lem_11775 aux_sym_2202
    rw [C.aux_eq_lem_68 hd₂]
    have h2 := C.aux_lem_25079 hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => aux_decl_119 C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → AuxStruct22 N) =
        complexDerivDef_41 χ t := by
      simp only [h_step_16375]
      rfl
    rw [h3] at h2
    exact lin_indep_complex_of_linear_map_lem (mvpolyLinearMapComplexDef_9 C.value (χ t)) (mvpolyLinearMapComplexDef_9 C.field (χ t)) (C.linear_map_le_lem_5 aux_sym_2202)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → AuxStruct22 C.R) (h2 ▸ h_step_14620.2.2)

end Pair

theorem aux_lem_12008 : auxDef_5419 := by
  intro hG hC N n C y hy
  refine ⟨C.aux_exists_lem hy, fun c hc => ⟨C.aux_lem_1574 hc, C.aux_iff_lem_1873 hC hc⟩,
    fun hi => ⟨fun a ha => C.mem_of_complex_lem_203 hC hi ha, C.eventually_nhds_exists_lem hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.complex_analytic_eq_lem_9 hC χ t₀ hχ (h0 ▸ hi) hF

end aux_sym_5167.AuxNs5459.AuxNs376
