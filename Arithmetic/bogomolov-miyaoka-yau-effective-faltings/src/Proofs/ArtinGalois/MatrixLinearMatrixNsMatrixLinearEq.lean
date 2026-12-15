import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4
import Proofs.MatrixLinear.MatrixLinearMatrixNsMatrixTotDegEq

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearMatrixNs

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
  {t : Ω} {X : Frame Ω F} {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}

theorem matrix_linear_eq_lem_12404 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.CoreArithmeticNs3758} {x : Place Ω F} (hx : M.Over x β) : x.suppSumProdDef 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.val_fld_4822 L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.matrix_linear_iff_lem_570 h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.matrix_linear_iff_lem_570 hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem core_arithmetic_iff_lem_306 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : IsAbsExistsPred188 X 2 b.1 q ≤ 1) (β : S.CoreArithmeticNs3758) : q * M.gen X β ^ 2 ∈ M.CoreArithmeticNs16 β := by
  have hc := (k.form.IsAbsExistsPred188 L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.val_fld_4822 L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => matrix_linear_eq_lem_12404 k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.val_le_lem_110 X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.val_le_lem_110 X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem artin_galois_mem_lem_1374 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (β : S.CoreArithmeticNs3758) : (1 : F) ∈ M.CoreArithmeticNs16 β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.artin_galois_eq_lem_1500 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem artin_galois_mem_lem_578 (k : Arithmetic2.Parshin.ArtinGaloisNs206) {β : S.CoreArithmeticNs3758} {a a' : F} (ha : a ∈ M.CoreArithmeticNs16 β) (ha' : a' ∈ M.CoreArithmeticNs16 β) :
    a - a' ∈ M.CoreArithmeticNs16 β :=
  ⟨fun x hx => x.matrix_linear_eq_lem_4472 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_482 (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [MatrixLinearNs232 Ω F] in
theorem polynomial_rings_le_lem_876 (hM : IsModel X b.1 M) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ∈ M.CoreArithmeticNs16 β) {x : Place Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.artin_galois_exists_lem_4 _))

theorem sum_mem_lem_4 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M) {β : S.CoreArithmeticNs3758} {x : Place Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.matrix_linear_iff_lem_4 k.polynomial_rings_mem_of_has_deriv_deriv_lem (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.artin_galois_mem_lem_22 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_482 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_4816
        (matrix_linear_eq_lem_12404 k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (matrix_linear_eq_lem_12404 k hB hM hs hx), ih, smul_mul_assoc,
      x.val_eq_of_prime_spectrum_ideal_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem _ (matrix_linear_eq_lem_12404 k hB hM (hq j) hx)]

theorem polynomial_rings_ne_zero_of_matrix_abs_lem (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M) {P : Finset S.CoreArithmeticNs3758}
    (hP : Arithmetic2.Parshin.CoreArithmeticStruct400 X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    CoreArithmeticNs3662.AbelianHeightsNs22 b.1 (IsAbsExistsPred188 X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, zmodDef_48⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.val_fld_4822 L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.val_le_lem_110 X 3 i₀ s₃ = 0 := by simp [ComplexAnalyticNs64.val_le_lem_110, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply zmodDef_48
    rw [hg, (hM.core_arithmetic_eq_zero_lem_196 _ 0 (by simp)).2 (by simp)]
    exact (P₀.matrix_linear_iff_lem_4 k.polynomial_rings_mem_of_has_deriv_deriv_lem (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.IsAbsExistsPred188 L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [ComplexAnalyticNs64.val_le_lem_110, div_eq_mul_inv]

theorem val_le_lem_2 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M)
    (h_step_hyp_7594 : CoreArithmeticNs3662.AbelianHeightsNs22 b.1 (IsAbsExistsPred188 X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.CoreArithmeticNs3758}
    {x : Place Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ IsAbsExistsPred188 X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := h_step_hyp_7594
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 q (hs ▸ hq)
  rw [sum_mem_lem_4 k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact polynomial_rings_le_lem_876 hM (core_arithmetic_iff_lem_306 k hB hM (hfR i) (hf.apply i).le β) hx

theorem polynomial_rings_le_lem_14 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M)
    (h_step_hyp_7594 : CoreArithmeticNs3662.AbelianHeightsNs22 b.1 (IsAbsExistsPred188 X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.CoreArithmeticNs3758}
    {x x' : Place Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ IsAbsExistsPred188 X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (val_le_lem_2 k hB hM h_step_hyp_7594 hq hx) (val_le_lem_2 k hB hM h_step_hyp_7594 hq hx'))

theorem core_arithmetic_eq_lem_258 (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (hM : IsModel X b.1 M) {P : Finset S.CoreArithmeticNs3758}
    (hP : Arithmetic2.Parshin.CoreArithmeticStruct400 X b.1 M P) : ∀ β ∈ P, S.matrix_linear_eq_lem_3368 β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, core_arithmetic_eq_lem_15176⟩ := hP.free β hβ
  have coreArithmeticDef_2740 : β ∈ S.convexMeasureDef_14 := hP.sub hβ
  have coeff_ne_zero_of_val_lem : S.matrix_linear_eq_lem_3368 β ≠ β := by
    unfold MatrixLinearNs2202.convexMeasureDef_14 at coreArithmeticDef_2740
    exact (Set.Finite.mem_toFinset _).1 coreArithmeticDef_2740
  have h1 := core_arithmetic_eq_lem_15176 β hβ
  have h2 := core_arithmetic_eq_lem_15176 (S.matrix_linear_eq_lem_3368 β) hβ'
  simp only [↓reduceIte] at h1
  simp only [coeff_ne_zero_of_val_lem, ↓reduceIte] at h2
  rw [(k.model.val_fld_974 L Ω F t hB X b S M hM.pre β coreArithmeticDef_2740).1, neg_sq] at h2
  have h3 := hM.combinatorics_graph_eq_lem_5750 b.2.1 (core_arithmetic_iff_lem_306 k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem finrank_lt_of_deg_lem (k : Arithmetic2.Parshin.ArtinGaloisNs206) (hg : 2 ≤ genus Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : SchemesCurvesNs8 Ω F).deg_ne_lem = 0 := by simp [SchemesCurvesNs8.deg_ne_lem]
  have hK := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2456 Ω F X
  have hd := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3828 Ω F ((2 : ℤ) • X.K + 0) (by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hK, h0]
    have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hK, h0] at hR
  have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearMatrixNs
