import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2458

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def shift (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) : Derivation ℤ F F :=
  a - θ • X.D.restrictScalars ℤ

theorem coeff_eq_lem_938 (a : Derivation ℤ F F) (X : Frame Ω F) (θ f : F) :
    shift a X θ f = a f - θ * X.D f := by
  simp [shift]

def mvpolyPolyDerivDef_50 (X : Frame Ω F) (e : F) : Derivation ℤ F F := e • X.D.restrictScalars ℤ

theorem deriv_sum_eq_of_mvpoly_poly_lem_102 (X : Frame Ω F) (e f : F) : mvpolyPolyDerivDef_50 X e f = e * X.D f := by
  simp [mvpolyPolyDerivDef_50]

theorem sum_le_lem_1106 (X : Frame Ω F) (e : F) (c : Ω) : mvpolyPolyDerivDef_50 X e (algebraMap Ω F c) = 0 := by
  simp [deriv_sum_eq_of_mvpoly_poly_lem_102]

theorem artin_galois_eq_lem_7886 (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) (c : Ω) :
    shift a X θ (algebraMap Ω F c) = a (algebraMap Ω F c) := by
  simp [coeff_eq_lem_938]

theorem abs_eq_zero_lem_174 (a : Derivation ℤ F F) (X : Frame Ω F) {p : F} (hp : X.D p ≠ 0) :
    shift a X (a p / X.D p) p = 0 := by
  rw [coeff_eq_lem_938, div_mul_cancel₀ _ hp, sub_self]

theorem artin_galois_le_lem_706 {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F} (hl : ConvexMeasureNs256 d a) {b : Valuation Ω ℝ≥0}
    (hd : ∀ c, b (d c) ≤ b c) {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c) (X : Frame Ω F)
    (θ : F) (c : Ω) : w (shift a X θ (algebraMap Ω F c)) ≤ b c := by
  rw [artin_galois_eq_lem_7886, hl c, hw]
  exact hd c

theorem artin_galois_le_lem_2816 {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (X : Frame Ω F) (e : F) (c : Ω) :
    w (mvpolyPolyDerivDef_50 X e (algebraMap Ω F c)) ≤ b c := by
  rw [sum_le_lem_1106, map_zero]
  exact zero_le

theorem artin_galois_le_lem_48 {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {p q : F} {c : Ω} (hc0 : c ≠ 0) (hpq : p * q = algebraMap Ω F c) (δ : Derivation ℤ F F)
    (hc : w (δ (algebraMap Ω F c)) ≤ b c) (hp : w (δ p) ≤ w p) : w (δ q) ≤ w q := by
  have h0 : p * q ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  have e : p * δ q = δ (algebraMap Ω F c) - q * δ p := by
    rw [← hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : w p * w (δ q) ≤ w p * w q := by
    rw [← map_mul, e]
    refine (Valuation.map_sub _ _ _).trans (max_le (hc.trans ?_) ?_)
    · rw [← hw, ← hpq, map_mul]
    · rw [map_mul, mul_comm (w p)]
      exact mul_le_mul_right hp _
  exact le_of_mul_le_mul_left h1 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)))

theorem artin_galois_ne_lem_18 {K : Type} [Field K] [Algebra L K] [MatrixLinearNs232 L K] (hC : LinearRecurrenceNs64) (P : Place L K) {g : K}
    (h : P.nat_deg_exists_lem g = 1) (c : L) : g ≠ algebraMap L K c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.artin_galois_eq_zero_lem_4] at h
    exact absurd h (by norm_num)
  · rw [hC.val_fld_270 L K P c hc] at h
    exact absurd h (by norm_num)

theorem artin_galois_ne_zero_lem_218 {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {b : Valuation Ω ℝ≥0} (hM : CoreArithmeticNs2878 b M) {β : S.CoreArithmeticNs3758}
    (hn : β ∈ S.convexMeasureDef_14) : ∃ c : Ω, M.par β ≠ 0 ∧ (M.par β)⁻¹ = M.par (S.matrix_linear_eq_lem_3368 β) * algebraMap Ω F c := by
  obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
  have h0 : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  refine ⟨c⁻¹, left_ne_zero_of_mul h0, ?_⟩
  rw [map_inv₀, ← hpq, mul_inv, ← mul_assoc, mul_comm (M.par (S.matrix_linear_eq_lem_3368 β)), mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]

omit [Algebra L Ω] in
theorem schemes_curves_prop_lem_1224 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (X : Frame Ω F) (a : Derivation ℤ F F) (β : S.CoreArithmeticNs3758)
    (hD : X.D (M.par β) ≠ 0) (θ : F) :
    (a (M.par β) / X.D (M.par β) - θ) / M.gen X β =
      shift a X θ (M.par β) / (if β ∈ S.convexMeasureDef_14 then M.par β else 1) := by
  rw [ComplexAnalyticNs64.gen, coeff_eq_lem_938, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hD]

variable [MatrixLinearNs232 Ω F] {t : Ω}

theorem artin_galois_prop_lem_964 (hC : LinearRecurrenceNs64) (y : Place Ω F) {z : F} (hz : y.nat_deg_exists_lem z = 1) (δ : Derivation ℤ F F)
    (e : Derivation ℤ Ω Ω) (he : ∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) (h : y.suppSumProdDef 0 (δ z))
    {o : F} (ho : y.suppSumProdDef 0 o) : y.suppSumProdDef 0 (δ o) := by
  have hk := (hC.val_fld_568 Ω F y z δ e hz he).1.2 ((hC.val_fld_892 Ω F y _).2 h)
  exact (hC.val_fld_892 Ω F y _).1 (hk o ((hC.val_fld_892 Ω F y o).2 ho))

theorem sumDef_16 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) (δ : Derivation ℤ F F) (hc : ∀ c, M.v β.1 (δ (algebraMap Ω F c)) ≤ b.1 c)
    (hp : M.v β.1 (δ (M.par β)) ≤ 1) (g : F) : M.v β.1 (δ g) ≤ M.v β.1 g := by
  have hG := ((k.model.vertex L Ω F t hB X b S M hM β.1).1 (M.par β) (hM.par β).1.2.1
    (fun c => artin_galois_ne_lem_18 k.polynomial_rings_mem_of_has_deriv_deriv_lem β.2 (hM.par β).2.1 c)).1
  exact (k.matrix_linear_dvd_of_ideal_prime_lem L Ω F t hB b (M.v β.1) (M.par β) hG).2.1 δ hc hp g

theorem artin_galois_le_lem_1728 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) (δ : Derivation ℤ F F)
    (hc : ∀ i c, M.v i (δ (algebraMap Ω F c)) ≤ b.1 c) (h1 : M.v β.1 (δ (M.par β)) ≤ 1)
    (h2 : β ∈ S.convexMeasureDef_14 → M.v (S.matrix_linear_eq_lem_3368 β).1 (δ (M.par β)) ≤ M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β)) {o : F}
    (ho : o ∈ M.CoreArithmeticNs16 β) : M.v β.1 (δ o) ≤ 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 (δ o) ≤ 1 := by
  refine ⟨(sumDef_16 k hB X b hM β δ (hc _) h1 o).trans ho.2.1, ?_⟩
  by_cases hn : β ∈ S.convexMeasureDef_14
  · obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
    have hq : M.v (S.matrix_linear_eq_lem_3368 β).1 (δ (M.par (S.matrix_linear_eq_lem_3368 β))) ≤ 1 :=
      (artin_galois_le_lem_48 (hM.ext _) hc0 hpq δ (hc _ c) (h2 hn)).trans (hM.par (S.matrix_linear_eq_lem_3368 β)).1.2.1
    exact (sumDef_16 k hB X b hM (S.matrix_linear_eq_lem_3368 β) δ (hc _) hq o).trans ho.2.2
  · have e : S.matrix_linear_eq_lem_3368 β = β := S.core_arithmetic_iff_lem_156.1 hn
    rw [e]
    exact (sumDef_16 k hB X b hM β δ (hc _) h1 o).trans ho.2.1

theorem artin_galois_eq_lem_7942 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) {x : Place Ω F} (hx : M.Over x β) :
    x.nat_deg_exists_lem (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 :=
  ((k.model.coord L Ω F t hB X b S M hM β).1 x hx).2

theorem artin_galois_ne_zero_lem_510 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) : X.D (M.par β) ≠ 0 := by
  obtain ⟨x, hx⟩ := (k.coreArithmeticDef_8 hB X hM).core_arithmetic_le_of_exp_norm_lem β
  have h := X.matrix_linear_ne_zero_lem_434 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2134 x
    (artin_galois_eq_lem_7942 k hB X b hM β hx)
  simpa using h

theorem artin_galois_exists_lem_830 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) (a : Derivation ℤ F F) :
    ∃ f, ∀ i, M.v i (shift a X f (M.z i)) ≤ 1 := by
  have hz : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.model.vertex L Ω F t hB X b S M hM i).2.2
  have hw : ∀ i, M.v i (X.D (M.z i)) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hz i)
  have := S.pos
  let s : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i => (M.v i (X.D (M.z i)))⁻¹
  have hs : 0 < s := (Finset.lt_inf'_iff _).2 fun i _ => inv_pos.2 (zero_lt_iff.2 (hw i))
  have hM' := k.coreArithmeticDef_8 hB X hM
  obtain ⟨f, hf⟩ := k.approx L Ω F b.1 (k.artin_galois_eq_lem_106 hB b) S.ι M.v hM.inj (fun i => ⟨hM.ext i, hM'.group i⟩)
    (fun i => a (M.z i) / X.D (M.z i)) s hs
  refine ⟨f, fun i => ?_⟩
  have e : shift a X f (M.z i) = X.D (M.z i) * (a (M.z i) / X.D (M.z i) - f) := by
    rw [coeff_eq_lem_938, mul_sub, mul_div_cancel₀ _ (hz i)]
    ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc M.v i (X.D (M.z i)) * M.v i (f - a (M.z i) / X.D (M.z i))
      ≤ M.v i (X.D (M.z i)) * s := mul_le_mul_right (hf i).le _
    _ ≤ M.v i (X.D (M.z i)) * (M.v i (X.D (M.z i)))⁻¹ :=
      mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ i)) _
    _ = 1 := mul_inv_cancel₀ (hw i)

end ArtinGaloisNs2458

open ArtinGaloisNs2458 in
theorem artin_galois_le_lem_2190 : IsMatrixLinearEqPred1326 := by
  intro k _ L Ω F _ _ _ _ _ _ t hB X b S M hM d a hl hd
  have h_coeff_eq_hyp_48 : ∀ θ i c, M.v i (shift a X θ (algebraMap Ω F c)) ≤ b.1 c :=
    fun θ i c => artin_galois_le_lem_706 hl hd (hM.ext i) X θ c
  have matrix_linear_ne_zero_lem_686 : ∀ e i c, M.v i (mvpolyPolyDerivDef_50 X e (algebraMap Ω F c)) ≤ b.1 c := fun e i c => artin_galois_le_lem_2816 X e c
  have hD : ∀ β, X.D (M.par β) ≠ 0 := artin_galois_ne_zero_lem_510 k hB X b hM
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := artin_galois_exists_lem_830 k hB X b hM a
    have key : ∀ i g, M.v i (shift a X f g) ≤ M.v i g := fun i g =>
      (k.matrix_linear_dvd_of_ideal_prime_lem L Ω F t hB b (M.v i) (M.z i) (k.model.vertex L Ω F t hB X b S M hM i).2.1).2.1 _
        (h_coeff_eq_hyp_48 f i) (hf i) g
    refine ⟨f, fun β => ?_⟩
    rw [schemes_curves_prop_lem_1224 M X a β (hD β)]
    have fin : ∀ i, M.v i (M.par β) ≤ 1 →
        M.v i (shift a X f (M.par β) / (if β ∈ S.convexMeasureDef_14 then M.par β else 1)) ≤ 1 := by
      intro i hi
      split_ifs with hn
      · obtain ⟨c, hp0, -⟩ := artin_galois_ne_zero_lem_218 hM hn
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0))).2 (key i _)
      · rw [div_one]
        exact (key i _).trans hi
    exact ⟨fin _ (hM.par β).1.2.1, fin _ (hM.par β).1.2.2⟩
  · intro y hy
    have hz : y.nat_deg_exists_lem y.polynomial_rings_exists_lem_18 = 1 := y.matrix_linear_exists_lem_1188 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3306
    have hDz : X.D y.polynomial_rings_exists_lem_18 ≠ 0 :=
      X.matrix_linear_ne_zero_lem_434 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2134 y hz
    have hk : y.suppSumProdDef 0 (shift a X (a y.polynomial_rings_exists_lem_18 / X.D y.polynomial_rings_exists_lem_18) (M.par β)) :=
      artin_galois_prop_lem_964 k.polynomial_rings_mem_of_has_deriv_deriv_lem y hz _ d (fun c => by rw [artin_galois_eq_lem_7886, hl])
        (by rw [abs_eq_zero_lem_174 a X hDz]; exact y.matrix_linear_le_lem_2294 0) ((hM.par β).1.1 y hy)
    rw [← neg_sub, neg_div, schemes_curves_prop_lem_1224 M X a β (hD β)]
    apply y.matrix_linear_eq_lem_9004 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308
    split_ifs with hn
    · obtain ⟨c, -, hinv⟩ := artin_galois_ne_zero_lem_218 hM hn
      have hq : y.suppSumProdDef 0 (M.par (S.matrix_linear_eq_lem_3368 β)) := (hM.par (S.matrix_linear_eq_lem_3368 β)).1.1 y (M.core_arithmetic_iff_lem_572.2 hy)
      rw [div_eq_mul_inv, hinv]
      simpa only [add_zero] using
        y.matrix_linear_le_lem_176 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 hk (y.matrix_linear_le_lem_176 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 hq (y.artin_galois_eq_lem_1500 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 c))
    · rwa [div_one]
  · intro o ho
    have h_step_hyp_15138 := hD β
    have matrix_linear_eq_lem_8968 : ∀ (δ : Derivation ℤ F F) (e : Derivation ℤ Ω Ω),
        (∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) →
        (∀ x, M.Over x β → x.suppSumProdDef 0 (δ (M.par β))) → ∀ x, M.Over x β → x.suppSumProdDef 0 (δ o) := by
      intro δ e he h x hx
      refine artin_galois_prop_lem_964 k.polynomial_rings_mem_of_has_deriv_deriv_lem x (artin_galois_eq_lem_7942 k hB X b hM β hx) δ e he ?_ (ho.1 x hx)
      rw [map_sub, he]
      exact x.matrix_linear_eq_lem_4472 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_482 (h x hx) (x.artin_galois_eq_lem_1500 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 _)
    have hg : mvpolyPolyDerivDef_50 X (M.gen X β) (M.par β) = if β ∈ S.convexMeasureDef_14 then M.par β else 1 := by
      rw [deriv_sum_eq_of_mvpoly_poly_lem_102, ComplexAnalyticNs64.gen, div_mul_cancel₀ _ h_step_hyp_15138]
    rw [← coeff_eq_lem_938, ← deriv_sum_eq_of_mvpoly_poly_lem_102]
    refine ⟨⟨matrix_linear_eq_lem_8968 _ d (fun c => by rw [artin_galois_eq_lem_7886, hl])
        (fun x _ => by rw [abs_eq_zero_lem_174 a X h_step_hyp_15138]; exact x.matrix_linear_le_lem_2294 0),
      artin_galois_le_lem_1728 k hB X b hM β _ (h_coeff_eq_hyp_48 _) (by rw [abs_eq_zero_lem_174 a X h_step_hyp_15138, map_zero]; exact zero_le_one)
        (fun _ => by rw [abs_eq_zero_lem_174 a X h_step_hyp_15138, map_zero]; exact zero_le) ho⟩,
      ⟨matrix_linear_eq_lem_8968 _ 0 (fun c => by rw [sum_le_lem_1106]; simp) (fun x hx => ?_),
      artin_galois_le_lem_1728 k hB X b hM β _ (matrix_linear_ne_zero_lem_686 _) ?_ (fun hn => by rw [hg]; simp [hn]) ho⟩⟩
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.1 x hx
      · simpa using x.artin_galois_eq_lem_1500 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 (1 : Ω)
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.2.1
      · simp

end Arithmetic2.Parshin.ArtinGaloisNs2
