import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class CoreArithmeticNs104 {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : CoreArithmeticStruct386
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] CoreArithmeticNs104.alg CoreArithmeticNs104.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K}

theorem val_iff_lem_12 (L : Type) [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct386) (r : ∀ q : ℚ, (q : K) ∈ W) : CoreArithmeticNs104 W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem val_iff_lem {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem core_arithmetic_mem_lem_386 {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ tendsto_eq_lem_112 R f :=
  isIntegral_algebraMap (x := (⟨_, core_arithmetic_iff_lem_466 h⟩ : gen R {f}))

theorem core_arithmetic_mem_lem_604 {R : Subring K} {f : L} : f ∈ tendsto_eq_lem_112 R f :=
  isIntegral_algebraMap (x := (⟨_, witt_subspace_mem_lem_370 rfl⟩ : gen R {f}))

theorem val_lt_lem_296 {U : ValuationSubring L} (h : WittSubspaceWeightNs2 W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← val_iff_lem, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : CoreArithmeticNs104 W] {f x y : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}

instance (V : Comp2 L W) : CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem artin_galois_eq_lem_6438 (h : ConvexMeasureNs1152 K V.V x) : Transcendental (ResidueField W) (V.zmodZmodDef x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem artin_galois_eq_lem_3492 (b : MatrixLinearNs118 L W) : WittSubspaceWeightNs2 W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem artin_galois_iff_lem_572 (b : MatrixLinearNs118 L W) (x : L) : ¬ ConvexMeasureNs1152 K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem schemes_curves_iff_lem_180 : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem val_iff_lem_170 : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem val_iff_lem_78 : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, val_iff_lem, schemes_curves_iff_lem_180, ← not_lt (a := b.ring.valuation x), val_iff_lem_170,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem artin_galois_eq_lem_7096 (Q : CoreArithmeticNs226 K L) : WittSubspaceWeightNs2 W (SchemesCurvesStruct118 W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem artin_galois_iff_lem_888 (Q : CoreArithmeticNs226 K L) (x : L) : ¬ ConvexMeasureNs1152 K (SchemesCurvesStruct118 W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem val_iff_lem_454 {Q : CoreArithmeticNs226 K L} : x ∈ SchemesCurvesStruct118 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem val_lt_lem_74 {Q : CoreArithmeticNs226 K L} (h : Q.1 x < 1) : (SchemesCurvesStruct118 W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.artin_galois_iff_lem_356 h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem artin_galois_iff_lem_62 : (tot_deg_sum_prod_exists_lem W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem submodule_iff_lem_4 : x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f ↔ ∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem val_exists_lem_148 : x ∈ tendsto_eq_lem_112 W.toSubring f ↔ (∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V := by
  rw [← submodule_iff_lem_4 (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem val_iff_lem_46 (hV : V ∈ tot_deg_sum_prod_exists_lem W f) (h : x ∈ tendsto_eq_lem_112 W.toSubring f) : x ∈ V.V := ((val_exists_lem_148 hf).1 h).2 V hV

theorem val_iff_lem_444 (hU : WittSubspaceWeightNs2 W U) (h : f ∈ U) :
    x ∈ core_arithmetic_eq_lem_236 W f U ↔ ∃ s ∈ tendsto_eq_lem_112 W.toSubring f, U.valuation s = 1 ∧ s * x ∈ tendsto_eq_lem_112 W.toSubring f :=
  (H.h.val_fld_5898 K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem artin_galois_le_lem_180 (hU : WittSubspaceWeightNs2 W U) (h : f ∈ U) : tendsto_eq_lem_112 W.toSubring f ≤ core_arithmetic_eq_lem_236 W f U := fun x hx =>
  (val_iff_lem_444 hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem log_height_finrank_log_le_lem (hU : WittSubspaceWeightNs2 W U) (h : x ∈ core_arithmetic_eq_lem_236 W f U) : x ∈ U := (H.h.val_fld_5898 K L W H.rat f hf U hU).2.2.1 h

theorem core_arithmetic_mem_of_val_lem_8 (hU : WittSubspaceWeightNs2 W U) (h : x ∈ core_arithmetic_eq_lem_236 W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U :=
  (H.h.val_fld_5898 K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem core_arithmetic_iff_lem_874 (hU : WittSubspaceWeightNs2 W U) : core_arithmetic_eq_lem_236 W f⁻¹ U = core_arithmetic_eq_lem_236 W f U := (H.h.val_fld_5898 K L W H.rat f hf U hU).2.1

theorem artin_galois_lt_lem_514 (hU : WittSubspaceWeightNs2 W U) (hU' : WittSubspaceWeightNs2 W U') (e : core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U') (h : x ∈ core_arithmetic_eq_lem_236 W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.val_fld_5898 K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem artin_galois_eq_lem_1960 (hU : WittSubspaceWeightNs2 W U) (hU' : WittSubspaceWeightNs2 W U') (e : core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U') (h : x ∈ core_arithmetic_eq_lem_236 W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (val_iff_lem.2 (log_height_finrank_log_le_lem hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (artin_galois_lt_lem_514 hf hU' hU e.symm (e ▸ h) c).ne h')

theorem artin_galois_le_lem_2730 (hU : WittSubspaceWeightNs2 W U) (hU' : WittSubspaceWeightNs2 W U') (e : core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U') (h : f ∈ U) : f ∈ U' :=
  log_height_finrank_log_le_lem hf hU' (e ▸ artin_galois_le_lem_180 hf hU h core_arithmetic_mem_lem_604)

theorem artin_galois_le_lem_3622 (h : f ∈ b.ring) (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) : b.2.1 (b.1.zmodZmodDef x) ≤ 1 :=
  (schemes_curves_iff_lem_180.1 (log_height_finrank_log_le_lem hf (artin_galois_eq_lem_3492 b) (artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) h hx))).2

omit hf in
theorem artin_galois_eq_lem_8572 (h : x ∈ V.V) (a : W) :
    V.zmodZmodDef (x - algebraMap K L a) = V.zmodZmodDef x - algebraMap _ _ (residue W a) := by
  rw [V.core_arithmetic_eq_lem_7778 h ((V.above _).2 a.2), V.val_iff_lem_208]

omit hf in
theorem mvpoly_poly_eq_lem_198 (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := schemes_curves_iff_lem_180.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.zmodZmodDef x))
  exact ⟨a, val_iff_lem_170.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [artin_galois_eq_lem_8572 h1, e]; exact b.2.schemes_curves_le_lem_178 h2⟩⟩

theorem schemes_curves_ne_zero_lem_78 (h : f ∈ b.ring) (e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f) (hx : x ∈ b.core_arithmetic_eq_lem_236 f) :
    b.2.ev (b.1.zmodZmodDef x) = b'.2.ev (b'.1.zmodZmodDef x) := by
  have m := log_height_finrank_log_le_lem hf (artin_galois_eq_lem_3492 b) hx
  have m' := log_height_finrank_log_le_lem hf (artin_galois_eq_lem_3492 b') (show x ∈ b'.core_arithmetic_eq_lem_236 f from e ▸ hx)
  obtain ⟨a, ha⟩ := mvpoly_poly_eq_lem_198 m
  have ha' := artin_galois_lt_lem_514 hf (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e
    (sub_mem hx (artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) h (core_arithmetic_mem_lem_386 a.2))) ha
  have h1 := (val_iff_lem_170.1 ha).2
  have h2 := (val_iff_lem_170.1 ha').2
  rw [artin_galois_eq_lem_8572 (schemes_curves_iff_lem_180.1 m).1] at h1
  rw [artin_galois_eq_lem_8572 (schemes_curves_iff_lem_180.1 m').1] at h2
  rw [b.2.mvpoly_poly_eq_lem_994 h1, b'.2.mvpoly_poly_eq_lem_994 h2]

theorem matrix_linear_ne_zero_of_val_lem (h : f ∈ b.ring) (e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f) (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) (hy : y ∈ tendsto_eq_lem_112 W.toSubring f)
    (hu : b.2.1 (b.1.zmodZmodDef y) = 1) : b.2.ev (b.1.zmodZmodDef x / b.1.zmodZmodDef y) = b'.2.ev (b'.1.zmodZmodDef x / b'.1.zmodZmodDef y) := by
  have x1 := artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) h hx
  have core_arithmetic_le_lem_1694 := artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) h hy
  have u1 := val_iff_lem_78.2 ⟨(schemes_curves_iff_lem_180.1 (log_height_finrank_log_le_lem hf (artin_galois_eq_lem_3492 b) core_arithmetic_le_lem_1694)).1, hu⟩
  have core_arithmetic_eq_lem_20322 := (val_iff_lem_78.1 (artin_galois_eq_lem_1960 hf (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e core_arithmetic_le_lem_1694 u1)).2
  rw [← b.1.core_arithmetic_eq_lem_23342 (schemes_curves_iff_lem_180.1 (log_height_finrank_log_le_lem hf (artin_galois_eq_lem_3492 b) x1)).1 (b.1.val_iff_lem_198.1 fun c => by simp [c] at hu),
    ← b'.1.core_arithmetic_eq_lem_23342 (schemes_curves_iff_lem_180.1 (log_height_finrank_log_le_lem hf (artin_galois_eq_lem_3492 b') (show x ∈ b'.core_arithmetic_eq_lem_236 f from e ▸ x1))).1
      (b'.1.val_iff_lem_198.1 fun c => by simp [c] at core_arithmetic_eq_lem_20322), div_eq_mul_inv]
  exact schemes_curves_ne_zero_lem_78 hf h e (mul_mem x1 (core_arithmetic_mem_of_val_lem_8 hf (artin_galois_eq_lem_3492 b) core_arithmetic_le_lem_1694 u1))

theorem tensorLiouvilleDef_6 (x0 : x ≠ 0) (hx : ∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ tendsto_eq_lem_112 W.toSubring f := by
  choose a ha using fun V : Comp2 L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (artin_galois_iff_lem_62 (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (val_exists_lem_148 hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← val_iff_lem, map_div₀, ha, ← map_div₀, ← map_div₀, val_iff_lem, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem artin_galois_lt_of_card_lem (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) (h : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ tendsto_eq_lem_112 W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, ⟨V, hV, e⟩, m⟩ := tensorLiouvilleDef_6 (W := W) hf x0 ((val_exists_lem_148 hf).1 hx).1
  have := (val_lt_lem_296 V.above).1 (e ▸ (V.coeff_iff_lem_18 (val_iff_lem_46 hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
