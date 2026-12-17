import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def numberFieldPlaceMvpolyDef_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, aux_sym_2211 (G.coeff i) ≤ B) → b ≠ 0 → auxDef_426 G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      auxDef_426 (aux_sym_4519 (j : 𝓞 F) G) num den ≠ 0 ∧ auxDef_426 (aux_sym_4519 (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, aux_sym_2211 ((aux_sym_4519 (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, aux_sym_4157.ht ((a : F) / b) - finrank ℚ F * aux_sym_7133 F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      aux_sym_2211 num ≤ aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F + Real.log (finrank ℚ F + q + 1) ∧
      aux_sym_2211 den ≤ aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * aux_sym_7133 F

def numberFieldMvpolyPolyDef_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → auxDef_426 G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, aux_sym_2211 (G.coeff i) ≤ B') →
    ∃ (h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_54303 ≠ 0 ∧
      u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303 ∧
      aux_sym_2211 h_step_54303 ≤ 8 * q ^ 2 * (B' + 1)

def numberFieldDef_80 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, aux_sym_2211 (G.coeff i) ≤ B) → b ≠ 0 → auxDef_426 G a b ≠ 0 → ∃ R : AuxNs5792 F r, R.aux_sym_8606 q G a b B

def AuxNs5622 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : AuxNs5792 F r), R.aux_sym_8606 q G a b B →
    ∀ i, eval (R.aux_sym_2772 G K') (aux_sym_282 (𝓞 F) r K' (R.aux_sym_198 G) R.fld_1189 R.aux_sym_8073 R.fld_1899 i) = 0

def AuxNs4149 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : AuxNs5792 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.aux_sym_8606 q G a b B →
  (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b) →
    (∀ i, aux_sym_2211 ((R.aux_sym_198 G).coeff i) ≤ auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)) ∧
    r * aux_sym_17 R.fld_1189 ≤ auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    aux_sym_17 R.aux_sym_8073 ≤ auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    aux_sym_17 R.fld_1899 ≤ auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    aux_sym_2211 (R.aux_decl_251 G) ≤ auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    R.num ≠ 0 ∧ R.aux_decl_251 G ≠ 0 ∧
    aux_sym_2211 R.num ≤ aux_sym_4157.ht ((a : F) / b) + auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    aux_sym_2211 R.den ≤ aux_sym_4157.ht ((a : F) / b) + auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    finrank ℚ F * (aux_sym_4157.ht ((a : F) / b) - auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)) ≤
      aux_sym_17 (Algebra.norm ℤ R.num)

def numberFieldMvpolyFinrankDef_103 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : AuxNs5792 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.aux_sym_8606 q G a b B →
  (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b) →
    0 ≤ aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F ∧
    aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F ≤
      q * aux_sym_4157.ht ((a : F) / b) + auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B) ∧
    aux_sym_2211 R.beta ≤ (q * aux_sym_4157.ht ((a : F) / b) - aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F +
      auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)) / r ∧
    aux_sym_2211 (R.aux_sym_42 G * R.zeta ^ r) ≤
      aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F + auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)

def numberFieldMvpolyFinrankDef_32 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : AuxNs5792 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.aux_sym_8606 q G a b B →
  (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b) →
    finrank ℚ F * (K' * (aux_sym_4157.ht ((a : F) / b) - auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)) +
      (1 - 2 / (r : ℝ)) * (aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F) - mvpolyFinrankIdealDef_2 q G a b -
      auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)) ≤ aux_sym_17 (Algebra.norm ℤ (R.num ^ K' * R.aux_sym_5421))

def numberFieldMvpolyFinrankDef_115 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : AuxNs5792 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.aux_sym_8606 q G a b B →
  (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b) →
    ∀ x, aux_sym_2211 (R.aux_sym_2772 G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * aux_sym_4157.ht ((a : F) / b)

def AuxNs4324 : Prop :=
  numberFieldPlaceFinrankDef_33 → numberFieldPlaceFinrankDef_81 → AuxNs5858 → AuxNs4181 → numberFieldMvpolyLogDef_3 → auxDef_4380 → numberFieldPlaceMvpolyDef_18
def AuxNs1327 : Prop := AuxNs4395 → mvpolyPolyDef_28 → numberFieldPolyAlgHomDef_2 → numberFieldMvpolyPolyDef_19
def AuxNs5835 : Prop := numberFieldPlaceMvpolyDef_18 → numberFieldMvpolyPolyDef_19 → AuxNs4181 → mvpolyDef_58 → AuxNs4851 → numberFieldMvpolyDef_2 →
  numberFieldFinrankLogDef_116 → AuxNs1212 → AuxStruct11 → numberFieldFinrankIdealDef → numberFieldDef_80
def AuxNs1059 : Prop := AuxNs1152 → auxDef_4380 → numberFieldMvpolyFinrankDef_103
def AuxNs5218 : Prop := auxDef_4380 → numberFieldMvpolyFinrankDef_32
def AuxNs4885 : Prop := AuxNs1152 → auxDef_4380 → numberFieldMvpolyFinrankDef_115

end aux_sym_5167.AuxNs477
