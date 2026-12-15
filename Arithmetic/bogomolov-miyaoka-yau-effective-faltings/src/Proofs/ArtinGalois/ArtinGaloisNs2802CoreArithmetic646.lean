module
public import Proofs.ArtinGalois.ArtinGaloisNs2802MatrixLinearMem
public import Proofs.ArtinGalois.WittSubspaceNs418WittSubspaceEq
public import Proofs.WittSubspace.WittSubspaceNs418MatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def coreArithmeticDef_646 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (mvpolyPolyAbsDef θ lam y) :=
  core_arithmetic_nonempty_lem S θ lam y j l / core_arithmetic_nonempty_lem S θ lam y j b + ((ε : ℕ) : gen (mvpolyPolyAbsDef θ lam y))

theorem sum_mem_lem_2028 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (mvpolyPolyAbsDef θ lam y) :=
  sum_mem fun a _ => mul_mem (supp_coeff_mem_lem_16 S θ lam y _)
    (MatrixLinearNs1810.artin_galois_mem_of_mvpoly_poly_lem_90 (gen (mvpolyPolyAbsDef θ lam y)).toSubalgebra (artin_galois_mem_lem_718 S θ lam y hθ)
      (fun m => (div_mem (matrix_linear_mem_lem_104 S θ lam y _) (matrix_linear_mem_lem_104 S θ lam y _) : _ ∈ gen (mvpolyPolyAbsDef θ lam y))) _)

def artinGaloisDef_940 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (mvpolyPolyAbsDef θ lam y) :=
  ⟨_, sum_mem_lem_2028 S θ lam y hθ j b i l⟩

def artinGaloisDef_64 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (mvpolyPolyAbsDef θ lam y) :=
  ⟨algebraMap S.k C θ, artin_galois_mem_lem_718 S θ lam y hθ θ⟩

def artinGaloisDef_268 (ia : Fin p × Fin S.ω.g) : gen (mvpolyPolyAbsDef θ lam y) :=
  ⟨algebraMap S.E C (lam ia), supp_coeff_mem_lem_16 S θ lam y ia⟩

open Classical in
def IsCardAbsSumLePred2 : Finset (gen (mvpolyPolyAbsDef θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => coreArithmeticDef_646 S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def matrixDetMatrixDef_8 {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (u : Fin d → gen (mvpolyPolyAbsDef θ lam y)) : gen (mvpolyPolyAbsDef θ lam y) :=
  (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u

open Classical in
def frames {d : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y)))) :
    Finset (Fin d → gen (mvpolyPolyAbsDef θ lam y)) :=
  (Fintype.piFinset fun _ => IsCardAbsSumLePred2 S θ lam y).filter fun β => (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90 β ≠ 0

open Classical in
def mvpolyPolyCoeffDef (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y)))) :
    Finset (gen (mvpolyPolyAbsDef θ lam y)) :=
  IsCardAbsSumLePred2 S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      artinGaloisDef_940 S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (mvpolyPolyAbsDef θ lam y)))⁻¹) ∪ {artinGaloisDef_64 S θ lam y hθ} ∪
    (Finset.univ.image (artinGaloisDef_268 S θ lam y)) ∪
    (frames S θ lam y deriv_sum_eq_of_coeff_lem).image (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90

def artinGaloisDef_1500 {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (artinGaloisDef_64 S θ lam y hθ)) fun ia => z.val (artinGaloisDef_268 S θ lam y ia)

def IsSumProdLtPred {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem artin_galois_prop_of_sum_lem_6 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, coreArithmeticDef_646 S θ lam y j b l (ε l) ≠ 0) :
    mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J = ((n j : gen (mvpolyPolyAbsDef θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, artinGaloisDef_940 S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)))) *
        matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y)) → gen (mvpolyPolyAbsDef θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (core_arithmetic_nonempty_lem S θ lam y j₀ l)
  have core_arithmetic_le_lem_1142 : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have h_step_hyp_18508 : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))),
      (∀ t : gen (mvpolyPolyAbsDef θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.value_2 a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ core_arithmetic_le_lem_1142]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, sumDef_240, core_arithmetic_nonempty_lem, PolynomialRingsNs1216.value_2, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (mvpolyPolyAbsDef θ lam y) := fun l =>
    div_mem (matrix_linear_mem_lem_104 S θ lam y _) (matrix_linear_mem_lem_104 S θ lam y _)
  have matrix_linear_exists_lem_288 : ∀ l, (⟨_, hx l⟩ : gen (mvpolyPolyAbsDef θ lam y)) = core_arithmetic_nonempty_lem S θ lam y j l / core_arithmetic_nonempty_lem S θ lam y j b := fun l =>
    Subtype.ext (by simp [core_arithmetic_nonempty_lem])
  let ℓ : Fin (S.r + 1) → gen (mvpolyPolyAbsDef θ lam y) := fun l => coreArithmeticDef_646 S θ lam y j b l (ε l)
  let h_step_hyp_6730 : Fin p → Fin (S.r + 1) → gen (mvpolyPolyAbsDef θ lam y) := fun i l =>
    artinGaloisDef_940 S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (mvpolyPolyAbsDef θ lam y))⁻¹ * ∑ l, artinGaloisDef_940 S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [WittSubspaceNs418.witt_subspace_eq_lem_1528 S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (mvpolyPolyAbsDef θ lam y)) hE h h_step_hyp_18508 j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have h_abs_hyp_36 : ∀ i (D : Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))) l,
      h_step_hyp_6730 i l * (D (ℓ l) / ℓ l) = artinGaloisDef_940 S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, coreArithmeticDef_646, hε0 l hl, matrix_linear_exists_lem_288]
      simp only [h_step_hyp_6730, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, coreArithmeticDef_646, matrix_linear_exists_lem_288]
      simp only [h_step_hyp_6730, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (mvpolyPolyAbsDef θ lam y))⁻¹ * ∑ l, h_step_hyp_6730 i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (h_abs_hyp_36 i D l).symm)
  exact WittSubspaceNs418.matrix_det_prod_eq_lem_54 deriv_sum_eq_of_coeff_lem h _ h_step_hyp_6730 ℓ hh J

end Corollaries.LogCotangent.ArtinGaloisNs2802
