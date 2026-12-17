module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem15
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq50
public import Proofs.NumberField.NumberFieldPlaceDerivationEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def aux_sym_2394 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (aux_sym_104 θ lam y) :=
  aux_sym_296 S θ lam y j l / aux_sym_296 S θ lam y j b + ((ε : ℕ) : gen (aux_sym_104 θ lam y))

theorem alg_hom_aeval_mem_of_intermediate_field_lem (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (aux_sym_104 θ lam y) :=
  sum_mem fun a _ => mul_mem (aux_mem_lem_2130 S θ lam y _)
    (AuxNs4535.aux_sym_8037 (gen (aux_sym_104 θ lam y)).toSubalgebra (aux_sym_5914 S θ lam y hθ)
      (fun m => (div_mem (aux_mem_lem_107 S θ lam y _) (aux_mem_lem_107 S θ lam y _) : _ ∈ gen (aux_sym_104 θ lam y))) _)

def intermediateFieldDef_41 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (aux_sym_104 θ lam y) :=
  ⟨_, alg_hom_aeval_mem_of_intermediate_field_lem S θ lam y hθ j b i l⟩

def intermediateFieldAlgHomDef_3 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (aux_sym_104 θ lam y) :=
  ⟨algebraMap S.k C θ, aux_sym_5914 S θ lam y hθ θ⟩

def aux_sym_1582 (ia : Fin p × Fin S.ω.g) : gen (aux_sym_104 θ lam y) :=
  ⟨algebraMap S.E C (lam ia), aux_mem_lem_2130 S θ lam y ia⟩

open Classical in
def aux_sym_2772 : Finset (gen (aux_sym_104 θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => aux_sym_2394 S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def auxDef_8630 {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (u : Fin d → gen (aux_sym_104 θ lam y)) : gen (aux_sym_104 θ lam y) :=
  (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).aux_sym_10671 u

open Classical in
def frames {d : ℕ} (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y)))) :
    Finset (Fin d → gen (aux_sym_104 θ lam y)) :=
  (Fintype.piFinset fun _ => aux_sym_2772 S θ lam y).filter fun β => (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).aux_sym_10671 β ≠ 0

open Classical in
def aux_sym_77 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y)))) :
    Finset (gen (aux_sym_104 θ lam y)) :=
  aux_sym_2772 S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      intermediateFieldDef_41 S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (aux_sym_104 θ lam y)))⁻¹) ∪ {intermediateFieldAlgHomDef_3 S θ lam y hθ} ∪
    (Finset.univ.image (aux_sym_1582 S θ lam y)) ∪
    (frames S θ lam y aux_sym_1508).image (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).aux_sym_10671

def intermediateFieldOptionDef_2 {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (intermediateFieldAlgHomDef_3 S θ lam y hθ)) fun ia => z.val (aux_sym_1582 S θ lam y ia)

def prodDef_31 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem sum_prod_eq_of_intermediate_field_lem (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, aux_sym_2394 S θ lam y j b l (ε l) ≠ 0) :
    aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J = ((n j : gen (aux_sym_104 θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, intermediateFieldDef_41 S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)))) *
        auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y)) → gen (aux_sym_104 θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (aux_sym_296 S θ lam y j₀ l)
  have aux_sym_1930 : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have h_step_16362 : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))),
      (∀ t : gen (aux_sym_104 θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.aux_sym_42 a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ aux_sym_1930]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, algHomAevalSumDef, aux_sym_296, AuxNs3590.aux_sym_42, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (aux_sym_104 θ lam y) := fun l =>
    div_mem (aux_mem_lem_107 S θ lam y _) (aux_mem_lem_107 S θ lam y _)
  have aux_sym_2202 : ∀ l, (⟨_, hx l⟩ : gen (aux_sym_104 θ lam y)) = aux_sym_296 S θ lam y j l / aux_sym_296 S θ lam y j b := fun l =>
    Subtype.ext (by simp [aux_sym_296])
  let ℓ : Fin (S.r + 1) → gen (aux_sym_104 θ lam y) := fun l => aux_sym_2394 S θ lam y j b l (ε l)
  let h_step_5883 : Fin p → Fin (S.r + 1) → gen (aux_sym_104 θ lam y) := fun i l =>
    intermediateFieldDef_41 S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (aux_sym_104 θ lam y))⁻¹ * ∑ l, intermediateFieldDef_41 S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [AuxNs2516.aux_eq_lem_7168 S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (aux_sym_104 θ lam y)) hE h h_step_16362 j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have h_step_12338 : ∀ i (D : Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))) l,
      h_step_5883 i l * (D (ℓ l) / ℓ l) = intermediateFieldDef_41 S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, aux_sym_2394, hε0 l hl, aux_sym_2202]
      simp only [h_step_5883, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, aux_sym_2394, aux_sym_2202]
      simp only [h_step_5883, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (aux_sym_104 θ lam y))⁻¹ * ∑ l, h_step_5883 i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (h_step_12338 i D l).symm)
  exact AuxNs2516.matrix_det_eq_of_derivation_lem_16 aux_sym_1508 h _ h_step_5883 ℓ hh J

end AuxNs3019.AuxNs3294.AuxNs6077
