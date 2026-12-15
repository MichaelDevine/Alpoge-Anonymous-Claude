import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.MatrixLinear.ESubmoduleExists78
import Proofs.LinearRecurrence.ArtinGaloisNs896LinearRecurrenceMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix NumberField Module
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 CoreArithmeticNs3798 PolynomialRingsNs8 MatrixLinearNs932)

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def matrixAbsMatrixDef (y : Matrix κ κ R) : Matrix (Option κ) (Option κ) R := fun a b =>
  match a, b with
  | some a, some b => y a b
  | none, none => 1
  | _, _ => 0

lemma matrix_lt_lem_128 (y z : Matrix κ κ R) : matrixAbsMatrixDef (y * z) = matrixAbsMatrixDef y * matrixAbsMatrixDef z := by
  ext a b
  cases a <;> cases b <;> simp [matrixAbsMatrixDef, Matrix.mul_apply, Fintype.sum_option]

lemma matrix_lt_lem_120 : matrixAbsMatrixDef (1 : Matrix κ κ R) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [matrixAbsMatrixDef, Matrix.one_apply]

lemma polynomial_rings_eq_of_matrix_lem_26 {S : Type} [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    matrixAbsMatrixDef (y.map f) = (matrixAbsMatrixDef y).map f := by
  ext a b
  cases a <;> cases b <;> simp [matrixAbsMatrixDef]

end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixProdMatrixDef_4 (k : ℕ) (Y : Matrix ι ι R) : Matrix (Fin k → ι) (Fin k → ι) R := fun a b => ∏ t, Y (a t) (b t)

lemma matrix_eq_lem_2670 (k : ℕ) (Y Z : Matrix ι ι R) : matrixProdMatrixDef_4 k (Y * Z) = matrixProdMatrixDef_4 k Y * matrixProdMatrixDef_4 k Z := by
  ext a b
  simp only [matrixProdMatrixDef_4, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma matrix_eq_lem_2708 (k : ℕ) : matrixProdMatrixDef_4 k (1 : Matrix ι ι R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [matrixProdMatrixDef_4, Matrix.one_apply]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Matrix.one_apply, ht])

lemma polynomial_rings_eq_of_matrix_lem_188 {S : Type} [CommRing S] (f : R →+* S) (k : ℕ) (Y : Matrix ι ι R) :
    matrixProdMatrixDef_4 k (Y.map f) = (matrixProdMatrixDef_4 k Y).map f := by
  ext a b
  simp [matrixProdMatrixDef_4, map_prod]

lemma polynomial_rings_eq_of_matrix_lem_180 (k : ℕ) (Y : Matrix ι ι R) (x x' : ι) (p q : Fin k → ι) :
    matrixProdMatrixDef_4 (k + 1) Y (Fin.cons x p) (Fin.cons x' q) = Y x x' * matrixProdMatrixDef_4 k Y p q := by
  simp [matrixProdMatrixDef_4, Fin.prod_univ_succ]

end

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def IsMatrixSumMatrixExistsPred (k : ℕ) (f : Matrix κ κ R → R) : Prop :=
  ∃ w : (Fin k → Option κ) → (Fin k → Option κ) → R, ∀ y, f y = ∑ p, ∑ q, w p q * matrixProdMatrixDef_4 k (matrixAbsMatrixDef y) p q

lemma matrix_eq_lem_288 (k : ℕ) : IsMatrixSumMatrixExistsPred k (fun _ : Matrix κ κ R => 0) :=
  ⟨fun _ _ => 0, fun y => by simp⟩

lemma polynomial_rings_eq_of_matrix_lem_52 {k : ℕ} {f g : Matrix κ κ R → R} (hf : IsMatrixSumMatrixExistsPred k f) (hg : IsMatrixSumMatrixExistsPred k g) :
    IsMatrixSumMatrixExistsPred k (fun y => f y + g y) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  refine ⟨fun p q => w p q + w' p q, fun y => ?_⟩
  dsimp only
  rw [hw y, hw' y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma polynomial_rings_eq_of_matrix_lem_42 {k : ℕ} (c : R) {f : Matrix κ κ R → R} (hf : IsMatrixSumMatrixExistsPred k f) :
    IsMatrixSumMatrixExistsPred k (fun y => c * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun p q => c * w p q, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma matrix_sum_eq_lem_166 (k : ℕ) : IsMatrixSumMatrixExistsPred k (fun _ : Matrix κ κ R => 1) := by
  refine ⟨fun p q => if p = (fun _ => none) ∧ q = (fun _ => none) then 1 else 0, fun y => ?_⟩
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq', matrixProdMatrixDef_4, matrixAbsMatrixDef]

omit [Fintype κ] in
lemma polynomial_rings_prop_of_sum_lem_20 {M : Type} [AddCommMonoid M] [Fintype κ] {k : ℕ} (F : (Fin (k + 1) → Option κ) → M) :
    ∑ P, F P = ∑ x, ∑ p : Fin k → Option κ, F (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ => Option κ).sum_comp, Fintype.sum_prod_type]
  rfl

lemma polynomial_rings_eq_of_matrix_lem_164 {k : ℕ} (u v : Option κ) {f : Matrix κ κ R → R} (hf : IsMatrixSumMatrixExistsPred k f) :
    IsMatrixSumMatrixExistsPred (k + 1) (fun y => matrixAbsMatrixDef y u v * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun P Q => if P 0 = u ∧ Q 0 = v then w (Fin.tail P) (Fin.tail Q) else 0, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  symm
  rw [polynomial_rings_prop_of_sum_lem_20]
  have : ∀ (x : Option κ) (p : Fin k → Option κ), (∑ Q, (if (Fin.cons x p : Fin (k + 1) → Option κ) 0 = u ∧ Q 0 = v
      then w (Fin.tail (Fin.cons x p : Fin (k + 1) → Option κ)) (Fin.tail Q) else 0) *
      matrixProdMatrixDef_4 (k + 1) (matrixAbsMatrixDef y) (Fin.cons x p) Q) =
      if x = u then ∑ q, w p q * (matrixAbsMatrixDef y u v * matrixProdMatrixDef_4 k (matrixAbsMatrixDef y) p q) else 0 := by
    intro x p
    rw [polynomial_rings_prop_of_sum_lem_20]
    simp only [Fin.cons_zero, Fin.tail_cons, polynomial_rings_eq_of_matrix_lem_180]
    by_cases hx : x = u
    · subst hx
      simp only [true_and, if_true]
      rw [Finset.sum_eq_single v]
      · simp only [if_true]
        try exact Finset.sum_congr rfl fun q _ => by ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    · simp [hx]
  simp only [this]
  rw [Finset.sum_eq_single u]
  · simp only [if_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma abs_eq_of_matrix_lem {j k : ℕ} (hjk : j ≤ k) {f : Matrix κ κ R → R} (hf : IsMatrixSumMatrixExistsPred j f) : IsMatrixSumMatrixExistsPred k f := by
  induction k, hjk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    have := polynomial_rings_eq_of_matrix_lem_164 (none : Option κ) none ih
    simpa [matrixAbsMatrixDef] using this

lemma polynomial_rings_eq_of_matrix_lem_44 {j : ℕ} (a : κ × κ) (b : ℕ) {f : Matrix κ κ R → R} (hf : IsMatrixSumMatrixExistsPred j f) :
    IsMatrixSumMatrixExistsPred (j + b) (fun y => y a.1 a.2 ^ b * f y) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have := polynomial_rings_eq_of_matrix_lem_164 (some a.1) (some a.2) ih
    rw [← add_assoc]
    convert this using 2 with y
    simp [matrixAbsMatrixDef, pow_succ]
    ring

lemma matrix_eq_lem_146 (α : κ × κ →₀ ℕ) :
    IsMatrixSumMatrixExistsPred (α.sum fun _ e => e) (fun y : Matrix κ κ R => α.prod fun x e => y x.1 x.2 ^ e) := by
  induction α using Finsupp.induction with
  | zero => simpa using matrix_sum_eq_lem_166 (R := R) (κ := κ) 0
  | single_add a b f ha hb ih =>
    have h := polynomial_rings_eq_of_matrix_lem_44 (R := R) a b ih
    have hs : ((Finsupp.single a b + f).sum fun _ e => e) = (f.sum fun _ e => e) + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, add_comm]
    rw [hs]
    convert h using 2 with y
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]

lemma mvpoly_poly_matrix_eq_lem_16 (k : ℕ) (P : MvPolynomial (κ × κ) R) (hP : P.totalDegree ≤ k) :
    IsMatrixSumMatrixExistsPred k (fun y : Matrix κ κ R => MvPolynomial.eval (fun x => y x.1 x.2) P) := by
  have key : ∀ s : Finset (κ × κ →₀ ℕ), s ⊆ P.support →
      IsMatrixSumMatrixExistsPred k (fun y : Matrix κ κ R => ∑ α ∈ s, P.coeff α * α.prod fun x e => y x.1 x.2 ^ e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using matrix_eq_lem_288 (R := R) (κ := κ) k
    | insert a s ha ih =>
      intro hs
      have h1 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      have IsPolyCoeffNatDegLePred6 : (a.sum fun _ e => e) ≤ k :=
        (MvPolynomial.le_totalDegree (hs (Finset.mem_insert_self a s))).trans hP
      have h2 := polynomial_rings_eq_of_matrix_lem_42 (P.coeff a) (abs_eq_of_matrix_lem IsPolyCoeffNatDegLePred6 (matrix_eq_lem_146 (R := R) a))
      have := polynomial_rings_eq_of_matrix_lem_52 h2 h1
      convert this using 2 with y
      rw [Finset.sum_insert ha]
  convert key P.support subset_rfl using 2 with y
  rw [MvPolynomial.eval_eq]
  rfl

end

section
variable {l : ℕ} [Fact l.Prime]

lemma matrix_norm_le_lem_22 {ι : Type} [DecidableEq ι] (a b : ι) : ‖(1 : Matrix ι ι ℚ_[l]) a b‖ ≤ 1 := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

lemma matrix_norm_le_lem_18 {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (Y : Matrix ι ι ℚ_[l]) (hY : ∀ p q, ‖Y p q - (1 : Matrix ι ι ℚ_[l]) p q‖ ≤ r) (k : ℕ) :
    ∀ a b, ‖matrixProdMatrixDef_4 k Y a b - (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) a b‖ ≤ r := by
  induction k with
  | zero =>
    intro a b
    have : a = b := Subsingleton.elim a b
    subst this
    simp [matrixProdMatrixDef_4, hr0]
  | succ k ih =>
    intro a b
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, polynomial_rings_eq_of_matrix_lem_180]
    have matrix_linear_le_lem_796 : (1 : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℚ_[l]) (Fin.cons (a 0) (Fin.tail a))
        (Fin.cons (b 0) (Fin.tail b)) =
        (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0) * (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b) := by
      simp only [Matrix.one_apply, Fin.cons_inj]
      by_cases h1 : a 0 = b 0 <;> by_cases h2 : Fin.tail a = Fin.tail b <;> simp [h1, h2]
    rw [matrix_linear_le_lem_796]
    have hx := hY (a 0) (b 0)
    have hT := ih (Fin.tail a) (Fin.tail b)
    set x := Y (a 0) (b 0)
    set T := matrixProdMatrixDef_4 k Y (Fin.tail a) (Fin.tail b)
    set u := (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0)
    set v := (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b)
    have hu : ‖u‖ ≤ 1 := matrix_norm_le_lem_22 _ _
    have core_arithmetic_eq_lem_15176 : ‖v‖ ≤ 1 := matrix_norm_le_lem_22 _ _
    have val_fld_5822 : ‖T‖ ≤ 1 := by
      have : T = (T - v) + v := by ring
      rw [this]
      exact (Padic.nonarchimedean _ _).trans (max_le (hT.trans hr) core_arithmetic_eq_lem_15176)
    have : x * T - u * v = (x - u) * T + u * (T - v) := by ring
    rw [this]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg (x - u), norm_nonneg T]
    · rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg (T - v)]

lemma matrix_norm_le_lem_8 {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr0 : 0 ≤ r) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖y a b - (1 : Matrix κ κ ℚ_[l]) a b‖ ≤ r) :
    ∀ p q, ‖matrixAbsMatrixDef y p q - (1 : Matrix (Option κ) (Option κ) ℚ_[l]) p q‖ ≤ r := by
  intro p q
  cases p <;> cases q
  · simp [matrixAbsMatrixDef, hr0]
  · simp [matrixAbsMatrixDef, hr0]
  · simp [matrixAbsMatrixDef, hr0]
  · simpa [matrixAbsMatrixDef, Matrix.one_apply] using hy _ _

end

def matrixSumMatrixDef_38 {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) (Z : Matrix (Fin n) (Fin n) R) : R :=
  ∑ P, ∑ Q, W P Q * Z P Q

def matrixDef_546 {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R →ₗ[R] R where
  toFun := matrixSumMatrixDef_38 W
  map_add' Z Z' := by simp only [matrixSumMatrixDef_38, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r Z := by
    simp only [matrixSumMatrixDef_38, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

section
variable {l : ℕ} [Fact l.Prime]

lemma polynomial_rings_prop_of_matrix_lem_2 {n c : ℕ}
    (hc : ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
      (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
      ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
        (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0)
    {G : Type} [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l]) (i : ℚ_[l] →+* ℂ) (W : Fin n → Fin n → ℂ)
    (G₂ : Subgroup G) (s : G) (hG₂ : G₂.Normal)
    (hw : ∃ g ∈ G₂, matrixSumMatrixDef_38 W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0) :
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
      (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧
      ∀ g ∈ N, matrixSumMatrixDef_38 W ((ϱ (s * g₁ * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0 := by
  obtain ⟨g, hg, hz⟩ := hw
  letI : Module ℚ_[l] ℂ := Module.compHom ℂ i
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (a : ℚ_[l]) (z : ℂ), a • z = i a * z := fun a z => rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ_[l] ℂ,
      φ (matrixSumMatrixDef_38 W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz ((Module.forall_dual_apply_eq_zero_iff ℚ_[l] _).1 h)
  set a : Fin n → Fin n → ℚ_[l] := fun P Q => φ (W P Q) with ha
  have h_step_hyp_9100 : ∀ Z : Matrix (Fin n) (Fin n) ℤ_[l],
      φ (matrixSumMatrixDef_38 W (Z.map (i.comp PadicInt.Coe.ringHom))) = ∑ P, ∑ Q, (Z P Q : ℚ_[l]) * a P Q := by
    intro Z
    simp only [matrixSumMatrixDef_38, map_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.map_apply, mul_comm]
    have : (i.comp PadicInt.Coe.ringHom) (Z P Q) * W P Q = (Z P Q : ℚ_[l]) • W P Q := (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _).symm
    rw [this, map_smul, smul_eq_mul]
  have h_le_hyp_8874 : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P Q, ‖(l : ℚ_[l]) ^ K * a P Q‖ ≤ 1 := by
    set A : ℝ := ∑ P, ∑ Q, ‖a P Q‖ + 1 with h_step_hyp_60346
    have h_ne_zero_hyp_1368 : 0 ≤ ∑ P, ∑ Q, ‖a P Q‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA : 0 < A := by rw [h_step_hyp_60346]; linarith
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hA) h_le_hyp_8874
    refine ⟨K, fun P Q => ?_⟩
    have h_le_hyp_12114 : ‖a P Q‖ ≤ A := by
      have h1 : ‖a P Q‖ ≤ ∑ Q', ‖a P Q'‖ :=
        Finset.single_le_sum (f := fun Q' => ‖a P Q'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Q)
      have h2 : ∑ Q', ‖a P Q'‖ ≤ ∑ P', ∑ Q', ‖a P' Q'‖ :=
        Finset.single_le_sum (f := fun P' => ∑ Q', ‖a P' Q'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
      rw [h_step_hyp_60346]; linarith
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ K * ‖a P Q‖ ≤ (1 / A) * A := mul_le_mul hK.le h_le_hyp_12114 (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  let cf : Fin n → Fin n → ℤ_[l] := fun P Q => ⟨(l : ℚ_[l]) ^ K * a P Q, hK P Q⟩
  let ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l] :=
    { toFun := fun Z => ∑ P, ∑ Q, Z P Q * cf P Q
      map_add' := fun Z Z' => by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hξ : ∀ Z, ((ξ Z : ℤ_[l]) : ℚ_[l]) =
      (l : ℚ_[l]) ^ K * φ (matrixSumMatrixDef_38 W (Z.map (i.comp PadicInt.Coe.ringHom))) := by
    intro Z
    rw [h_step_hyp_9100, Finset.mul_sum]
    show PadicInt.Coe.ringHom (∑ P, ∑ Q, Z P Q * cf P Q) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [map_mul]
    show (Z P Q : ℚ_[l]) * ((l : ℚ_[l]) ^ K * a P Q) = _
    ring
  have h_eq_hyp_1922 : (l : ℚ_[l]) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have h_ne_zero_hyp_416 : ∀ Z, ξ Z ≠ 0 ↔ φ (matrixSumMatrixDef_38 W (Z.map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    intro Z
    constructor
    · intro h h'
      apply h
      have : ((ξ Z : ℤ_[l]) : ℚ_[l]) = 0 := by rw [hξ, h', mul_zero]
      exact Subtype.ext (this.trans PadicInt.coe_zero.symm)
    · intro h h'
      apply h
      have := hξ Z
      rw [h'] at this
      simp only [PadicInt.coe_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left h_eq_hyp_1922
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hc G ϱ ξ G₂ s hG₂ ⟨g, hg, (h_ne_zero_hyp_416 _).2 hφ⟩
  refine ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, fun g' hg' hΨ => ?_⟩
  exact (h_ne_zero_hyp_416 _).1 (core_arithmetic_eq_lem_23628 g' hg') (by rw [hΨ, map_zero])

end

lemma polynomial_rings_eq_zero_of_matrix_lem {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hadj : ∀ g (m : ℕ), 0 < m → ρ g ∈ Algebra.adjoin ℂ {ρ g ^ m}) (W : Fin n → Fin n → ℂ)
    (H : Subgroup G) [H.Normal] (hH : H.index ≠ 0) (x : G)
    (h0 : ∀ h ∈ H, matrixSumMatrixDef_38 W (ρ (x * h)) = 0) : ∀ g, matrixSumMatrixDef_38 W (ρ (x * g)) = 0 := by
  intro g
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := matrixDef_546 W ∘ₗ LinearMap.mulLeft ℂ (ρ x)
  have hΦ : ∀ Y, Φ Y = matrixSumMatrixDef_38 W (ρ x * Y) := fun Y => rfl
  have hm : 0 < H.index := Nat.pos_of_ne_zero hH
  have deriv_coeff_nat_deg_le_lem_6 : ∀ t : ℕ, Φ ((ρ g ^ H.index) ^ t) = 0 := by
    intro t
    rw [hΦ, ← map_pow, ← map_pow, ← map_mul]
    exact h0 _ (H.pow_mem (H.pow_index_mem g) t)
  have hmem := hadj g H.index hm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp0⟩ := hmem
  have hp : Polynomial.aeval (ρ g ^ H.index) p = ρ g := hp0
  have : Φ (ρ g) = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range, map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smul, deriv_coeff_nat_deg_le_lem_6, smul_zero]
  rwa [hΦ, ← map_mul] at this

section
variable (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ)

def matrixCardDef (R : Type) [CommRing R] :
    Matrix κ κ R →* Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) R where
  toFun y := (matrixProdMatrixDef_4 D (matrixAbsMatrixDef y)).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  map_one' := by
    rw [matrix_lt_lem_120, matrix_eq_lem_2708, Matrix.submatrix_one_equiv]
  map_mul' y z := by
    rw [matrix_lt_lem_128, matrix_eq_lem_2670]
    exact (Matrix.submatrix_mul_equiv (matrixProdMatrixDef_4 D (matrixAbsMatrixDef y)) (matrixProdMatrixDef_4 D (matrixAbsMatrixDef z))
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm (Fintype.equivFin _).symm).symm

variable {κ D}

lemma polynomial_rings_eq_of_matrix_lem_178 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    (matrixCardDef κ D R y).map f = matrixCardDef κ D S (y.map f) := by
  simp only [matrixCardDef, MonoidHom.coe_mk, OneHom.coe_mk, polynomial_rings_eq_of_matrix_lem_26, polynomial_rings_eq_of_matrix_lem_188, Matrix.submatrix_map]

lemma norm_le_of_matrix_prime_lem_10 {l : ℕ} [Fact l.Prime] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖(y - 1) a b‖ ≤ r) : ∀ P Q, ‖(matrixCardDef κ D ℚ_[l] y - 1) P Q‖ ≤ r := by
  intro P Q
  have h1 : (1 : Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) ℚ_[l]) P Q =
      (1 : Matrix (Fin D → Option κ) (Fin D → Option κ) ℚ_[l]) ((Fintype.equivFin _).symm P)
        ((Fintype.equivFin _).symm Q) := by
    rw [← Matrix.submatrix_one_equiv (Fintype.equivFin (Fin D → Option κ)).symm]
    rfl
  rw [Matrix.sub_apply, h1]
  exact matrix_norm_le_lem_18 r hr0 hr1 _ (matrix_norm_le_lem_8 r hr0 y (fun a b => by rw [← Matrix.sub_apply]; exact hy a b)) D _ _

end

theorem MvpolyPolyMatrixStruct20 (hD : E.IsMatrixPrimeExistsPred6)
    (h_step_hyp_44056 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m →
        g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m}) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
    (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
    (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
    (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
      (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧
      ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0 := by
  intro κ _ _ l _ d s
  obtain ⟨c, hc⟩ := hD (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_le_hyp_8874 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_lt_hyp_468 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_le_hyp_10708 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_le_hyp_8874
  have h_step_hyp_1538 : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_le_hyp_10708) (matrix_norm_le_lem_22 a b))
  let h_matrix_hyp_30 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_step_hyp_1538 g a b⟩ : ℤ_[l])
  have h_diff_hyp : ∀ g, (h_matrix_hyp_30 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let h_matrix_hyp_60 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := h_matrix_hyp_30
      map_one' := hinj (by
        show (h_matrix_hyp_30 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_diff_hyp, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (h_matrix_hyp_30 (g * h)).map _ = (h_matrix_hyp_30 g * h_matrix_hyp_30 h).map _
        rw [h_diff_hyp, map_mul, Matrix.map_mul, h_diff_hyp, h_diff_hyp]) }
  have IsConvexMeasureExistsPred82 : ∀ g, (h_matrix_hyp_60 g).map PadicInt.Coe.ringHom = ϱ g := h_diff_hyp
  let h_step_hyp_29182 : G →* _ := (matrixCardDef κ (s * d) ℤ_[l]).comp h_matrix_hyp_60
  let h_step_hyp_48196 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp h_step_hyp_29182
  have h_step_hyp_26342 : ∀ g, (h_step_hyp_29182 g).map PadicInt.Coe.ringHom = matrixCardDef κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (matrixCardDef κ (s * d) ℤ_[l] (h_matrix_hyp_60 g)).map _ = _
    rw [polynomial_rings_eq_of_matrix_lem_178, IsConvexMeasureExistsPred82]
  have h_mem_hyp_3336 : ∀ g, h_step_hyp_48196 g = (matrixCardDef κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (h_step_hyp_29182 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_step_hyp_26342, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_step_hyp_48196 g ∈ Algebra.adjoin ℂ {h_step_hyp_48196 g ^ m} := by
    intro g m hm
    rw [h_mem_hyp_3336]
    refine h_step_hyp_44056 _ l i _ (norm_le_of_matrix_prime_lem_10 _ (by positivity) h_le_hyp_10708 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((matrixCardDef κ (s * d) ℚ_[l]).comp ϱ)
  have h_eq_hyp_7032 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = matrixSumMatrixDef_38 W (h_step_hyp_48196 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := mvpoly_poly_matrix_eq_lem_16 (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_mem_hyp_3336, polynomial_rings_eq_of_matrix_lem_178]
    refine h1.trans ?_
    simp only [matrixSumMatrixDef_38]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [matrixCardDef]
  have IsPolyCoeffNatDegLePred6 : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have card_le_lem_1152 : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_le_hyp_2188⟩ := h_eq_hyp_7032 _ (IsPolyCoeffNatDegLePred6 S)
      have hFg : matrixSumMatrixDef_38 WF (h_step_hyp_48196 g) ≠ 0 := by
        rw [← h_le_hyp_2188, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, prop_fld_854, -, -, h_le_hyp_9180⟩ := polynomial_rings_prop_of_matrix_lem_2 hc h_step_hyp_29182 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_step_hyp_28792 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at prop_fld_854
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨CoreArithmeticNs300, h_le_hyp_7042⟩ := h_eq_hyp_7032 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, matrixSumMatrixDef_38 CoreArithmeticNs300 (h_step_hyp_48196 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := polynomial_rings_eq_zero_of_matrix_lem h_step_hyp_48196 hadj CoreArithmeticNs300 N h_step_hyp_28792 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← h_le_hyp_7042] at this
        exact hg' this
      obtain ⟨h, hh, coeff_ne_zero_of_val_lem⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | h_mem_hyp_1524
      · rwa [h_le_hyp_7042]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_le_hyp_2188]
          exact h_le_hyp_9180 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' h_mem_hyp_1524
  obtain ⟨subsetLogPrice, hgs⟩ := card_le_lem_1152 Finset.univ
  obtain ⟨WF, h_le_hyp_2188⟩ := h_eq_hyp_7032 _ (IsPolyCoeffNatDegLePred6 Finset.univ)
  haveI := hG₂
  have h_le_hyp_11646 : ∃ h₀ ∈ G₂, matrixSumMatrixDef_38 WF (h_step_hyp_48196 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := polynomial_rings_eq_zero_of_matrix_lem h_step_hyp_48196 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * subsetLogPrice)
    rw [mul_inv_cancel_left, ← h_le_hyp_2188, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := polynomial_rings_prop_of_matrix_lem_2 hc h_step_hyp_29182 i WF G₂ g₀ hG₂ h_le_hyp_11646
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_step_hyp_47216
    apply h5 g hg
    intro P Q'
    have h_step_hyp_47996 := norm_le_of_matrix_prime_lem_10 (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_le_hyp_8874)
      (ϱ g) (fun a b => (h_step_hyp_47216 a b).le) P Q'
    have hcoe : (((h_step_hyp_29182 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (matrixCardDef κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_step_hyp_26342]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((h_step_hyp_29182 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact h_step_hyp_47996
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_le_hyp_2188]
      exact core_arithmetic_eq_lem_23628 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)

theorem matrix_eq_lem_1504 (hN : IsAbelianHeightsExistsPred2) : MvpolyPolyMatrixStruct6 :=
  MvpolyPolyMatrixStruct20 E.submodule_exists_lem_78 (fun n l _ i g hg hu m hm =>
    (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm)

theorem polynomial_rings_eq_lem_3946 : MvpolyPolyMatrixStruct6 := matrix_eq_lem_1504 linear_recurrence_eq_lem_364
