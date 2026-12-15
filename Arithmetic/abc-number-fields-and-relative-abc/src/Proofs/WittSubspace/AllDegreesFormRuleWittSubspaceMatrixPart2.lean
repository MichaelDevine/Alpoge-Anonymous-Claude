import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_prop_of_matrix_coeff_lem {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (WittSubspaceNs46 p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : IsFrame w := by
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem zmod_eq_of_matrix_coeff_lem {A : Type} (v : A → WittSubspaceNs46 p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of fun (_ : Unit) => v) :=
  witt_subspace_prop_of_matrix_coeff_lem _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem witt_subspace_eq_zero_of_coeff_lem_4 (x : WittSubspaceNs46 p) (h : x.coeff 0 = 0) : (p : WittSubspaceNs46 p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : WittSubspaceNs46 p) ^ k * b, by ring⟩

private theorem convex_measure_eq_lem_3700 (n : ℕ) (x : WittSubspaceNs46 p) : ∃ t : ℕ → AlgClosureLoc6 p,
    (p : WittSubspaceNs46 p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := witt_subspace_eq_zero_of_coeff_lem_4 (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c) +
          (p : WittSubspaceNs46 p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : WittSubspaceNs46 p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : WittSubspaceNs46 p) ^ (n + 1) * z := by rw [hz]; ring

section ConvexMeasureNs1754
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def sumDef_170 (a : A) (k : J → A) (s : J → WittSubspaceNs46 p) (l : A) : WittSubspaceNs46 p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def matrixDef_822 (k : J → A) (s : J → WittSubspaceNs46 p) (b : Fin N × J) : A ⊕ (Fin N × J) → WittSubspaceNs46 p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def matrixDef_660 (a : A) (k : J → A) (s : J → WittSubspaceNs46 p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (WittSubspaceNs46 p) :=
  Matrix.of fun α => α.elim (Sum.elim (sumDef_170 a k s) 0) (matrixDef_822 k s)

private def matrixDef_874 (a : A) (k : J → A) (s : J → WittSubspaceNs46 p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (WittSubspaceNs46 p) :=
  Matrix.of fun α => α.elim (Sum.elim (sumDef_170 a k s) 0 - ∑ j ∈ t, matrixDef_822 k s (i, j)) fun j =>
      matrixDef_822 k s (i, j)

private def matrixSumZmodDef_8 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → WittSubspaceNs46 p}

omit [Fintype J] in
private theorem coeff_eq_zero_lem_40 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (matrixDef_822 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [matrixDef_822, h, hka _ h]
  · simp [matrixDef_822, h]

omit [DecidableEq J] in
private theorem witt_subspace_eq_zero_lem_134 (hka : ∀ j, k j = a → s j = 0) : sumDef_170 a k s a = 1 := by
  simp only [sumDef_170, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem abs_ne_lem_2 (hka : ∀ j, k j = a → s j = 0) :
    IsFrame (matrixDef_660 (N := N) a k s) := by
  refine witt_subspace_prop_of_matrix_coeff_lem _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [matrixDef_660, witt_subspace_eq_zero_lem_134 hka]
    | some b => simp [matrixDef_660, matrixDef_822]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [matrixDef_660] using coeff_eq_zero_lem_40 hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [matrixDef_660, matrixDef_822, hb]

private theorem witt_subspace_prop_lem_296 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    IsFrame (matrixDef_874 a k s i t) := by
  refine witt_subspace_prop_of_matrix_coeff_lem _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, matrixDef_822 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [matrixDef_822, h, hka _ h]
        · simp [matrixDef_822, h]
      simp [matrixDef_874, witt_subspace_eq_zero_lem_134 hka, Finset.sum_apply, this]
    | some j => simp [matrixDef_874, matrixDef_822]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [matrixDef_874] using coeff_eq_zero_lem_40 hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [matrixDef_874, matrixDef_822, hj]

private theorem witt_subspace_eq_lem_3390 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixDef_874 a k s i t).updateRow none
        (matrixDef_874 a k s i t none + ((p : WittSubspaceNs46 p) ^ 0 * -1) • matrixDef_874 a k s i t (some j)) =
      matrixDef_874 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixDef_874, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixDef_874, Matrix.updateRow_ne]

private theorem witt_subspace_eq_lem_2790 (i : Fin N) :
    matrixDef_874 a k s i Finset.univ none = fun β => ((matrixSumZmodDef_8 (J := J) a i β : ℤ) : WittSubspaceNs46 p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixDef_874, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, matrixDef_822,
      sumDef_170, matrixSumZmodDef_8]
    split_ifs <;> simp
  | inr b =>
    simp only [matrixDef_874, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, matrixDef_822,
      matrixSumZmodDef_8, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end ConvexMeasureNs1754

section Rule
variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ρ : MatrixZmodStruct10 W n} {κ : ℝ}

private def sumDef_446 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem sum_mem_lem_426 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    sumDef_446 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, sumDef_446 j₀ (e i) := by
  funext q
  simp only [sumDef_446, Finset.sum_apply]
  split_ifs <;> simp

private theorem witt_subspace_eq_lem_1756 {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    sumDef_446 j₀ (c • e) = c • sumDef_446 j₀ e := by
  funext q
  simp only [sumDef_446, Pi.smul_apply]
  split_ifs <;> simp

private theorem sum_eq_lem_704 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    sumDef_446 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, sumDef_446 j₀ (Pi.single α 1) := by
  rw [← sum_mem_lem_426]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem sum_eq_lem_182 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (sumDef_446 j₀ e x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * (sumDef_446 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [sumDef_446, Heights.matrixMatrixDef_4, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem witt_subspace_eq_zero_of_matrix_zmod_lem (hρ : MatrixSumZmodStruct8 ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hw : IsFrame w) :
    ρ E w 0 = 0 := by
  simpa [CoreArithmeticNs3666.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem sum_mem_lem_1790 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem matrix_eq_of_zmod_lem_6 (hρ : MatrixSumZmodStruct8 ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hw : IsFrame w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (sumDef_446 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [sumDef_446, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [sumDef_446, this]

private theorem sum_eq_of_matrix_zmod_lem_2 (hρ : MatrixSumZmodStruct8 ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
        (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hw : IsFrame w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (sumDef_446 j₀ e)) (ρ E w (sumDef_446 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [convex_measure_eq_lem_1876, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      sum_eq_lem_182,
    sum_eq_lem_182, sum_eq_lem_182]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem matrix_eq_of_zmod_lem_2 (hρ : MatrixSumZmodStruct8 ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → towerBound → ZMod (p ^ n)) (E : A ⊕ B → towerBound → ZMod (p ^ n))
        (h_step_hyp_30520 : ∀ l, E (.inl l) = Z l)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (hE : MatrixLinearNs1134 fun ω α => E α ω) (v : A → WittSubspaceNs46 p)
    (core_arithmetic_eq_lem_15176 : IsFrame (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have lin_indep_exists_lem : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, h_step_hyp_30520]
  have hZ' : MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [lin_indep_exists_lem] using IsConvexMeasureExistsPred82
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' core_arithmetic_eq_lem_15176
  simp only [lin_indep_exists_lem] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem matrix_sum_zmod_eq_lem_2 (hρ : MatrixSumZmodStruct8 ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (MatrixLinearNs1134 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : WittSubspaceNs46 p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : MatrixLinearNs1134 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : IsFrame (1 : Matrix Unit Unit (WittSubspaceNs46 p)) :=
    witt_subspace_prop_of_matrix_coeff_lem _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (WittSubspaceNs46 p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section ArtinGaloisNs2264
variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ρ : MatrixZmodStruct10 W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → WittSubspaceNs46 p}

private def matrixZmodDef_10 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def IsZmodEqZeroPred8 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem witt_subspace_eq_of_zmod_lem_24 (hρ : MatrixSumZmodStruct8 ζ ρ κ) (E : A ⊕ (Fin N × J) → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (matrixDef_874 a k s i t) (sumDef_446 j₀ fun _ => 1) =
        ρ E (matrixDef_874 a k s i ∅) (sumDef_446 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← witt_subspace_eq_lem_3390 i hj]
    exact hρ.wittSubspaceDef_454 E _ _ none (some j) 0 (-1) (by simp) hE
        (witt_subspace_prop_lem_296 hka i t) fun _ => le_rfl

private theorem witt_subspace_eq_of_zmod_lem_2 (hρ : MatrixSumZmodStruct8 ζ ρ κ) (E : A ⊕ (Fin N × J) → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (matrixDef_660 a k s) (sumDef_446 j₀ (matrixZmodDef_10 i)) =
      ρ E (matrixDef_874 a k s i Finset.univ) (sumDef_446 j₀ fun _ => 1) := by
  rw [witt_subspace_eq_of_zmod_lem_24 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (abs_ne_lem_2 hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, matrixDef_660, matrixDef_874]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, sumDef_446, matrixZmodDef_10]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [sumDef_446, matrixZmodDef_10, this]

private theorem integral_le_lem_12 (hρ : MatrixSumZmodStruct8 ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (matrixDef_660 a k s) (sumDef_446 j₀ (IsZmodEqZeroPred8 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixDef_660 a k s) (∑ i, sumDef_446 j₀ (matrixZmodDef_10 i)) := by
  rw [← hρ.smul _ _ _ _ hE (abs_ne_lem_2 hka), ← sum_mem_lem_426, ← witt_subspace_eq_lem_1756]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [IsZmodEqZeroPred8, matrixZmodDef_10, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [IsZmodEqZeroPred8, matrixZmodDef_10, Finset.sum_apply]

private theorem matrix_card_eq_of_zmod_lem (hρ : MatrixSumZmodStruct8 ζ ρ κ) (Z : A → towerBound → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → towerBound → ZMod (p ^ n)) (h_step_hyp_30520 : ∀ l, E (.inl l) = Z l)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω)
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => sumDef_170 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixDef_660 a k s) (sumDef_446 j₀ (IsZmodEqZeroPred8 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have core_arithmetic_eq_lem_15176 : IsFrame (Matrix.of fun _ : Unit => sumDef_170 a k s) :=
      zmod_eq_of_matrix_coeff_lem _ a (by simp [witt_subspace_eq_zero_lem_134 hka])
  rw [matrix_eq_of_zmod_lem_2 hρ Z E h_step_hyp_30520 IsConvexMeasureExistsPred82 hE _ core_arithmetic_eq_lem_15176,
    show (Matrix.of fun _ : Unit => Sum.elim (sumDef_170 a k s) (0 : Fin (N + 1) × J → WittSubspaceNs46 p)) =
      Matrix.of fun _ : Unit => matrixDef_660 a k s none from rfl,
    ← matrix_eq_of_zmod_lem_6 hρ E _ hE (abs_ne_lem_2 hka) none j₀,
        sum_eq_of_matrix_zmod_lem_2 hρ E _ hE (abs_ne_lem_2 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [IsZmodEqZeroPred8]
  field_simp
end ArtinGaloisNs2264

theorem witt_subspace_eq_lem_1578 : IsWittSubspaceEqPred1222 := by
  intro p _ _ W _ D S U lam m hU hI ok h_not_hyp_146 o ho ξ val_fld_48 hξ h_step_hyp_30254 A _ _ Z w IsConvexMeasureExistsPred82 hw _
  have hZ' : MatrixLinearNs1134 fun ω α => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω) := core_arithmetic_eq_of_zmod_lem_28 IsConvexMeasureExistsPred82 fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → WittSubspaceNs46 p := fun l => ((u⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have h_step_hyp_36568 : IsFrame (Matrix.of fun (α : Unit) l => ((u⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) * w α l) :=
    zmod_eq_of_matrix_coeff_lem w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => convex_measure_eq_lem_3700 (m + 1) (w₀ l)
  let t' : A → ℕ → AlgClosureLoc6 p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → WittSubspaceNs46 p := fun j =>
      (p : WittSubspaceNs46 p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ l, (p : WittSubspaceNs46 p) ^ (m + 1) ∣ w₀ l - sumDef_170 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, witt_subspace_eq_zero_lem_134 hka, sub_self]
      exact dvd_zero _
    · have e : sumDef_170 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t l c))]
        simp [sumDef_170, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have zmod_eq_fld_2 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => sumDef_170 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p)) IsConvexMeasureExistsPred82 hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ IsConvexMeasureExistsPred82 h_step_hyp_36568 fun _ l => polynomial_rings_prop_of_mvpoly_poly_lem_702 l)
  have zmod_eq_fld : val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => sumDef_170 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (h_step_hyp_30254.2.unit _ w _ (fun _ => ((u⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (h_step_hyp_30254.1.1.congr _ _ _ _ hZ' h_step_hyp_36568 fun _ l => (pow_dvd_pow _ (by omega)).trans (polynomial_rings_prop_of_mvpoly_poly_lem_702 l))
  rw [zmod_eq_fld_2, zmod_eq_fld]

  have key : ∀ N : ℕ, dist (val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => sumDef_170 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => sumDef_170 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.core_arithmetic_eq_lem_5888 (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82
    have hY' : MatrixLinearNs1134 fun ω α => MatrixLinearNs370.zmodZmodDef p (o + 1) (Sum.elim Z V α ω) :=
        core_arithmetic_eq_of_zmod_lem_28 hY fun _ => by omega
    have matrix_linear_mem_of_mvpoly_poly_lem_134 := abs_ne_lem_2 (N := N + 1) hka
    have d₁ := matrix_card_eq_of_zmod_lem hξ.2 Z (Sum.elim Z V) (fun _ => rfl) IsConvexMeasureExistsPred82 hY hka ⟨o, ho⟩
    have d₂ := matrix_card_eq_of_zmod_lem h_step_hyp_30254.2 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω))
      (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := integral_le_lem_12 hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := integral_le_lem_12 h_step_hyp_30254.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have statement_type_bridge : ξ (Sum.elim Z V) (matrixDef_660 a k s) (sumDef_446 ⟨o, ho⟩ (IsZmodEqZeroPred8 (N + 1))) =
        val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Sum.elim Z V α ω)) (matrixDef_660 a k s)
          (sumDef_446 (Fin.last o) (IsZmodEqZeroPred8 (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := witt_subspace_eq_zero_of_matrix_zmod_lem hξ.2 _ _ hY matrix_linear_mem_of_mvpoly_poly_lem_134
      have z₂ := witt_subspace_eq_zero_of_matrix_zmod_lem h_step_hyp_30254.2 _ _ hY' matrix_linear_mem_of_mvpoly_poly_lem_134
      beta_reduce at z₁ z₂
      refine sum_mem_lem_1790 (fun b => ξ (Sum.elim Z V) (matrixDef_660 a k s) b)
        (fun b => val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Sum.elim Z V α ω)) (matrixDef_660 a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY matrix_linear_mem_of_mvpoly_poly_lem_134) (fun b b' => h_step_hyp_30254.2.add _ _ b b' hY' matrix_linear_mem_of_mvpoly_poly_lem_134)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := witt_subspace_eq_of_zmod_lem_2 hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := witt_subspace_eq_of_zmod_lem_2 h_step_hyp_30254.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, sum_eq_lem_704, sum_eq_lem_704]
      have cf := witt_subspace_prop_lem_296 hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := witt_subspace_eq_zero_of_matrix_zmod_lem hξ.2 _ _ hY cf
      have y₂ := witt_subspace_eq_zero_of_matrix_zmod_lem h_step_hyp_30254.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine sum_mem_lem_1790 (fun b => ξ (Sum.elim Z V) (matrixDef_874 a k s i Finset.univ) b)
        (fun b => val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Sum.elim Z V α ω))
            (matrixDef_874 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => h_step_hyp_30254.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := matrix_eq_of_zmod_lem_6 hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := matrix_eq_of_zmod_lem_6 h_step_hyp_30254.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [witt_subspace_eq_lem_2790]
        have i₁ := matrix_sum_zmod_eq_lem_2 hξ.2 (Sum.elim Z V) hY (matrixSumZmodDef_8 a i) (.inl a) (by simp [matrixSumZmodDef_8])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := matrix_sum_zmod_eq_lem_2 h_step_hyp_30254.2 _ hY' (matrixSumZmodDef_8 a i) (.inl a) (by simp [matrixSumZmodDef_8])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.combinatorics_graph_eq_lem_618 ok.pf i₁.1 () ⟨o, ho⟩,
            S.combinatorics_graph_eq_lem_618 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.convex_measure_eq_zero_lem_166 (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, MatrixLinearNs370.zmod_eq_lem_752 (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : MatrixStruct46 (matrixDef_822 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [matrixDef_822], by simp [matrixDef_822, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [matrixDef_822, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [matrixDef_822, this]
        exact (h_not_hyp_146 o ho ξ val_fld_48 hξ h_step_hyp_30254 (Sum.elim Z V)
            (Matrix.of fun _ : Unit => matrixDef_822 k s (i, j)) hY
          (zmod_eq_of_matrix_coeff_lem _ (.inr (i, j)) (by simp [matrixDef_822])) leaf).symm
    rw [statement_type_bridge] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => sumDef_170 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => sumDef_170 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Sum.elim Z V α ω)) (matrixDef_660 a k s)
      (sumDef_446 (Fin.last o) (IsZmodEqZeroPred8 (N + 1)))
    have det_eq_lem_342 : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg det_eq_lem_342 d₂ d₁
  by_contra coeff_ne_zero_of_val_lem
  have hd : 0 < dist (val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => sumDef_170 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => sumDef_170 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 coeff_ne_zero_of_val_lem) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) * Fintype.card (A × Fin (m + 1))) /
      dist (val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => sumDef_170 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => sumDef_170 a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end Arithmetic2.AllDegreesForm
