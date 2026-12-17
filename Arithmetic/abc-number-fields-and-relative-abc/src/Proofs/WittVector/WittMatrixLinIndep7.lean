import Proofs.WittVector.WittMatrixDet18

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime]

private theorem of_matrix_coeff_lem_2 {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (AuxNs265 p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : AuxNs564 w := by
  unfold AuxNs564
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

private theorem of_coeff_lem_14 {A : Type} (v : A → AuxNs265 p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    AuxNs564 (Matrix.of fun (_ : Unit) => v) :=
  of_matrix_coeff_lem_2 _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem of_coeff_lem_17 (x : AuxNs265 p) (h : x.coeff 0 = 0) : (p : AuxNs265 p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : AuxNs265 p) ^ k * b, by ring⟩

private theorem aux_lem_16472 (n : ℕ) (x : AuxNs265 p) : ∃ t : ℕ → aux_sym_7932 p,
    (p : AuxNs265 p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := of_coeff_lem_17 (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c) +
          (p : AuxNs265 p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : AuxNs265 p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : AuxNs265 p) ^ (n + 1) * z := by rw [hz]; ring

section AuxNs5479
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def sumDef_60 (a : A) (k : J → A) (s : J → AuxNs265 p) (l : A) : AuxNs265 p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def aux_sym_9448 (k : J → A) (s : J → AuxNs265 p) (b : Fin N × J) : A ⊕ (Fin N × J) → AuxNs265 p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def matrixOptionDef_7 (a : A) (k : J → A) (s : J → AuxNs265 p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (AuxNs265 p) :=
  Matrix.of fun α => α.elim (Sum.elim (sumDef_60 a k s) 0) (aux_sym_9448 k s)

private def matrixFinsetOptionDef (a : A) (k : J → A) (s : J → AuxNs265 p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (AuxNs265 p) :=
  Matrix.of fun α => α.elim (Sum.elim (sumDef_60 a k s) 0 - ∑ j ∈ t, aux_sym_9448 k s (i, j)) fun j =>
      aux_sym_9448 k s (i, j)

private def aux_sym_11013 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → AuxNs265 p}

omit [Fintype J] in
private theorem coeff_eq_zero_lem_7 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (aux_sym_9448 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [aux_sym_9448, h, hka _ h]
  · simp [aux_sym_9448, h]

omit [DecidableEq J] in
private theorem aux_eq_lem_7787 (hka : ∀ j, k j = a → s j = 0) : sumDef_60 a k s a = 1 := by
  simp only [sumDef_60, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem aux_lem_2802 (hka : ∀ j, k j = a → s j = 0) :
    AuxNs564 (matrixOptionDef_7 (N := N) a k s) := by
  refine of_matrix_coeff_lem_2 _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [matrixOptionDef_7, aux_eq_lem_7787 hka]
    | some b => simp [matrixOptionDef_7, aux_sym_9448]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [matrixOptionDef_7] using coeff_eq_zero_lem_7 hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [matrixOptionDef_7, aux_sym_9448, hb]

private theorem of_finset_lem_122 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    AuxNs564 (matrixFinsetOptionDef a k s i t) := by
  refine of_matrix_coeff_lem_2 _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, aux_sym_9448 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [aux_sym_9448, h, hka _ h]
        · simp [aux_sym_9448, h]
      simp [matrixFinsetOptionDef, aux_eq_lem_7787 hka, Finset.sum_apply, this]
    | some j => simp [matrixFinsetOptionDef, aux_sym_9448]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [matrixFinsetOptionDef] using coeff_eq_zero_lem_7 hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [matrixFinsetOptionDef, aux_sym_9448, hj]

private theorem of_finset_lem_379 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixFinsetOptionDef a k s i t).updateRow none
        (matrixFinsetOptionDef a k s i t none + ((p : AuxNs265 p) ^ 0 * -1) • matrixFinsetOptionDef a k s i t (some j)) =
      matrixFinsetOptionDef a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixFinsetOptionDef, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixFinsetOptionDef, Matrix.updateRow_ne]

private theorem finset_eq_lem_136 (i : Fin N) :
    matrixFinsetOptionDef a k s i Finset.univ none = fun β => ((aux_sym_11013 (J := J) a i β : ℤ) : AuxNs265 p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixFinsetOptionDef, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, aux_sym_9448,
      sumDef_60, aux_sym_11013]
    split_ifs <;> simp
  | inr b =>
    simp only [matrixFinsetOptionDef, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, aux_sym_9448,
      aux_sym_11013, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end AuxNs5479

section Rule
variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ρ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

private def nnrealDef_149 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem sum_eq_of_nnreal_finset_lem_3 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    nnrealDef_149 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, nnrealDef_149 j₀ (e i) := by
  funext q
  simp only [nnrealDef_149, Finset.sum_apply]
  split_ifs <;> simp

private theorem eq_of_nnreal_lem_256 {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    nnrealDef_149 j₀ (c • e) = c • nnrealDef_149 j₀ e := by
  funext q
  simp only [nnrealDef_149, Pi.smul_apply]
  split_ifs <;> simp

private theorem nnreal_sum_eq_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    nnrealDef_149 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, nnrealDef_149 j₀ (Pi.single α 1) := by
  rw [← sum_eq_of_nnreal_finset_lem_3]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem sum_of_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (nnrealDef_149 j₀ e x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * (nnrealDef_149 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [nnrealDef_149, AuxNs1028.aux_decl_156, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem eq_zero_of_matrix_zmod_lem_10 (hρ : MatrixZmodNnrealStruct ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (hE : AuxNs2909 fun ω α => E α ω)
    (hw : AuxNs564 w) :
    ρ E w 0 = 0 := by
  simpa [aux_sym_10020.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem sum_eq_of_nnreal_finset_lem_15 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem matrix_of_zmod_lem (hρ : MatrixZmodNnrealStruct ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (hE : AuxNs2909 fun ω α => E α ω)
    (hw : AuxNs564 w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (nnrealDef_149 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [nnrealDef_149, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [nnrealDef_149, this]

private theorem dist_sum_of_matrix_lem (hρ : MatrixZmodNnrealStruct ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
        (hE : AuxNs2909 fun ω α => E α ω)
    (hw : AuxNs564 w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (nnrealDef_149 j₀ e)) (ρ E w (nnrealDef_149 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [dist_eq_lem_34, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      sum_of_nnreal_lem,
    sum_of_nnreal_lem, sum_of_nnreal_lem]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem matrix_eq_of_zmod_nnreal_lem (hρ : MatrixZmodNnrealStruct ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (E : A ⊕ B → aux_sym_1797 → ZMod (p ^ n))
        (h_step_26938 : ∀ l, E (.inl l) = Z l)
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (hE : AuxNs2909 fun ω α => E α ω) (v : A → AuxNs265 p)
    (aux_sym_6589 : AuxNs564 (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have aux_sym_425 : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, h_step_26938]
  have hZ' : AuxNs2909 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [aux_sym_425] using aux_sym_5944
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' aux_sym_6589
  simp only [aux_sym_425] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem matrix_zmod_of_nnreal_lem_2 (hρ : MatrixZmodNnrealStruct ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (AuxNs2909 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : AuxNs265 p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : AuxNs2909 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (aux_sym_1256.aux_lem_30302 f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : AuxNs564 (1 : Matrix Unit Unit (AuxNs265 p)) :=
    of_matrix_coeff_lem_2 _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (AuxNs265 p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section AuxNs4953
variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ρ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → AuxNs265 p}

private def nnrealDef_139 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def nnrealOptionDef_4 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem of_zmod_finset_lem_19 (hρ : MatrixZmodNnrealStruct ζ ρ κ) (E : A ⊕ (Fin N × J) → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (matrixFinsetOptionDef a k s i t) (nnrealDef_149 j₀ fun _ => 1) =
        ρ E (matrixFinsetOptionDef a k s i ∅) (nnrealDef_149 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← of_finset_lem_379 i hj]
    exact hρ.aux_sym_4519 E _ _ none (some j) 0 (-1) (by simp) hE
        (of_finset_lem_122 hka i t) fun _ => le_rfl

private theorem finset_of_zmod_lem_3 (hρ : MatrixZmodNnrealStruct ζ ρ κ) (E : A ⊕ (Fin N × J) → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (matrixOptionDef_7 a k s) (nnrealDef_149 j₀ (nnrealDef_139 i)) =
      ρ E (matrixFinsetOptionDef a k s i Finset.univ) (nnrealDef_149 j₀ fun _ => 1) := by
  rw [of_zmod_finset_lem_19 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (aux_lem_2802 hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, matrixOptionDef_7, matrixFinsetOptionDef]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, nnrealDef_149, nnrealDef_139]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [nnrealDef_149, nnrealDef_139, this]

private theorem aux_sym_1080 (hρ : MatrixZmodNnrealStruct ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (matrixOptionDef_7 a k s) (nnrealDef_149 j₀ (nnrealOptionDef_4 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixOptionDef_7 a k s) (∑ i, nnrealDef_149 j₀ (nnrealDef_139 i)) := by
  rw [← hρ.smul _ _ _ _ hE (aux_lem_2802 hka), ← sum_eq_of_nnreal_finset_lem_3, ← eq_of_nnreal_lem_256]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [nnrealOptionDef_4, nnrealDef_139, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [nnrealOptionDef_4, nnrealDef_139, Finset.sum_apply]

private theorem matrix_dist_of_zmod_lem (hρ : MatrixZmodNnrealStruct ζ ρ κ) (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → aux_sym_1797 → ZMod (p ^ n)) (h_step_26938 : ∀ l, E (.inl l) = Z l)
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω)
    (hE : AuxNs2909 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => sumDef_60 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixOptionDef_7 a k s) (nnrealDef_149 j₀ (nnrealOptionDef_4 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have aux_sym_6589 : AuxNs564 (Matrix.of fun _ : Unit => sumDef_60 a k s) :=
      of_coeff_lem_14 _ a (by simp [aux_eq_lem_7787 hka])
  rw [matrix_eq_of_zmod_nnreal_lem hρ Z E h_step_26938 aux_sym_5944 hE _ aux_sym_6589,
    show (Matrix.of fun _ : Unit => Sum.elim (sumDef_60 a k s) (0 : Fin (N + 1) × J → AuxNs265 p)) =
      Matrix.of fun _ : Unit => matrixOptionDef_7 a k s none from rfl,
    ← matrix_of_zmod_lem hρ E _ hE (aux_lem_2802 hka) none j₀,
        dist_sum_of_matrix_lem hρ E _ hE (aux_lem_2802 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [nnrealOptionDef_4]
  field_simp
end AuxNs4953

theorem aux_lem_14847 : auxDef_10942 := by
  intro p _ _ W _ D S U lam m hU hI ok h_step_38439 o ho ξ aux_sym_444 hξ h_step_26704 A _ _ Z w aux_sym_5944 hw _
  have hZ' : AuxNs2909 fun ω α => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω) := of_zmod_lem_24 aux_sym_5944 fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → AuxNs265 p := fun l => ((u⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have h_step_32272 : AuxNs564 (Matrix.of fun (α : Unit) l => ((u⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p) * w α l) :=
    of_coeff_lem_14 w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => aux_lem_16472 (m + 1) (w₀ l)
  let t' : A → ℕ → aux_sym_7932 p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → AuxNs265 p := fun j =>
      (p : AuxNs265 p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have aux_sym_6874 : ∀ l, (p : AuxNs265 p) ^ (m + 1) ∣ w₀ l - sumDef_60 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, aux_eq_lem_7787 hka, sub_self]
      exact dvd_zero _
    · have e : sumDef_60 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t l c))]
        simp [sumDef_60, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have aux_sym_3282 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => sumDef_60 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p)) aux_sym_5944 hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ aux_sym_5944 h_step_32272 fun _ l => aux_sym_6874 l)
  have aux_sym_1497 : aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => sumDef_60 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (h_step_26704.2.unit _ w _ (fun _ => ((u⁻¹ : (AuxNs265 p)ˣ) : AuxNs265 p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (h_step_26704.1.1.congr _ _ _ _ hZ' h_step_32272 fun _ l => (pow_dvd_pow _ (by omega)).trans (aux_sym_6874 l))
  rw [aux_sym_3282, aux_sym_1497]

  have key : ∀ N : ℕ, dist (aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => sumDef_60 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => sumDef_60 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.aux_sym_2695 (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z aux_sym_5944 aux_sym_5944
    have hY' : AuxNs2909 fun ω α => aux_sym_1256.aux_sym_27 p (o + 1) (Sum.elim Z V α ω) :=
        of_zmod_lem_24 hY fun _ => by omega
    have aux_sym_7269 := aux_lem_2802 (N := N + 1) hka
    have d₁ := matrix_dist_of_zmod_lem hξ.2 Z (Sum.elim Z V) (fun _ => rfl) aux_sym_5944 hY hka ⟨o, ho⟩
    have d₂ := matrix_dist_of_zmod_lem h_step_26704.2 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω))
      (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := aux_sym_1080 hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := aux_sym_1080 h_step_26704.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have aux_sym_1626 : ξ (Sum.elim Z V) (matrixOptionDef_7 a k s) (nnrealDef_149 ⟨o, ho⟩ (nnrealOptionDef_4 (N + 1))) =
        aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Sum.elim Z V α ω)) (matrixOptionDef_7 a k s)
          (nnrealDef_149 (Fin.last o) (nnrealOptionDef_4 (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := eq_zero_of_matrix_zmod_lem_10 hξ.2 _ _ hY aux_sym_7269
      have z₂ := eq_zero_of_matrix_zmod_lem_10 h_step_26704.2 _ _ hY' aux_sym_7269
      beta_reduce at z₁ z₂
      refine sum_eq_of_nnreal_finset_lem_15 (fun b => ξ (Sum.elim Z V) (matrixOptionDef_7 a k s) b)
        (fun b => aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Sum.elim Z V α ω)) (matrixOptionDef_7 a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY aux_sym_7269) (fun b b' => h_step_26704.2.add _ _ b b' hY' aux_sym_7269)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := finset_of_zmod_lem_3 hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := finset_of_zmod_lem_3 h_step_26704.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, nnreal_sum_eq_lem_4, nnreal_sum_eq_lem_4]
      have cf := of_finset_lem_122 hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := eq_zero_of_matrix_zmod_lem_10 hξ.2 _ _ hY cf
      have y₂ := eq_zero_of_matrix_zmod_lem_10 h_step_26704.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine sum_eq_of_nnreal_finset_lem_15 (fun b => ξ (Sum.elim Z V) (matrixFinsetOptionDef a k s i Finset.univ) b)
        (fun b => aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Sum.elim Z V α ω))
            (matrixFinsetOptionDef a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => h_step_26704.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := matrix_of_zmod_lem hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := matrix_of_zmod_lem h_step_26704.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [finset_eq_lem_136]
        have i₁ := matrix_zmod_of_nnreal_lem_2 hξ.2 (Sum.elim Z V) hY (aux_sym_11013 a i) (.inl a) (by simp [aux_sym_11013])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := matrix_zmod_of_nnreal_lem_2 h_step_26704.2 _ hY' (aux_sym_11013 a i) (.inl a) (by simp [aux_sym_11013])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.aux_lem_3686 ok.pf i₁.1 () ⟨o, ho⟩,
            S.aux_lem_3686 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.aux_eq_lem_2411 (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (aux_sym_9676 U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, aux_sym_1256.zmod_eq_lem_170 (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : aux_decl_654 (aux_sym_9448 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [aux_sym_9448], by simp [aux_sym_9448, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [aux_sym_9448, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [aux_sym_9448, this]
        exact (h_step_38439 o ho ξ aux_sym_444 hξ h_step_26704 (Sum.elim Z V)
            (Matrix.of fun _ : Unit => aux_sym_9448 k s (i, j)) hY
          (of_coeff_lem_14 _ (.inr (i, j)) (by simp [aux_sym_9448])) leaf).symm
    rw [aux_sym_1626] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => sumDef_60 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => sumDef_60 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Sum.elim Z V α ω)) (matrixOptionDef_7 a k s)
      (nnrealDef_149 (Fin.last o) (nnrealOptionDef_4 (N + 1)))
    have aux_sym_9805 : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg aux_sym_9805 d₂ d₁
  by_contra aux_sym_8036
  have hd : 0 < dist (aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => sumDef_60 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => sumDef_60 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 aux_sym_8036) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) * Fintype.card (A × Fin (m + 1))) /
      dist (aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => sumDef_60 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => sumDef_60 a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end aux_sym_5167.aux_sym_10058
