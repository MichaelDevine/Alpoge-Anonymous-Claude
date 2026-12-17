import Proofs.MvPolynomial.MvpolyMatrixTrace13
import Proofs.MvPolynomial.MvpolyMatrixTrace9

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_7646
open Matrix Complex MvPolynomial Filter Topology
open aux_sym_9078 aux_sym_2832 aux_sym_9078.aux_sym_7320.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

def lam {a b c : ℕ} (A : Fin a → AuxNs196 g ℤ) (B : Fin b → aux_sym_8656 g r ℤ) (C : Fin c → AuxNs4330 r ℤ) (y : aux_sym_8656 g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • aux_sym_6869 y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, aux_sym_6869, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, aux_sym_6869, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → AuxNs196 g ℤ} {β : Fin k₁ → aux_sym_8656 g r ℤ} {μ : Fin k₂ → AuxNs4330 r ℤ} {y : aux_sym_8656 g r ℝ} {c : AuxNs4330 r ℝ}

theorem aux_lem_26255 {N q : ℕ} (aux_sym_2778 : AuxNs5577 ((q : ℝ) • y)) (c1 : AuxNs5577 ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : AuxNs5577 ((N : ℝ) • (lam a β μ y x).1) ∧
      AuxNs5577 (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ AuxNs5577 (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := AuxNs5577.aux_sym_39 (fun i => n (.inl i)) a
  have aux_sym_7014 := AuxNs5577.aux_sym_39 (fun i => n (.inr (.inl i))) β
  have aux_sym_619 := AuxNs5577.aux_sym_39 (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • aux_sym_6869 y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at aux_sym_7014 e2
  rw [eq_sub_of_add_eq e2] at aux_sym_619
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (aux_sym_2778.smul (2 * N)).add (aux_sym_7014.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (aux_sym_619.smul (2 * q))).add (aux_sym_2778.aux_sym_6869 aux_sym_7014) using 1
    simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem aux_lem_31283 (h1 : AuxNs382) {N Y : ℕ} {X : ℝ} (aux_sym_3759 : (N : ℝ) ≠ 0) {u : AuxNs196 g ℝ} (z : AuxNs5577 ((N : ℝ) • u)) (x1 : aux_sym_10149 1 u)
    (aux_sym_9368 : ∀ i j, |u i j| ≤ X) (aux_sym_7098 : (Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : aux_sym_3628 g}
    (h : auxDef_7727 u τ) : ∃ t : AuxNs196 g ℤ, aux_sym_2941 t ∧ aux_sym_7320.AuxNs2409 ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change matrixDef_73 t = _ at ht
  refine ⟨t, aux_iff_lem_121.1 ?_, ⟨trivial, fun B _ e => aux_eq_lem_13442 h1 x1 h (smul_right_injective _ aux_sym_3759 ?_)⟩, ?_⟩
  · rw [ht, aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.aux_sym_251, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← aux_eq_lem_6066, ← aux_eq_lem_4133, e, aux_eq_lem_4133]
  · have b : ∀ i j, |matrixDef_73 t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (aux_sym_9368 i j) N.cast_nonneg
    have : |(matrixDef_73 t * matrixDef_73 t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => aux_le_lem_10267 b b i i).trans_eq (nsmul_eq_mul _ _))).trans aux_sym_7098
    rw [trace_eq_lem_26] at this
    exact_mod_cast this

theorem eval_sum_eq_zero_of_mvpoly_lem (aux_sym_8407 : aux_sym_10729) (P : MvPolynomial (aux_sym_3063 g r M) ℂ) (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (S : aux_sym_3628 r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, aux_sym_283 τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ aux_sym_10858 g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (aux_sym_2832.co M (aux_sym_283 τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (aux_sym_2832.co M (aux_sym_283 τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have aux_sym_5420 : AnalyticOnNhd ℂ (fun z : ℂ => eval (aux_sym_2832.co M (aux_sym_283 τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => aux_lem_11905 aux_sym_8407 P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [aux_sym_283, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := aux_sym_5420.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem mvpoly_complex_eq_zero_of_submodule_lem (f : aux_sym_7320.Frame) (aux_sym_8407 : aux_sym_10729) (aux_sym_2187 : auxDef_13014) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L : aux_sym_2832.Sub r}
    {N q Y R : ℕ} {X : ℝ} (aux_sym_3759 : (N : ℝ) ≠ 0) (aux_sym_2778 : AuxNs5577 ((q : ℝ) • y)) (c1 : AuxNs5577 ((q : ℝ) • c))
    (d1 : ∀ T, aux_sym_2832.aux_sym_7570 𝔩 T → ∃ τ v s, s.IsSymm ∧ (aux_sym_9078.aux_sym_7570 𝔥 τ ∧ v ∈ aux_sym_9204 ℝ B ∧ s ∈ aux_sym_9204 ℂ L) ∧
      T = aux_sym_283 τ (v + y) (s + aux_sym_267 (c + (2 : ℝ)⁻¹ • aux_sym_6869 y v)))
    (d2 : ∀ τ v s, s.IsSymm → aux_sym_9078.aux_sym_7570 𝔥 τ ∧ v ∈ aux_sym_9204 ℝ B ∧ s ∈ aux_sym_9204 ℂ L →
      aux_sym_2832.aux_sym_7570 𝔩 (aux_sym_283 τ (v + y) (s + aux_sym_267 (c + (2 : ℝ)⁻¹ • aux_sym_6869 y v))))
    (a2 : ∀ Y, Y ∈ aux_sym_4713 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ aux_sym_9204 ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (aux_sym_1112 : ∀ Y, Y ∈ aux_sym_9204 ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (aux_sym_4713 : ∀ x : Fin k₂ → ℝ, aux_sym_267 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (h_step_4574 : ∀ S ∈ aux_sym_9204 ℂ L, S.IsSymm)
    (rel : ∀ x τ, aux_sym_9078.aux_sym_7570 𝔥 τ → auxDef_7727 (lam a β μ y x).1 τ → ∃ T, T = aux_sym_283 τ ((lam a β μ y x).2.1 + y)
      (aux_sym_267 (c + (lam a β μ y x).2.2)) ∧ aux_sym_2832.aux_sym_7570 𝔩 T ∧ AuxNs297 ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : aux_sym_9078.aux_sym_7570 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → aux_sym_10149 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (aux_sym_490 : ∀ e ≤ R, ∀ P : MvPolynomial (aux_sym_3063 g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ aux_sym_5085 M P) → ∀ x ε, aux_sym_10149 ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ aux_sym_5085 M P)
    (aux_sym_7098 : (Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → aux_sym_3628 (g + r),
      (∀ j, aux_sym_2832.aux_sym_7570 𝔩 (p j) ∧ AuxNs2037 (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (aux_sym_3063 g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (aux_sym_2832.co M (p j)) P = 0) → ∀ T, aux_sym_2832.aux_sym_7570 𝔩 T → eval (aux_sym_2832.co M T) P = 0 := by
  have aux_sym_8060 : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (aux_sym_2832.aux_sym_7570 𝔩 T ∧ AuxNs2037 (2 * N * q) Y T) ∧
      AuxNs297 (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, aux_sym_9368, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 aux_sym_9368 ⊢
    rw [Prod.fst_add, zero_add] at x1 aux_sym_9368
    obtain ⟨z0, aux_sym_7014, aux_sym_619⟩ := aux_lem_26255 (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) aux_sym_2778 c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ aux_sym_3759]; push_cast; rfl)
    obtain ⟨τ, aux_sym_3055, aux_sym_2416⟩ := aux_mem_lem_2762 f.aux_sym_9303 f.aux_sym_3885 f.aux_sym_4302 f.aux_sym_6505 f.aux_sym_7802 f.aux_sym_9456 ((f.aux_sym_7102 g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨aux_sym_3055.1, t1.2.1, sub_add_cancel (aux_sym_822 τ) (aux_sym_822 τ₁) ▸ add_mem aux_sym_3055.2 t1.2.2⟩ aux_sym_2416
    have aux_sym_1252 := r2.2.1
    rw [Prod.fst_add, zero_add] at aux_sym_1252
    exact ⟨T, ⟨r1, r2.1, aux_lem_31283 f.aux_sym_9303 aux_sym_3759 z0 x1 aux_sym_9368 aux_sym_7098 aux_sym_1252, by rw [r2.2.2.1]; exact aux_sym_7014, _, r2.2.2.2, aux_sym_619⟩, r2⟩
  choose p p1 p2 using aux_sym_8060
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨aux_sym_9368, rfl⟩ := (e2 _).1 h2
  obtain ⟨aux_sym_9616, rfl⟩ := (aux_sym_1112 _).1 h3
  have aux_sym_8299 := of_card_lem_48 f.aux_sym_9303 h1.1 (fun i j => aux_eq_lem_10300 τ ▸ (aux_sym_5265 (aux_le_lem_7593 ((f.aux_sym_9303 g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine eval_sum_eq_zero_of_mvpoly_lem aux_sym_8407 P _ _ _ _ (fun x => (d2 τ _ _ (h_step_4574 _ ((aux_sym_1112 _).2 ⟨_, rfl⟩)) ⟨h1, h2, (aux_sym_1112 _).2 ⟨_, rfl⟩⟩).1) fun aux_sym_647 => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim aux_sym_9368 aux_sym_647) := ⟨_, rfl⟩
  have aux_sym_7858 : (lam a β μ y x).1 = aux_sym_822 τ := hx ▸ e1
  obtain ⟨T, aux_sym_755, -, r2⟩ := rel x τ h1 (by rw [aux_sym_7858]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, aux_sym_10146⟩ : ∃ ε, aux_sym_10149 ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, aux_sym_7858]; exact aux_sym_8299⟩
  have aux_sym_6595 : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have aux_sym_1726 := aux_sym_490 _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [aux_sym_6595] at aux_sym_1726
  obtain ⟨T', aux_sym_1252, aux_sym_8663⟩ := aux_sym_1726 aux_sym_10146
  have aux_sym_8197 := (AuxNs297.eq f.aux_sym_9303 aux_sym_2187 aux_sym_10146 r2 aux_sym_1252).trans aux_sym_755
  subst aux_sym_8197 hx
  refine Eq.trans (congrArg (fun S => eval (aux_sym_2832.co M (aux_sym_283 τ _ S)) P) ?_) aux_sym_8663
  rw [← aux_sym_4713, aux_sym_267, aux_sym_267, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem aux_sym_5328 {a b c : ℕ} (A : Fin a → AuxNs196 g ℤ) (B : Fin b → aux_sym_8656 g r ℤ) (C : Fin c → AuxNs4330 r ℤ) (y : aux_sym_8656 g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem aux_lem_31362 {t : AuxNs196 g ℝ} {ε δ : ℝ} (h : aux_sym_10149 ε t) (h0 : 0 < δ) (e : δ ≤ ε) : aux_sym_10149 δ t := by
  simpa using aux_sym_10149.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [aux_sym_2941]) (by simp) (by simpa using e)

variable (f : aux_sym_7320.Frame) (aux_sym_8407 : aux_sym_10729) (h_step_11721 : aux_sym_3620.complexAnalyticEventuallyDef_11) (G : AuxStruct184) (l : aux_sym_3875) (cn : mvpolyComplexDistDef_10)
include f aux_sym_8407 h_step_11721 G l cn

theorem mem_of_mvpoly_linear_map_lem_5 {R : ℕ} (lv : AuxNs34 6 g M) (aux_sym_8806 : aux_sym_9622 g r M R) (A : aux_sym_3620.aux_sym_8606 g M R) {𝒯}
    (b : DetComplexDerivStruct g r M 𝒯) {P : MvPolynomial (aux_sym_3063 g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → aux_sym_10149 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : aux_sym_3620.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ aux_sym_5085 M P) {y ε} (hy : aux_sym_10149 ε (w + Λ y).1) :
    w + Λ y ∈ aux_sym_5085 M P := by
  classical
  have k := aux_sym_8728 (Z := {x | w + Λ x ∈ aux_sym_5085 M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 aux_sym_9368 H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact aux_decl_601 f aux_sym_8407 h_step_11721 G l cn lv aux_sym_8806 A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using mem_of_mvpoly_complex_lem_9 f l.fld_558 aux_sym_8407 h_step_11721 (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (aux_lem_31362 (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (aux_lem_31362 hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem aux_sym_7090 {R : ℕ} (lv : AuxNs34 6 g M) (aux_sym_8806 : aux_sym_9622 g r M R) (A : aux_sym_3620.aux_sym_8606 g M R) {𝒯} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯)
    {𝔩 h_step_24355 : Lie (g + r)} {q : ℕ} {v₀ : aux_sym_8656 g r ℤ} {s₀ : AuxNs4330 r ℤ} (q0 : 0 < q) (aux_sym_1323 : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (aux_sym_4629 : aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_24355 𝔩) (w : aux_sym_237 g r ∈ h_step_24355)
    (n0 : AuxNs4273 (aux_decl_421 h_step_24355).toSubmodule R) (n1 : AuxNs4273 (aux_decl_233 h_step_24355) R) (aux_sym_6544 : AuxNs4273 (aux_decl_287 h_step_24355) R) {T₁} (h : aux_sym_2832.aux_sym_7570 𝔩 T₁)
    (hx : ∀ i j, |aux_sym_822 (aux_sym_358 T₁) i j| ≤ R) : ∃ n q', n ≤ aux_sym_3620.E 17 R ∧ 0 < q' ∧ q' ≤ aux_sym_3620.E 17 R ∧ ∃ p : Fin n → aux_sym_3628 (g + r),
      (∀ j, aux_sym_2832.aux_sym_7570 𝔩 (p j) ∧ AuxNs2037 q' (aux_sym_3620.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (aux_sym_3063 g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (aux_sym_2832.co M (p j)) P = 0) → ∀ T, aux_sym_2832.aux_sym_7570 𝔩 T → eval (aux_sym_2832.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 A
  have hr := (Nat.le_add_left r g).trans aux_sym_8806.2
  have aux_sym_2187 := l.fld_558
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨aux_sym_4960, d1, d2⟩ := complex_lem_94 f l sc aux_sym_4629 w h
  have aux_sym_1492 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have aux_sym_5578 : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → AuxNs5577 ((q : ℝ) • aux_sym_4062 ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |aux_sym_4062 ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v aux_sym_6589 => ⟨⟨v, by ext; simp [aux_sym_4062, q0.ne']⟩, fun i j => by
    simpa [aux_sym_4062] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ aux_sym_1492)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast aux_sym_6589 i j)⟩
  obtain ⟨aux_sym_2778, y2⟩ := aux_sym_5578 v₀ hv₀
  obtain ⟨c1, c2⟩ := aux_sym_5578 s₀ hs₀
  replace sc : (aux_sym_4062 _).IsSymm := sc.map _
  generalize aux_sym_4062 ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, aux_sym_4062 ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, aux_sym_5270, a, a1, a2⟩ := aux_sym_1281 n0
  obtain ⟨k₁, aux_sym_5336, β, e1, e2⟩ := aux_sym_1281 n1
  obtain ⟨k₂, aux_sym_5555, μ, m1, aux_sym_1112⟩ := aux_sym_1281 aux_sym_6544
  replace a2 : ∀ Y, Y ∈ aux_sym_4713 (aux_decl_421 h_step_24355) ↔ _ := a2 ℝ
  have aux_sym_4713 : ∀ x : Fin k₂ → ℝ, aux_sym_267 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [aux_sym_267, Matrix.sum_apply]
  have h_step_4574 : ∀ S ∈ aux_sym_9204 ℂ (aux_decl_287 h_step_24355), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (aux_sym_4960 S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, aux_sym_9078.aux_sym_7570 (aux_decl_421 h_step_24355) τ → auxDef_7727 (lam a β μ y x).1 τ → ∃ T, T = aux_sym_283 τ ((lam a β μ y x).2.1 + y)
      (aux_sym_267 (c + (lam a β μ y x).2.2)) ∧ aux_sym_2832.aux_sym_7570 𝔩 T ∧ AuxNs297 ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (aux_sym_1112 ℂ _).2 ⟨_, (aux_sym_4713 fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (h_step_4574 _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [aux_sym_267, aux_sym_267, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := (aux_sym_2187 g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (aux_sym_267 (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (h_step_4574 _ m)) (IsSymm.smul
        ((l.aux_sym_1008 g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [aux_sym_6691, Prod.fst_add, zero_add], aux_sym_5404.trans (add_comm _ _), aux_sym_9087⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, aux_sym_9078.aux_sym_7570 (aux_decl_421 h_step_24355) τ ∧ ∀ i j, |aux_sym_822 τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : aux_sym_8656 g r ℝ) s, aux_sym_358 (aux_sym_283 τ v s) = τ := fun v s => by ext; simp [aux_sym_358, aux_sym_283]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at aux_sym_5270 aux_sym_5336 aux_sym_5555
  have aux_sym_7579 := le_refl R
  replace aux_sym_5270 := aux_sym_5270.trans (aux_sym_3620.aux_sym_10407 hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  replace aux_sym_5336 := aux_sym_5336.trans (aux_sym_3620.aux_sym_10407 hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  replace aux_sym_5555 := aux_sym_5555.trans (aux_sym_3620.aux_sym_10407 hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  have io := aux_sym_3620.aux_sym_1244 hR hκ
  have aux_sym_6736 := aux_sym_3620.aux_le_lem_6896 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (aux_sym_6975 g) * R + 1 ∧
      K = (1 + Fintype.card (aux_sym_6975 g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have aux_sym_6023 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → aux_sym_10149 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ aux_sym_3620.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ aux_sym_3620.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ aux_sym_3620.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := sum_le_lem_22 (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have aux_sym_8753 := sum_le_lem_22 (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have aux_sym_10939 := sum_le_lem_22 (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • aux_sym_822 τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((aux_sym_5328 a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have aux_sym_7328 : 0 < K := by rw [K2]; positivity
    have aux_sym_1123 := of_card_lem_48 f.aux_sym_9303 t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 aux_sym_8753 aux_sym_10939 K2
    refine ⟨e ▸ aux_sym_10149.add (by simpa [K2, K0.ne'] using aux_sym_1123.conv aux_sym_1123 aux_sym_7328.le le_rfl (by simpa using aux_sym_7328)) one_pos
      (aux_lem_26271 t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (aux_sym_3620.aux_decl_526 (k := 1) hR (by rw [K2, K1]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (aux_sym_8753 i j))).trans (aux_sym_3620.aux_decl_526 (k := 1) hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (aux_sym_10939 i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (aux_le_lem_10267 (aux_le_lem_10267 (A := transpose _) (fun i k => aux_sym_8753 k i) aux_sym_6023) y2 i j)
          (aux_le_lem_10267 (aux_le_lem_10267 (A := yᵀ) (fun i k => y2 k i) aux_sym_6023) aux_sym_8753 i j))) (abs_nonneg _))))))).trans
        (aux_sym_3620.aux_decl_526 (k := 1) hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  clear_value x₀
  clear K2 K1 K0 hξ hx aux_sym_5578
  obtain ⟨Q, aux_sym_4884, aux_sym_6486⟩ : ∃ Q, aux_sym_3620.E 14 (aux_sym_3620.E 2 R) ≤ Q ∧ Q ≤ aux_sym_3620.E 16 R := ⟨_, le_rfl, (aux_sym_3620.aux_eq_lem_9873 14 2 R).le⟩
  have aux_sym_9284 : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono aux_sym_4884)).ne'
  have aux_sym_7689 := aux_sym_3620.aux_le_lem_6896 2 R
  have aux_sym_490 := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => mem_of_mvpoly_linear_map_lem_5 f aux_sym_8407 h_step_11721 G l cn lv
    ⟨aux_sym_8806.1.trans aux_sym_7689, aux_sym_8806.2.trans aux_sym_7689⟩ (A.mono aux_sym_7689) aux_sym_9404 hP (he.trans aux_sym_7689) w₀ _ box aux_sym_4884 h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ aux_sym_3620.E 17 R := aux_sym_3620.aux_sym_302 (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := aux_sym_3620.up (k := 16) aux_sym_5270; have := aux_sym_3620.up (k := 16) aux_sym_5336; have := aux_sym_3620.up (k := 16) aux_sym_5555; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  have s2 : 2 * (Q * Q) * q ≤ aux_sym_3620.E 17 R := aux_sym_3620.aux_sym_302 (k := 16) hR (by have := aux_sym_3620.aux_sym_8093 16 aux_sym_1323; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  have aux_sym_7098 : (Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * ((Q * Q : ℕ) * aux_sym_3620.E 2 R * ((Q * Q : ℕ) * aux_sym_3620.E 2 R))) : ℝ) ≤
    aux_sym_3620.E 17 R := aux_sym_3620.aux_decl_526 (k := 16) hR (by have := aux_sym_3620.up (k := 16) io; have := aux_sym_3620.up (k := 16) (le_refl (aux_sym_3620.E 2 R)); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos aux_sym_9284) q0, s2, mvpoly_complex_eq_zero_of_submodule_lem f aux_sym_8407 aux_sym_2187 (Nat.cast_ne_zero.2 aux_sym_9284.ne') aux_sym_2778 c1 d1 d2 a2 (e2 ℝ)
    (aux_sym_1112 ℂ) aux_sym_4713 h_step_4574 rel t1 hw box aux_sym_490 aux_sym_7098⟩

end AuxNs893.aux_sym_7646
