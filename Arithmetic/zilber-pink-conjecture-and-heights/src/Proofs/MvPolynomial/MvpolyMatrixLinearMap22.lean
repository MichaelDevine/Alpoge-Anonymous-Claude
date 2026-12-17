import Proofs.MvPolynomial.MvpolyComplexDist2
import Proofs.MvPolynomial.MvpolyMatrixDetLe39
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixComplexTendsto4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.C.AuxNs5833
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs1671 AuxNs1671.N AuxNs1671.AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_6975)

section
variable {σ m : Type} {a b : ℕ}
def aux_sym_8188 (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def AuxNs51 (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, aux_sym_8188 k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem aux_sym_8188.c (c : ℂ) : aux_sym_8188 a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem aux_sym_8188.x (j : σ) : aux_sym_8188 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem aux_sym_8188.up (h : aux_sym_8188 a f) (l : a ≤ b) : aux_sym_8188 b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem aux_sym_8188.add (h : aux_sym_8188 a f) (k : aux_sym_8188 a f') : aux_sym_8188 a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem aux_sym_8188.mul (h : aux_sym_8188 a f) (k : aux_sym_8188 b f') : aux_sym_8188 (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem aux_sym_8188.aux_sym_39 {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, aux_sym_8188 a (g i)) : aux_sym_8188 a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem aux_sym_8188.aux_sym_378 [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : aux_sym_8188 1 φ := by
  classical
  exact (aux_sym_8188.aux_sym_39 fun j => (aux_sym_8188.x j).mul (aux_sym_8188.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem AuxNs51.c (A : Matrix m m ℂ) : AuxNs51 0 fun _ : σ → ℂ => A := fun _ _ => aux_sym_8188.c _
theorem AuxNs51.t (h : AuxNs51 a M) : AuxNs51 a fun w => (M w)ᵀ := fun i j => h j i
theorem AuxNs51.mul [Fintype m] (h : AuxNs51 a M) (k : AuxNs51 b N) : AuxNs51 (a + b) fun w => M w * N w := fun i j => aux_sym_8188.aux_sym_39 fun l => (h i l).mul (k l j)
variable {D : AuxStruct54}
theorem aux_sym_7534 [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] aux_sym_3583 D.n ℂ) (z : aux_sym_3583 D.n ℂ) : AuxNs51 2 fun w => D.e2 (Z w - z) := by
  have h : AuxNs51 1 fun w => aux_sym_6671.ad D.L ℂ (Z w - z) := fun i j => ((aux_sym_8188.aux_sym_378 (entryLinearMap ℂ ℂ i j ∘ₗ aux_sym_8411.aux_sym_5248 D.L ℂ ∘ₗ Z)).add
    (aux_sym_8188.c (aux_sym_6671.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, aux_sym_8411.aux_sym_5935]; rfl)⟩
  simp only [AuxStruct54.e2, sq]
  exact fun i j => ((aux_sym_8188.c _).add ((h i j).up one_le_two)).add ((aux_sym_8188.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem aux_sym_4428 {M : (σ → ℂ) → aux_sym_5046 D.n ℂ} (z : aux_sym_3583 D.n ℝ) (h : AuxNs51 a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.AuxNs5301 (M w) z := by
  choose P p e using ((AuxNs51.c (D.pm z)).mul h).mul (AuxNs51.c (1 - D.pm z))
  choose P' p' e' using ((AuxNs51.c (1 - D.aux_sym_68 z)).mul h).mul (AuxNs51.c (D.aux_sym_68 z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : auxDef_3761 := fun g r B μ => by
  have aux_sym_1524 := aux_sym_6671.L.aux_lem_11768
  obtain ⟨ι, R, d, hR⟩ := aux_sym_2832.aux_sym_3964.mvpoly_submodule_iff_lem (g + r) μ.1 μ.2 (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))
  obtain ⟨n, ν⟩ := aux_sym_344 B.aux_sym_10830
  obtain ⟨τ₀, t₀, -⟩ := B.aux_sym_10830.2.2.2.2.1.2.2 (aux_sym_6671.N.AuxNs1064.aux_sym_3129 (D := B.aux_sym_9779))
  have aux_sym_3129 := aux_sym_6671.N.AuxNs1064.aux_sym_3129 (D := B.D)
  let T : (aux_sym_6119 B r ⊕ aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := linearMapDef_122 ℂ B.e ∘ₗ (n ∘ₗ linearMapComplexDef_44 ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := aux_sym_7534 Z (aux_sym_5035 B.e (n τ₀) 0)
  have p' : AuxNs51 1 fun w : aux_sym_6119 B r ⊕ aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ => aux_sym_10539 fun e => w (.inl e) := fun i j => aux_sym_8188.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := aux_sym_4428 (aux_sym_5035 B.e (B.π τ₀) B.D.y₀) (((((AuxNs51.c (aux_sym_9261 B.E.L ℂ)⁻¹).mul p.t).mul (AuxNs51.c (aux_sym_9261 B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((aux_sym_6671.L.aux_lem_6194 B.D).1 _ aux_sym_3129).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (aux_decl_368 x)) - aux_sym_5035 B.e (n τ₀) 0) =
      aux_sym_6869 ℂ B.e (B.aux_sym_9779.e2 (n (aux_sym_2832.aux_sym_358 x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← complex_eq_lem_179 B.aux_sym_10405, map_sub, ← sub_zero (B.D.co _ _), ← aux_eq_lem_2964]
    rfl
  have a := complex_lem_355 B.aux_sym_10405 ((aux_sym_1524 _).1 _ (ν.nil (aux_sym_2832.aux_sym_358 x.1 - τ₀))) ((aux_sym_1524 _).1 _ (((aux_sym_1524 _).2.2 _ aux_sym_3129).2.1 _ c.1))
  have t := (((aux_sym_1524 _).2.2 _ ((aux_iff_lem_1557 B.aux_sym_10405 _ _).2 ⟨ν.mem _ t₀, aux_sym_3129⟩)).2.2.2 _ _ a (complex_lem_315 B.aux_sym_10405 (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (aux_sym_10539 v)
  rw [inv_eq_right_inv (aux_sym_6671.N.MatrixDetNs35.aux_sym_231 a), ← e] at t
  exact t.symm

end AuxNs5875.C.AuxNs5833
