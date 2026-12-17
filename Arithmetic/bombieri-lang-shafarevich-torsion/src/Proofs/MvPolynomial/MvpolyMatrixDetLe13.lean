import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false

noncomputable section

namespace aux_sym_7646.E.aux_sym_4354
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384

theorem mvpoly_aeval_le_of_complex_lem {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem det_lem_23 {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, aux_decl_845 (V a)] [∀ a, aux_decl_845 (J a)] [∀ a, aux_decl_845 (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem of_mvpoly_complex_lem_42 (n : aux_sym_4937 Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, aux_sym_3583 Δ x →
    aux_sym_2464 Δ fun b => eval (x b) (f (σ b))) : aux_sym_3715 Γ f := ⟨⟨N, n, d⟩, h _ _ (aux_sym_5312 K Γ V) _ (aux_decl_40 K Γ V)⟩

theorem aux_lem_31175 (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ j : ∀ b, J (σ b), AuxStruct54 Δ j → aux_sym_3715 Δ fun b => G (σ b) (j b)) :
    aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2 := h _ _ (aux_lem_409 K Γ J) _ (aux_decl_434 K Γ J)

theorem aux_sym_537 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : AuxStruct54 Δ j) :
    aux_sym_3715 Δ fun b => G (σ b) (j b) := (aux_sym_5409 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem aux_sym_7176 [∀ a, Fintype (J a)] (t : aux_sym_6522 Γ J) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) :
    ∃ N, aux_sym_4937 Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem aux_sym_4611 {i : ∀ a, V a} (h : AuxStruct54 Γ i) : aux_sym_3715 Γ fun a => X (i a) :=
  of_mvpoly_complex_lem_42 K (aux_sym_2745 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => aux_lem_26654 (aux_sym_2072 K hx (aux_sym_2382 K m h)) fun _ => eval_X _

theorem aux_sym_5202 {t : Γ.α → ℂ} (h : aux_sym_2464 Γ t) : aux_sym_3715 Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  of_mvpoly_complex_lem_42 K (aux_sym_2745 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => aux_lem_26654 (aux_sym_5665 K m h) fun _ => eval_C _

theorem aux_sym_6683 (h : aux_sym_3715 Γ f) (h' : aux_sym_3715 Γ g) : aux_sym_3715 Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, aux_lem_11114 K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, aux_lem_26654 (ad K t t') fun _ => map_add _ _ _⟩

theorem aux_lem_16695 (h : aux_sym_3715 Γ f) (k : aux_sym_4937 Γ N) : aux_sym_3715 Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, aux_lem_30096 K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    aux_lem_26654 (aux_sym_9569 K t (aux_sym_4826 K (aux_sym_5312 K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : aux_sym_6522 Γ V)
include v

theorem eval_of_complex_lem_6 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : aux_sym_3583 Δ x) :
    aux_sym_3583 Δ fun b j => eval (x b) (G (σ b) j) :=
  aux_sym_10083 K fun _ _ m' _ hj => aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K m m') v) (aux_sym_537 K (aux_decl_406 K m m') h hj) (aux_sym_1632 K m' hx)

theorem det_lem_58 (aux_sym_1403 : auxDef_11555) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : aux_sym_4937 Γ p)
    (h : aux_sym_3715 (Γ.aux_sym_9982 fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : aux_sym_3715 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := aux_sym_7176 K (aux_sym_10172 K (aux_sym_7006 K hp) (aux_sym_7006 K hp)) h
  exact of_mvpoly_complex_lem_42 K (aux_lem_30096 K hp n) (fun a => det_lem_23 _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    aux_lem_26654 (aux_sym_1403.2.2.2 _ _ _ (aux_sym_4826 K m hp) (eval_of_complex_lem_6 K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : aux_sym_6522 Γ J) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2)
include t h

theorem sum_lem_202 : aux_sym_3715 Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := aux_sym_7176 K t h
  exact of_mvpoly_complex_lem_42 K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    aux_lem_26654 (aux_sym_10448 K (aux_sym_9633 K m t) (eval_of_complex_lem_6 K v m h hx)) fun _ => map_sum _ _ _

theorem prod_lem : aux_sym_3715 Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := aux_sym_7176 K t h
  exact of_mvpoly_complex_lem_42 K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    aux_lem_26654 (aux_sym_297 K (aux_sym_9633 K m t) (eval_of_complex_lem_6 K v m h hx)) fun _ => map_prod _ _ _

theorem aeval_of_mvpoly_complex_lem_3 {f : ∀ a, MvPolynomial (J a) ℂ} (hf : aux_sym_3715 Γ f) : aux_sym_3715 Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := aux_sym_7176 K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact of_mvpoly_complex_lem_42 K (aux_lem_30096 K n' n) (fun a => (mvpoly_aeval_le_of_complex_lem _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    aux_lem_26654 (aux_sym_1783 K (aux_sym_9633 K m t) (aux_sym_5409 K m hf) (eval_of_complex_lem_6 K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem aux_lem_3036 (h' : aux_sym_3715 (Γ.aux_sym_9982 J') fun z => G' z.1 z.2) :
    aux_sym_3715 (Γ.aux_sym_9982 fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', aux_sym_7211, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine of_mvpoly_complex_lem_42 K (Γ := Γ.aux_sym_9982 fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (aux_sym_7211.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (aux_decl_845.cd j) (2 * aux_decl_845.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (aux_decl_845.cd j) (2 * aux_decl_845.cd j + 1) (by omega)).symm
  · have m' := aux_decl_406 K (aux_lem_409 K Γ fun a => J a ⊕ J' a) m
    refine aux_lem_26654 (aux_sym_2072 K (aux_sym_2737 K (aux_sym_9633 K m' t) (eval_of_complex_lem_6 K v m' h hx) (eval_of_complex_lem_6 K v m' h' hx)) (aux_sym_2382 K m (aux_decl_434 K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem aux_sym_2079 : AuxStruct23 Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  aux_sym_5420 K (aux_lem_440 K (aux_lem_8938 K (aux_sym_9633 K (aux_sym_5312 K Γ V) v) (aux_decl_40 K Γ V) (y := fun _ _ => 0) (aux_decl_148 K _)))
    (aux_lem_13111 K (aux_sym_9633 K (aux_sym_5312 K Γ V) t) (eq K (eval_of_complex_lem_6 K v (aux_sym_5312 K Γ V) h (aux_decl_40 K Γ V)) (aux_decl_148 K _)))

omit t [∀ a, Fintype (J a)] in
theorem mvpoly_matrix_lem_13 (aux_sym_1403 : auxDef_11555) {c : Γ.α → ℕ} (hc : aux_sym_4937 Γ c) :
    aux_sym_3715 (Γ.aux_sym_9982 fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  aux_lem_31175 K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => det_lem_58 K (aux_sym_9633 K m v) aux_sym_1403 (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (aux_sym_4826 K m hc)
      (aux_lem_31175 K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        mvpoly_lem_192 K (aux_sym_9633 K (aux_decl_406 K m m') v) (aux_sym_537 K (aux_decl_406 K m m') h (aux_decl_316 K (aux_sym_2382 K m' (aux_sym_8050 K hu).1) (aux_sym_8050 K hw).1))
          (aux_decl_316 K (aux_sym_2382 K m' (aux_sym_8050 K hu).2) (aux_sym_8050 K hw).2))

end aux_sym_7646.E.aux_sym_4354
