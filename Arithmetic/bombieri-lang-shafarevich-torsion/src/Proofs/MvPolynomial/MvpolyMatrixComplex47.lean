import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E.aux_sym_6763
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384

variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, aux_decl_845 (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem aux_sym_1208 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : AuxStruct54 Δ j) : aux_sym_3715 Δ fun b => G (σ b) (j b) :=
  (aux_sym_5409 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem of_mvpoly_complex_lem_7 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : aux_sym_328 Γ Δ σ) (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) : aux_sym_3715 (Δ.aux_sym_9982 fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (aux_sym_1208 K G (aux_decl_406 K m (aux_lem_409 K Δ fun b => J (σ b))) h (aux_decl_434 K Δ fun b => J (σ b)) :)
theorem aux_le_lem_7224 (hn : aux_sym_4937 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ m : Δ.α → ℕ, aux_sym_4937 Δ m → aux_sym_4950 Δ fun b => Φ (σ b) (m b)) :
    aux_sym_4950 Γ fun a => ∀ m ≤ n a, Φ a m :=
  aux_decl_314 (aux_lem_440 K (aux_sym_1504 K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => aux_lem_440 K (h Δ σ m k hk))) fun _ => by simp
theorem aux_decl_399 (h : aux_sym_4937 Γ n) : aux_sym_4937 Γ fun a => n a + 1 := (aux_lem_11114 K h (aux_sym_2745 1) :)
theorem complex_mem_lem_43 (Γ : AuxStruct232) : AuxStruct23 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := aux_decl_314 (eq K (aux_decl_148 K _) (aux_decl_148 K _)) fun _ => by simp
theorem mem_of_complex_lem_78 (h : AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : aux_sym_2464 Γ t) : aux_sym_4950 Γ fun a => t a ∈ Z a :=
  (aux_sym_208 K (aux_sym_4131 K Γ) h (x := fun a _ => t a) (aux_sym_5665 K (aux_lem_409 K Γ fun _ => Unit) ht) :)
theorem aux_sym_176 (h : AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : aux_sym_4937 Γ e) (ht : aux_sym_2464 Γ t) :
    aux_sym_4950 Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := aux_decl_399 K he
  refine aux_sym_1878 K (aux_sym_7006 K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := aux_sym_7006 K (aux_sym_4826 K m e1)
  have a := aux_sym_5436 K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => mem_of_complex_lem_78 K (Z := fun b => Z (σ (τ b))) (pS K (aux_decl_406 K m m') h) (aux_sym_2443 K m' hc hk)
  have b := aux_sym_10448 K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (aux_sym_255 K hc (aux_sym_9569 K (aux_sym_5665 K (aux_decl_406 K m (aux_lem_409 K Δ _)) ht) (aux_sym_5884 K (aux_decl_434 K Δ _))))
  exact aux_sym_5420 K a (eq K (aux_sym_9569 K (aux_sym_5665 K m ht) (aux_sym_4826 K m e1)) b)
theorem aux_sym_8060 [∀ a, Fintype (J a)] (y : aux_sym_6522 Γ J) (hN : aux_sym_4937 Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ t, aux_sym_2464 Δ t → aux_sym_4950 Δ fun b => R (σ b) (t b)) : aux_sym_4950 Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := aux_sym_7006 K hN
  refine aux_decl_314 (aux_sym_1878 K (aux_sym_10172 K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine aux_sym_1878 K (aux_sym_9633 K m (aux_sym_10172 K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := aux_decl_406 K m m₁
  refine aux_sym_5436 K (aux_sym_9633 K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have aux_sym_1112 := aux_decl_406 K m1 m₂
  have row := aux_lem_28074 K (aux_sym_1632 K (aux_decl_406 K m₁ m₂) hp) hi
  have a := aux_sym_5436 K (aux_sym_9633 K aux_sym_1112 y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun h_step_20584 σ₃ m₃ j hj =>
    eq K (aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K aux_sym_1112 m₃) v) (aux_sym_1208 K G (aux_decl_406 K aux_sym_1112 m₃) hG hj) (aux_sym_1632 K m₃ row)) (aux_decl_148 K _)
  refine aux_sym_5420 K a (aux_sym_5436 K (aux_sym_9633 K aux_sym_1112 v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun h_step_20584 σ₃ m₃ j hj => ?_)
  have aux_sym_9946 := aux_decl_406 K aux_sym_1112 m₃
  have w := aux_lem_409 K h_step_20584 fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := aux_sym_10448 K (aux_sym_9633 K aux_sym_9946 v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (aux_sym_255 K (aux_sym_1632 K m₃ row) (aux_sym_2443 K (aux_decl_406 K (aux_decl_406 K m₂ m₃) w) hp' (aux_sym_2935 K (aux_decl_434 K h_step_20584 _) (aux_sym_2382 K w hj))))
  have aux_sym_5959 := aux_sym_2382 K m₃ hi
  have c := (K.aux_sym_8752.1 h_step_20584 _ _ (aux_decl_162 K h_step_20584) (aux_decl_148 K h_step_20584)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (aux_sym_6275 K aux_sym_5959 hj)
  exact aux_sym_5420 K (eq K b c) (aux_sym_5420 K (hR _ _ aux_sym_9946 _ (aux_sym_2443 K m₃ row hj)) (hR _ _ aux_sym_9946 _ (aux_sym_2443 K (aux_decl_406 K m₂ m₃) hp' (aux_sym_2935 K aux_sym_5959 hj))))
end aux_sym_7646.E.aux_sym_6763
