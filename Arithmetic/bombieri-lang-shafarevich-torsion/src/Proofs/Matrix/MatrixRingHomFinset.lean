import Proofs.NumberField.NumberFieldMatrixDet2
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs181
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem aux_sym_4960 (h : aux_sym_5591 x y) : aux_sym_5591 y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem aux_sym_79 (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem aux_decl_78 (h : aux_sym_5591 x y) : aux_sym_5591 (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem aux_sym_192 [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem aux_sym_1403 (e : ℕ) (x : ι → Q) : aux_sym_176 e (δ ∘ x) = δ ∘ aux_sym_176 e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem aux_sym_7413 (x : ι → Q) (y : κ → Q) : aux_sym_4751 (δ ∘ x) (δ ∘ y) = δ ∘ aux_sym_4751 x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem aux_decl_299 [Fintype ι] (L : aux_sym_4778 ι) (h : aux_sym_5591 x x') (h' : aux_sym_5591 y y') : aux_sym_5591 (aux_decl_3 L x y) (aux_decl_3 L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [aux_sym_4751, aux_sym_176, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem aux_sym_5630 (h : aux_sym_5591 (aux_sym_4751 x y) (aux_sym_4751 x' y')) (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0) : aux_sym_5591 x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_3129
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end aux_sym_3085.P.AuxNs181

open aux_sym_3085.P.AuxNs181 in
theorem aux_sym_3085.P.aux_sym_7594 (aux_sym_5355 : aux_sym_3085.auxDef_229) : aux_sym_3085.AuxNs6879 := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := aux_sym_5355 ι T D k R β x ξ τ m
  obtain ⟨L, hL, aux_sym_1945⟩ : ∃ L : aux_sym_3085.aux_sym_4778 ι, (∀ i j, L i j ∈ k) ∧ aux_sym_3085.aux_decl_75 x L := by
    obtain ⟨c, aux_sym_3549, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem aux_sym_3549 (q.aux_sym_9241 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => aux_sym_1945.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, aux_sym_5591 (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [aux_sym_1403, aux_sym_192 δ G fun i j => h _ (q.fld_1887 i j), (q.cut _ (aux_sym_1945.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (aux_sym_3085.P.AuxNs181.aux_sym_79 (aux_sym_4960 (hσ _)) (by
    have := aux_decl_78 γ.symm.toRingHom (aux_sym_4960 (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (aux_sym_3085.P.AuxNs181.aux_sym_79 (aux_sym_4960 (hρ _)) (by
    have := aux_decl_78 γ.toRingHom (aux_sym_4960 (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (aux_sym_3085.P.AuxNs181.aux_sym_79 (aux_sym_4960 (hρ _)) (aux_sym_5630 (y' := x (ρ a - ρ b)) (by
    have := aux_decl_299 L (hρ a) (hρ b)
    rw [aux_decl_3, aux_sym_1403, aux_sym_1403, aux_sym_7413, aux_sym_192 γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [aux_sym_7413]
    exact aux_sym_3085.P.AuxNs181.aux_sym_79 (aux_sym_4960 (aux_decl_78 _ (aux_sym_1945.add a b))) (aux_sym_3085.P.AuxNs181.aux_sym_79 this (aux_sym_1945.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => aux_sym_4960 (hρ a)⟩
