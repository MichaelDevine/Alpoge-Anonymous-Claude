import Proofs.Matrix.MatrixSubmoduleLinearMap124

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs5249
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs6218
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_9036 aux_sym_1179)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_8656 AuxNs4330 auxDef_11792 auxDef_12460 auxDef_13014 auxDef_11251 aux_sym_7858 aux_sym_267)
variable {n g r k : ℕ} {D : aux_sym_2482 n} {μ₀ μ x y s s' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def aux_sym_139 : (Fin q → aux_sym_3583 n ℂ) →ₗ[ℂ] aux_sym_6975 g → ℂ where
  toFun x i := ∑ j, aux_sym_4416 e (x (ε j)) (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem sum_eq_of_matrix_complex_lem_15 {x : Fin q → aux_sym_3583 n ℂ} {v : Fin q → aux_sym_8656 g r ℂ} {S : Fin q → AuxNs4330 r ℂ}
    (h : ∀ t, aux_sym_4416 e (x t) = aux_sym_241 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (aux_sym_6975 g) ℂ) (i : κ) :
    (A *ᵥ aux_sym_139 e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [aux_sym_139, LinearMap.coe_mk, AddHom.coe_mk, h, aux_eq_lem_16263, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem linear_map_complex_eq_lem_4 (h : Function.Injective ε) : ∃ aux_sym_1951 : aux_sym_3583 g ℂ →ₗ[ℂ] Fin q → aux_sym_3583 n ℂ, ∀ b, (∀ t, aux_sym_1951 b t ∈ G D ℂ 1) ∧
    aux_sym_139 e ε (aux_sym_1951 b) = fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) *ᵥ b := by
  choose v aux_sym_6589 ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => aux_decl_221 ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact aux_sym_5801 (Rat.castHom ℂ) (aux_sym_6589 i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, aux_sym_139 e ε (Function.extend ε (fun j => aux_decl_221 ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [aux_sym_139, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, complex_eq_lem_672, aux_sym_3042, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem aux_lem_29281 (M : auxDef_11792) : ∃ lam : aux_sym_3628 (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let aux_sym_6682 : aux_sym_3628 (g + r) →ₗ[ℂ] AuxNs4330 r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, aux_sym_4416 e s = aux_sym_241 0 0 0 S ∧ ∀ T, aux_sym_6682 (Y e T s) = S := fun s => (aux_decl_48 e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← complex_eq_lem_71 S T, aux_sym_8968, h]; rfl⟩
  obtain ⟨l, h⟩ := (aux_sym_6682 ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (aux_lem_31333 e (by rw [a, ← b 0, show aux_sym_6682 (Y e 0 s) = 0 from z, complex_eq_zero_lem_6]) (complex_eq_zero_lem_31 e s.2)))
  refine ⟨l ∘ₗ aux_sym_6682, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev aux_sym_3382 (D : aux_sym_2482 n) (g q d : ℕ) := (Fin q → aux_sym_3583 d ℂ) × aux_sym_3583 g ℂ × (Fin q → G D ℂ 2)
def aux_sym_8611 (lam : aux_sym_3628 (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : aux_sym_3628 (g + r)) : (Fin q → aux_sym_3583 n ℂ) →ₗ[ℂ] aux_sym_3382 D g q d where
  toFun x := (aux_decl_406 q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def auxDef (C₁ : Matrix (Fin n) (Fin d) ℂ) (aux_sym_1951 : aux_sym_3583 g ℂ →ₗ[ℂ] Fin q → aux_sym_3583 n ℂ) : aux_sym_3382 D g q d →ₗ[ℂ] Fin q → aux_sym_3583 n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (aux_sym_1951 p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : auxDef_11792) {lam : aux_sym_3628 (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem det_linear_map_of_matrix_lem {aux_sym_1951 : aux_sym_3583 g ℂ →ₗ[ℂ] Fin q → aux_sym_3583 n ℂ} (hm : ∀ b, (∀ t, aux_sym_1951 b t ∈ G D ℂ 1) ∧
      aux_sym_139 e ε (aux_sym_1951 b) = fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : aux_sym_3628 (g + r)) {Γ : aux_sym_5046 n ℂ} {δ : aux_sym_5046 B.D.n ℂ} {γ : AuxNs196 g ℂ} {b₀ : aux_sym_8656 g r ℂ} (ha : aux_sym_3042 ℂ e.α * Γ = δ * aux_sym_3042 ℂ e.α)
    (hr : ∀ x v S, aux_sym_4416 e x = aux_sym_241 0 0 v S → aux_sym_4416 e (Γ *ᵥ x) = aux_sym_241 0 0 (γ * v) (S + aux_sym_6869 b₀ (γ * v))) :
    LinearMap.det (aux_sym_8611 e ε lam (K * aux_sym_3042 ℂ e.α) T ∘ₗ aux_decl_406 q Γ ∘ₗ auxDef C₁ aux_sym_1951) =
      (K * δ * (aux_sym_3042 ℂ e.α * C₁)).det ^ q * (aux_sym_9036 (aux_sym_2832.aux_sym_358 T) * γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)).det := by
  rw [det_eq_lem_16 _ (aux_decl_406 q (K * δ * (aux_sym_3042 ℂ e.α * C₁))), det_eq_lem_33, det_eq_lem_16 _ (toLin' (aux_sym_9036 (aux_sym_2832.aux_sym_358 T) * γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (aux_sym_3583 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (aux_sym_1951 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := aux_decl_48 e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, aux_sym_8968, hr _ _ _ h, ← hl T (c t), aux_sym_8968, h]
    simp [aux_sym_6869]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (aux_sym_1951 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S aux_sym_6589 using fun t => aux_decl_137 e M ((hm b).1 t)
    choose S' hS using fun t => aux_decl_48 e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, sum_eq_of_matrix_complex_lem_15 e ε aux_sym_6589]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, aux_sym_8968, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, aux_sym_6589, hS, eq_of_complex_lem_1066 _ _ _ _ M]; simp), aux_eq_lem_6114,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * aux_sym_3042 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (aux_sym_1951 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, complex_eq_zero_lem_31 e ((hm _).1 _), complex_eq_zero_lem_31 e (y.2 t).2, mulVec_zero, add_zero]
theorem complex_iff_lem_12 (aux_sym_9823 : auxDef_11251) (l1 : aux_sym_9078.AuxNs382) (hc : Lie.aux_sym_8163) (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : aux_sym_2504 D μ₀} (f : AuxNs564 D μ₀ μ F) {aux_sym_7528 : aux_sym_6671.aux_sym_2504 B.D.L B.D.y₀} (f' : aux_sym_6671.AuxNs564 B.D.L B.D.y₀ (e.σ μ).2 aux_sym_7528) (x : Fin q → aux_sym_3583 n ℂ) :
    aux_sym_8611 e ε lam ((of aux_sym_7528)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) (e.σ μ).1 x = 0 ↔ aux_decl_406 q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → aux_sym_3583 n ℂ, aux_sym_8611 e ε lam ((of aux_sym_7528)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [aux_sym_8611, LinearMap.coe_mk, AddHom.coe_mk, complex_eq_zero_lem_47 e aux_sym_9823 h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [eq_of_matrix_complex_lem_34, mulVec_mulVec, complex_eq_zero_lem_28 e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (complex_iff_lem_46 (x := x t) aux_sym_1524 h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (complex_iff_lem_46 (x := x t) aux_sym_1524 h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e aux_sym_9823 h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = aux_sym_918 D ℂ *ᵥ x' t + aux_sym_3199 D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← aux_decl_456 (D := D) (x' t), aux_decl_421 e (a t) (complex_eq_zero_lem_50 e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S aux_sym_6589 using fun t => aux_decl_137 e M (aux_sym_341 (x' t))
  choose S' hS using fun t => aux_decl_48 e M (aux_sym_1112 (x' t))
  have hx : ∀ t, aux_sym_4416 e (x' t) = aux_sym_241 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, aux_sym_6589, hS, eq_of_complex_lem_1066 _ _ _ _ M]; simp
  have aux_sym_3836 : ∀ t, aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := aux_eq_lem_10648 e h (x' t)
    rw [(aux_sym_9823 g r _ (aux_sym_3351 e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (aux_lem_17665 e l1 h) aux_sym_8210] at this
    replace this := congrFun (congrFun this (aux_sym_7858 g r (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))
    rw [aux_eq_lem_16263, Matrix.smul_apply, Matrix.neg_apply, aux_eq_lem_16263] at this
    simp at this ⊢
    linear_combination this
  have c0 : aux_sym_139 e ε (fun t => aux_sym_918 D ℂ *ᵥ x' t) = 0 := by
    refine aux_lem_27365 (X := aux_sym_267 (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 (e.σ μ).1))) (T := aux_sym_2832.aux_sym_358 (e.σ μ).1) ((((l1 g).1 _ (aux_sym_3351 e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [sum_eq_of_matrix_complex_lem_15 e ε aux_sym_6589, ← one_mulVec (aux_sym_139 _ _ _), Pi.smul_apply, sum_eq_of_matrix_complex_lem_15 e ε aux_sym_6589]
      simp [aux_sym_3836, Finset.mul_sum]
    · rw [sum_eq_of_matrix_complex_lem_15 e ε aux_sym_6589]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [aux_sym_8968, hx, aux_eq_lem_6114]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : aux_sym_918 D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine eq_zero_of_linear_map_lem_18 fun φ => congrFun (@o (fun j => φ ∘ (aux_sym_918 D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← aux_eq_lem_4477, aux_eq_lem_13155]; exact aux_sym_341 _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← eq_of_linear_map_complex_lem_21, map_apply, ← map_sum]
      simpa [aux_sym_139] using this
    · exact aux_lem_31333 e (by rw [aux_sym_6589, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
        show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, complex_eq_zero_lem_6]) (complex_eq_zero_lem_31 e (aux_sym_341 _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact aux_sym_1112 _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem aux_sym_3395 {a b : Type} (A : Matrix a b ℤ) : aux_sym_3042 ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_6941 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) : aux_sym_2832.aux_sym_358 (aux_sym_2832.aux_sym_283 τ v s) = τ := by ext; simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_283]
theorem aux_eq_lem_8134 {m : ℕ} (δ : aux_sym_5527 m) (y : aux_sym_3583 m ℝ) : aux_sym_135 (aux_sym_47 δ y) = aux_sym_7426 ℂ δ *ᵥ aux_sym_135 y :=
  (eq_of_matrix_lem_759 _ _).trans (congrArg (· *ᵥ aux_sym_135 y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem aux_sym_8472 (M2 : auxDef_12460) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) (aux_sym_1247 : aux_sym_9078.AuxNs459) {γ : aux_sym_5527 n} {β : aux_sym_9078.aux_sym_5458 (g + r)} {δ : aux_sym_5527 B.D.n} (aux_sym_6129 : aux_sym_2832.AuxNs3229 β)
    (hδ : aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ) (ha : e.α * aux_sym_7426 ℚ γ = aux_sym_7426 ℚ δ * e.α)
    (hr : ∀ x, e.ρ (aux_sym_7426 ℚ γ *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x) (h : μ ∈ aux_sym_94 D μ₀) :
    e.σ (aux_sym_7426 ℂ γ *ᵥ μ) = aux_sym_192 β δ (e.σ μ) ∧ aux_sym_3042 ℂ e.α * aux_sym_7426 ℂ γ = aux_sym_7426 ℂ δ * aux_sym_3042 ℂ e.α ∧ ∃ (γ₀ : AuxNs196 g ℂ) (b₀ : aux_sym_8656 g r ℂ),
      (∀ x v S, aux_sym_4416 e x = aux_sym_241 0 0 v S → aux_sym_4416 e (aux_sym_7426 ℂ γ *ᵥ x) = aux_sym_241 0 0 (γ₀ * v) (S + aux_sym_6869 b₀ (γ₀ * v))) ∧
      (aux_sym_9036 (aux_sym_2832.aux_sym_358 (aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)).det * (aux_sym_9078.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : aux_sym_3042 ℂ e.α * aux_sym_7426 ℂ γ = aux_sym_7426 ℂ δ * aux_sym_3042 ℂ e.α := by rw [aux_sym_7426, aux_sym_7426, ← aux_sym_3395, ← aux_sym_3395 δ.1, ← eq_of_matrix_lem_643, ← eq_of_matrix_lem_643]; exact congrArg _ ha
  replace hr : ∀ x, aux_sym_4416 e (aux_sym_7426 ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * aux_sym_4416 e x := fun x => of_linear_map_lem_17 fun φ => by
    rw [aux_sym_7426, ← aux_sym_3395, ← aux_sym_3395 β.1, aux_sym_6485, aux_eq_lem_4021, eq_of_linear_map_complex_lem_21, eq_of_linear_map_complex_lem_21, aux_eq_lem_13155]; exact hr _
  obtain ⟨aux_sym_4537, my, -, aux_sym_7642⟩ := aux_sym_3351 e h
  obtain ⟨aux_sym_9366, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β aux_sym_6129
  have u := SymplecticGroup.symplectic_det (complex_mem_lem_79 β)
  obtain ⟨m1, aux_sym_1112, -⟩ := (aux_sym_9823 g r _ aux_sym_4537).2.2.2 _ aux_sym_9366
  rw [← (aux_sym_1247 _).1] at m1 aux_sym_1112
  refine ⟨((e.pt _ (aux_sym_192 β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, aux_sym_1112.trans ?_⟩).2.symm, ha, ?_⟩
  · change aux_sym_135 (aux_sym_47 δ _) = I • aux_sym_3042 ℂ e.α *ᵥ _
    rw [aux_eq_lem_8134, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show aux_sym_2832.toC (aux_sym_9078.aux_sym_345 β.1) = _ from aux_sym_3395 β.1, aux_sym_7642, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨complex_mem_lem_79 β, fun j => funext fun i => by
    have := congrFun (aux_sym_6129 j) i
    simp [aux_sym_2832.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨h_step_52081, sq, aux_sym_9084, aux_sym_8218, aux_sym_4960, eq⟩ := (((M2 g r).1 ℚ).1 _).1 aux_sym_9366
  obtain rfl : aux_sym_9078.aux_sym_345 γ₀.1 = h_step_52081 := by rw [← (((M2 g r).1 ℚ).2.2 h_step_52081 sq aux_sym_9084 aux_sym_8218).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : aux_sym_2832.aux_sym_358 (aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1) = aux_sym_9078.aux_sym_47 γ₀.1 (aux_sym_2832.aux_sym_358 (e.σ μ).1) := by
    conv_lhs => rw [(aux_sym_1247 _).1, eq, ← ((aux_sym_7414 g r).1 _ aux_sym_4537).1,
      ((aux_sym_7414 g r).2.1 (aux_sym_2832.aux_sym_358 _) aux_sym_4537.2 _ _ ((aux_sym_7414 g r).1 _ aux_sym_4537).2.1).2.2.2.2 _ sq aux_sym_9084 aux_sym_8218 aux_sym_4960, aux_eq_lem_6941, ← (aux_sym_1247 _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S aux_sym_8210]; simp [aux_sym_6869]
  · rw [(aux_sym_7414 g r).2.2.1 β aux_sym_6129, ← pu, ta]
    exact complex_eq_of_det_lem_2 γ₀ (((aux_sym_1247 g).2.1 γ₀).2 _ aux_sym_4537.2).1 aux_sym_4537.2.1 (ta ▸ m1.2.1)
def aux_sym_2124 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem aux_lem_1216 (aux_sym_1090 : auxDef_11792) (M2 : auxDef_12460) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (hc : Lie.aux_sym_8163) (aux_sym_4794 : AuxStruct23.auxDef_9268) (aux_sym_1524 : auxDef_11238)
    (h₀ : μ₀ ∈ aux_sym_8060 D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (aux_sym_3558 D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ), aux_sym_2124 s (F * u) = u.det ^ q * aux_sym_2124 s F) ∧ ∀ μ F, AuxNs564 D μ₀ μ F → aux_sym_2124 s (of F) ≠ 0 ∧
        ∀ (γ : aux_sym_5527 n) (β : aux_sym_9078.aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), aux_sym_2832.AuxNs3229 β → aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ → e.α * aux_sym_7426 ℚ γ = aux_sym_7426 ℚ δ * e.α →
          (∀ x, e.ρ (aux_sym_7426 ℚ γ *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x) → ∀ μ' ∈ aux_sym_94 D μ₀, μ = aux_sym_7426 ℂ γ *ᵥ μ' →
            e.σ μ = aux_sym_192 β δ (e.σ μ') ∧ aux_sym_2124 s ((aux_sym_7426 ℂ γ)ᵀ * of F) * (aux_sym_9078.den β.1 (e.σ μ').1).det *
              B.D.aux_sym_9256 (aux_sym_7426 ℂ δ) (e.σ μ').2 ^ q = aux_sym_2124 s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := aux_sym_4794 B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := matrix_complex_eq_lem_36 e
  obtain ⟨aux_sym_1951, hm⟩ := linear_map_complex_eq_lem_4 e ε hε
  obtain ⟨lam, hl⟩ := aux_lem_29281 e aux_sym_1090
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (aux_sym_6671.aux_sym_3558 B.D.L B.D.y₀)) ℂ) (δ δ' : aux_sym_5046 B.D.n ℂ), δᵀ * aux_sym_9261 B.D.L ℂ * δ = aux_sym_9261 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * aux_sym_9261 B.D.L ℂ * δ * (aux_sym_3042 ℂ e.α * (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : aux_sym_9261 B.D.L ℂ * δ = δ'ᵀ * aux_sym_9261 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (aux_sym_3042 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_7 B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * AuxStruct23.aux_sym_304 B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : AuxStruct23.aux_sym_304 B.D B₀ y = AuxStruct23.aux_sym_304 B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ aux_sym_94 D μ₀, LinearMap.det (aux_sym_8611 e ε lam ((AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ).2)ᵀ * aux_sym_9261 B.D.L ℂ * aux_sym_3042 ℂ e.α) (e.σ μ).1 ∘ₗ
      auxDef (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)) aux_sym_1951) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (auxDef _ _), show LinearMap.id = aux_decl_406 q (1 : aux_sym_5046 n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, det_linear_map_of_matrix_lem e ε aux_sym_1090 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, aux_sym_6869]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (aux_sym_3351 e h).2.1, aux_sym_9036]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : AuxNs564 D μ₀ μ F) => det_linear_map_eq_lem_3 (aux_decl_406 q (of F)ᵀ) _ _ (fun p =>
    (aux_eq_lem_9693 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨aux_decl_406 q R p, funext fun t => by rw [eq_of_matrix_complex_lem_34, eq_of_matrix_complex_lem_34, mulVec_mulVec, a, one_mulVec]⟩)
    (complex_iff_lem_12 e ε aux_sym_1090 hl aux_sym_9823 l1 hc aux_sym_1524 h₀ hs f (fr _ (aux_sym_3351 e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → aux_sym_3583 (aux_sym_3558 D μ₀) ℂ) ≃ₗ[ℂ] aux_sym_3382 D g q (aux_sym_6671.aux_sym_3558 B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [aux_sym_2124], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := aux_sym_5331 (κ := Fin n × Fin (aux_sym_3558 D μ₀))
    { toFun c := aux_decl_406 q (of fun i j => c (i, j))ᵀ ∘ₗ auxDef (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)) aux_sym_1951 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, aux_sym_2124 s F = LinearMap.det (aux_decl_406 q Fᵀ ∘ₗ auxDef (β * ((aux_sym_9261 B.D.L ℂ)⁻¹ * Cᵀ)) aux_sym_1951 ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, aux_lem_31598, LinearMap.comp_assoc, LinearMap.det_comp, det_eq_lem_33, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * aux_sym_2124 s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ aux_sym_6129 hδ ha hr μ' h' rfl
  obtain ⟨aux_sym_1403, ha, γ₀, b₀, hr, h4⟩ := aux_sym_8472 e M2 aux_sym_7414 aux_sym_9823 aux_sym_1247 aux_sym_6129 hδ ha hr h'
  have h2 := (det_linear_map_of_matrix_lem e ε aux_sym_1090 hl hm _ _ _ ha hr).symm.trans (k (aux_decl_406 q (aux_sym_7426 ℂ γ)))
  rw [← LinearMap.comp_assoc, ← aux_lem_31598, ← transpose_transpose (aux_sym_7426 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (aux_eq_lem_15457 hδ) (aux_eq_lem_10532 δ).1, aux_sym_1403] at h2
  have my := (aux_sym_3351 e h').2.1
  have h_step_470 : aux_sym_47 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ h_step_470).2.2.2.2.2 (aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2 :) ⟨h_step_470, by
    change (ad B.D.L ℝ (aux_sym_47 δ (e.σ μ').2)).map ofReal * (aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2) = I • (aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2)
    rw [← complex_eq_lem_106, aux_eq_lem_8134, ← Matrix.mul_assoc, ← aux_eq_lem_13218 hδ, Matrix.mul_assoc, complex_eq_lem_106, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (aux_eq_lem_10532 δ).1)).trans (fr _ my).1.2.2⟩
  replace b : aux_sym_7426 ℂ δ * AuxStruct23.aux_sym_304 B.D B₀ (e.σ μ').2 = AuxStruct23.aux_sym_304 B.D B₀ (aux_sym_47 δ (e.σ μ').2) * u := b
  have h3 : (C * (aux_sym_7426 ℂ δ⁻¹ * AuxStruct23.aux_sym_304 B.D B₀ (aux_sym_47 δ (e.σ μ').2))).det * B.D.aux_sym_9256 (aux_sym_7426 ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (aux_sym_7426 ℂ δ⁻¹), (aux_eq_lem_10532 δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨aux_sym_1403, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end AuxNs1671.AuxNs5249
