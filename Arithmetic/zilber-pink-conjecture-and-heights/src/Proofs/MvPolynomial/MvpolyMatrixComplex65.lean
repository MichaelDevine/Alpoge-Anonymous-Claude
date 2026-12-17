import Proofs.MvPolynomial.MvpolyMatrixRingHomEq24
import Proofs.Matrix.MatrixSubmoduleLinearMap87

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs674
open aux_sym_6671 aux_sym_4729.K aux_sym_4729.AuxNs924 Matrix MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem aux_lem_1680 (h : aux_sym_1633 R a) (l : R ≤ R') : aux_sym_1633 R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => aux_sym_8505 (u.2 i) l⟩⟩
theorem aux_lem_29780 (h : aux_sym_1633 R a) (p : aux_sym_5591 a a') : aux_sym_1633 R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨aux_sym_2030 p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem aux_lem_7535 (h : aux_sym_5591 a a') (k : aux_sym_5591 b b') (l : aux_sym_5591 c c') : aux_sym_5591 (aux_sym_178 a b c) (aux_sym_178 a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [aux_sym_178, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem aux_lem_10519 (g : aux_sym_6058 R) (n : aux_sym_178 a b c ≠ 0) (h : aux_sym_1633 R a) (k : aux_sym_1633 R b) (l : aux_sym_1633 R c) : aux_sym_1633 (A 1 R) (aux_sym_178 a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := prod_lem_103 (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine aux_sym_8505 ((congrArg _ ?_).mp this) (aux_le_lem_5047 g)
  simp only [aux_sym_178, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem of_complex_lem_271 {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : aux_sym_5591 (s y) a) : aux_sym_5085 X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [aux_eq_lem_10476 h, v y hy, mul_zero]
theorem aux_sym_4764 (n : a ≠ 0) : ∃ i p, aux_sym_5591 a p ∧ p i = 1 ∧ ∀ q, aux_sym_5591 a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem of_complex_eventually_lem_7 (iso : auxDef_388) {T : (κ × κ' × κ' → ℂ) → Prop} (d : aux_sym_7604 R T) (a0 : a ≠ 0) (aux_sym_3389 : b ≠ 0) (h : ∀ p₁ p, aux_sym_5591 a p₁ → aux_sym_5591 b p →
    T (aux_sym_178 p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (aux_sym_178 q.1 q.2 q.2) → aux_sym_5591 a q.1 ∧ aux_sym_5591 b q.2) : aux_sym_1633 (A 16 R) b := by
  obtain ⟨⟨i, p₁, aux_sym_1323, e1, u1⟩, j, p, q, e, u⟩ := And.intro (aux_sym_4764 a0) (aux_sym_4764 aux_sym_3389)
  have : aux_sym_2733 (aux_sym_4813 g) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 g) d).comp
  have k : aux_sym_7604 (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := aux_lem_3209 g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.aux_le_lem_2368 1 R)) (aux_le_lem_3231 g _) k ⟨e1, e, (h _ _ aux_sym_1323 q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ aux_sym_1323 q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact aux_lem_29780 ⟨aux_sym_2030 q aux_sym_3389, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (aux_sym_6886 q)
theorem matrix_complex_ne_zero_lem_7 {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, aux_sym_1633 R (z y) ∧ aux_sym_1633 R (z' y)) {L : Matrix κ κ' ℂ} (h_step_43083 : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ auxDef_6426 ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 aux_sym_6198 using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : aux_sym_2733 (aux_sym_4813 g) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 g) (x y) 0 := fun y => ⟨fun i => hx y ▸ aux_sym_6198 y i.1⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : aux_sym_7604 (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := aux_lem_3209 g
  have c1 : aux_decl_368 ℂ Unit ≤ A 1 R := aux_le_lem_3231 g _
  have c2 : aux_decl_368 ℂ (Matrix κ κ' ℂ) ≤ A 1 R := aux_le_lem_3231 g _
  have aux_sym_8407 : aux_sym_6058 (A 1 R) := g.trans (P.aux_le_lem_2368 1 R)
  have l := P.aux_le_lem_2368 2 (A 1 R)
  obtain ⟨L', ⟨l1, aux_sym_1247⟩, aux_sym_2187⟩ := (AuxNs366.aux_lem_6471 _ _ _ aux_sym_8407 c1 c2 _ k () () L ⟨h_step_43083, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, AuxNs366.aux_sym_8548.1 _ _ _ (aux_sym_8407.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) aux_sym_2187, fun y hy i j => ?_⟩
  have := aux_sym_1247 ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem of_matrix_complex_lem_8 {L : Matrix κ κ' ℂ} (l : auxDef_6426 ℂ R L) (h : aux_sym_1633 R b) (z : L *ᵥ b ≠ 0) : aux_sym_1633 (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : aux_sym_2733 (aux_sym_4813 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 g) L 0 := ⟨l⟩
  have k : auxDef_6426 ℂ ((aux_sym_4813 g).aux_sym_326 9) (L *ᵥ x) := aux_sym_13 _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => aux_sym_8505 (k (i, ())) (aux_le_lem_1210 g 9)⟩

end aux_sym_4729.aux_sym_6445.AuxNs674
