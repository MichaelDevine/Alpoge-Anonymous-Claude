import Proofs.MvPolynomial.MvpolyMatrixRingHom43
import Proofs.MvPolynomial.MvpolyMatrixComplex95
import Proofs.MvPolynomial.MvpolyMatrixDet208

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816)
open AuxNs2714 (hom)
variable {D : AuxStruct54} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y₀ : aux_sym_3583 D.n ℝ}
  {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {𝒞 : aux_sym_3583 D.n ℝ → Prop}
theorem aux_sym_138 [Fintype κ] (c : AuxStruct245 D β cd) (z : aux_sym_6058 Z) {V : aux_sym_3583 D.n ℝ → κ → ℂ} (aux_sym_4243 : ∀ i, D.AuxStruct153 M w (V · i)) (I₀ : Fin (aux_decl_190 D + 1) → κ)
    (m₀ : y₀ ∈ D.X) (n₀ : W.aux_decl_357 D β (fun x => V x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (aux_decl_190 D + 1) * (Δ * (w * (aux_decl_190 D + 1) + 1) ^ aux_decl_190 D + 1))
    (l : aux_decl_190 D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.AuxStruct153 M k (f · i)) → aux_sym_7591 D f → n ≤ Δ * (k + 1) ^ aux_decl_190 D)
    (s : ∀ k ≤ w * d₀, ∀ u, D.AuxStruct153 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, aux_sym_1701 Z (t * V y i)) :
    ∃ k ≤ Fintype.card κ * (w * d₀), ∃ G, D.AuxStruct153 M k G ∧ (∃ x ∈ D.X, G x ≠ 0) ∧ ∀ y, 𝒞 y → ∀ J, ∃ a b : ℂ, (aux_sym_1701 (A 7 Z) a ∧ aux_sym_1701 (A 7 Z) b) ∧
      b * W.aux_decl_357 D β (fun x => V x ∘ J) y ^ w = a * W.aux_decl_357 D β (fun x => V x ∘ I₀) y ^ w ∧ (G y ≠ 0 → b ≠ 0) := by
  classical
  choose! t t0 t1 using fun y h => (v y h).2
  obtain ⟨p, p0, p1⟩ : ∃ p : κ → Option (Fin (aux_decl_190 D + 1)) → κ, (∀ i, p i none = i) ∧ ∀ i l, p i (some l) = I₀ l :=
    ⟨fun i o => o.elim i I₀, fun _ => rfl, fun _ _ => rfl⟩
  have aux_sym_7755 : Fintype.card (Option (Fin (aux_decl_190 D + 1))) ≤ Z := by simpa using l.1
  have k : ∀ i, ∃ d ≤ d₀, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous d ∧ AuxNs30 (A 4 Z) Q ∧ (∀ x ∈ D.X, eval (fun o => V x (p i o)) Q = 0) ∧
      ∃ x ∈ D.X, eval (fun o => V x (p i o)) (pderiv none Q) ≠ 0 := fun i => by
    obtain ⟨P, a1, a2, a3⟩ := aux_decl_297 (Δ := Δ) (w := w) (fun (x : D.X) o => V x (p i o)) fun j m P a b =>
      dim _ m (fun x k => eval (fun o => V x (p i o)) (P k)) (fun k => aux_lem_1535 (fun o => aux_sym_4243 _) (a k)) b
    have e0 : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d₀ ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 :=
      ⟨P, a1, hd ▸ a2, fun x m => a3 ⟨x, m⟩⟩
    have ex : ∃ d, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 := ⟨d₀, e0⟩
    have le := Nat.find_min' ex e0
    obtain ⟨P, a1, a2, a3⟩ := Nat.find_spec ex
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := aux_sym_9384 z aux_sym_7755 (le.trans l.2.1) (x := fun (y : {y // 𝒞 y}) o => t y * V y (p i o)) (fun y o => t1 y y.2 _) a2 a1
      fun y => (hom a2 _ _).trans (mul_eq_zero_of_right _ (a3 y (v y y.2).1))
    have aux_sym_4065 := s _ (Nat.mul_le_mul_left w le) _ (aux_lem_1535 (u := fun x o => V x (p i o)) (fun o => aux_sym_4243 _) aux_sym_1492) fun y h =>
      (mul_eq_zero.1 ((hom aux_sym_1492 _ _).symm.trans (aux_sym_9620 ⟨y, h⟩))).resolve_left (pow_ne_zero _ (t0 y h))
    exact ⟨_, le, Q, aux_sym_1492, aux_sym_4257, aux_sym_4065, mvpoly_eval_ne_zero_of_complex_lem_2 c (u := fun x o => V x (p i o)) (fun o => (aux_sym_4243 _).1.1) aux_sym_1492 aux_sym_1323 aux_sym_4065
      (fun j a T b e => by_contra fun n => Nat.find_min ex a ⟨T, n, b, e⟩) m₀ (by simp only [p1]; exact n₀)⟩
  choose d d1 Q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 using k
  have fg := fun i => aux_lem_1535 (u := fun x o => V x (p i o)) (fun o => aux_sym_4243 _) ((aux_sym_1323 i).pderiv (i := none))
  obtain ⟨x, x1, aux_sym_9368⟩ := c.aux_sym_9042 _ fun i => (fg i).1.1
  refine ⟨_, Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul_left w ((Nat.sub_le _ 1).trans (d1 i)), _,
    of_complex_lem_914 Finset.univ fun i _ => fg i, ⟨x, x1, Finset.prod_ne_zero_iff.2 fun i _ e => (aux_sym_9620 i).elim fun u h => h.2 (aux_sym_9368 i e u h.1)⟩,
      fun y h J => ?_⟩
  have al : ∀ i o, aux_sym_1701 (A 6 Z) (eval (fun o => t y * V y (p i o)) (pderiv o (Q i))) := fun i o =>
    aux_lem_7231 (of_complex_lem_731 (Z := A 5 Z) ((aux_sym_10768 z).aux_sym_8675 5) (aux_sym_7755.trans (aux_sym_6445.aux_le_lem_2368 5 Z)) (AuxNs924.aux_sym_2248 (mvpoly_lem_186 (Z := A 4 Z) ((aux_sym_10768 z).aux_sym_8675 4) (aux_sym_1492 i) o) (aux_eq_lem_9196 1 4 Z).le)
      fun o => aux_lem_7231 (t1 y h _) (aux_sym_6445.aux_le_lem_2368 5 Z)) (aux_eq_lem_9196 1 5 Z).le
  have aux_sym_6523 := aux_sym_6445.aux_le_lem_2368 6 Z
  refine ⟨_, _, ⟨aux_eq_lem_9196 1 6 Z ▸ det_of_matrix_complex_lem_9 (Z := A 6 Z) ((aux_sym_10768 z).aux_sym_8675 6) (by omega) (l.2.2.trans aux_sym_6523)
    (a := of fun i k => eval (fun o => t y * V y (p (J i) o)) (pderiv (some k) (Q (J i)))) fun i k => al _ _,
      aux_eq_lem_9196 1 6 Z ▸ prod_of_complex_lem_8 (Z := A 6 Z) ((aux_sym_10768 z).aux_sym_8675 6) (by omega) (l.2.2.trans aux_sym_6523) fun i => al (J i) none⟩, ?_, fun g =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)⟩
  · rw [← mul_pow, ← mul_pow]
    refine congrArg (· ^ w) (det_prod_eq_of_complex_lem (ρ := fun k => row β (V · (I₀ k)) y) (ρ' := fun i => row β (V · (J i)) y) fun i => ?_)
    have := aux_sym_2024 c (u := fun x o => V x (p (J i) o)) (fun o => (aux_sym_4243 _).1.1) (aux_sym_1323 _) (aux_sym_4257 _) (v y h).1
    simp only [Fintype.sum_option, p0, p1] at this
    simp only [hom (aux_sym_1323 _).pderiv, mul_smul, ← Finset.smul_sum, ← smul_add, this, smul_zero]
  · rw [zero_sub, hom (aux_sym_1323 _).pderiv]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (t0 y h)) (Finset.prod_ne_zero_iff.1 g _ (Finset.mem_univ _)))
theorem aux_sym_9001 (z : aux_sym_6058 Z) {r' a : ℕ} {η₁ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {η' : aux_sym_3583 D.n ℝ → Fin r' → ℂ} (p : 0 < a) (l : a ≤ Z ∧ r' ≤ Z)
    (h : aux_sym_3715 D (aux_sym_1701 Z) 1 η' fun y i => η y i ^ a) (h' : aux_sym_3715 D (aux_sym_1701 Z) 1 η' fun y i => η₁ y i ^ a) : ∃ k : ℂ, k ≠ 0 ∧ ∀ y ∈ D.X, aux_sym_1633 Z (η' y) →
      ∃ s : ℂ, s ≠ 0 ∧ (∀ i, aux_sym_1701 (A 3 Z) (s * η y i)) ∧ ∀ i, aux_sym_1701 (A 3 Z) (s * (k * η₁ y i)) := by
  obtain ⟨t, P, t0, e⟩ := h
  obtain ⟨t', P', t1, e'⟩ := h'
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (t / t') p
  refine ⟨k, fun u => div_ne_zero t0 t1 (by rw [← hk, u, zero_pow p.ne']), fun y m ⟨_, σ, s0, s1⟩ => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (σ / t) p
  have al : ∀ (T : MvPolynomial (Fin r') ℂ) (u : ℂ), T.IsHomogeneous 1 → (∀ μ, aux_sym_1701 Z (T.coeff μ)) → u ^ a = σ * eval (η' y) T →
      aux_sym_1701 (A 3 Z) u := fun T u a b e => aux_eq_lem_9196 2 1 Z ▸ aux_lem_32291 (Z := A 1 Z) ((aux_sym_10768 z).aux_sym_8675 1) p (l.1.trans (aux_sym_6445.aux_le_lem_2368 1 Z)) (of_complex_lem_731 z (by simpa using l.2)
        ⟨a.totalDegree_le.trans (le_trans (by decide) z), b⟩ s1) (by rw [hom a, pow_one, e])
  refine ⟨s, fun u => div_ne_zero s0 t0 (by rw [← hs, u, zero_pow p.ne']), fun i => al _ _ (e i).1 (e i).2.1 ?_,
    fun i => al _ _ (e' i).1 (e' i).2.1 ?_⟩
  · rw [mul_pow, hs, show η y i ^ a = _ from (e i).2.2 y m]; field_simp
  · rw [mul_pow, mul_pow, hs, hk, show η₁ y i ^ a = _ from (e' i).2.2 y m]; field_simp
end aux_sym_4729.aux_sym_6445.AuxNs3854
