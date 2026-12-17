import Proofs.MvPolynomial.MvpolyDetCard
import Proofs.MvPolynomial.MvpolyPolyMatrix9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs2267

variable {s r : ℕ} {φ : Type} (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r)

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : aux_sym_388 a p) : aux_sym_388 b p :=
  (aux_lem_31905 σ σ a b p 0).1 h hp

private theorem mvpoly_lem_226 {σ : Type} (v : σ) : aux_sym_388 1 (X v : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 v

private theorem aux_sym_413 {σ : Type} : aux_sym_388 1 (1 : MvPolynomial σ ℤ) := by
  have h := (aux_lem_31905 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem mvpoly_lem_83 {σ : Type} : aux_sym_388 1 (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.1

private theorem aux_lem_3187 (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    aux_sym_388 1 (P.aux_sym_288 (auxDef_10086 (γ := 𝓛.γ)) j l k) := by
  unfold aux_sym_3711.aux_sym_288
  split_ifs
  · exact mvpoly_lem_226 _
  · exact aux_sym_413
  · exact mvpoly_lem_83

private theorem aux_lem_7647 (j : ℕ) :
    aux_sym_388 ((s + r) * (1 + (s + r))) (detDef_24 (γ := 𝓛.γ) P j) := by
  have h := (aux_lem_31905 (𝓛.γ ⊕ aux_sym_758 s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.aux_sym_288 (auxDef_10086 (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => aux_lem_3187 P 𝓛 j _ _)
  simpa [detDef_24, Fintype.card_fin] using h

private theorem aux_lem_13305 {g : ℕ} (h_step_52938 : 𝓛.AuxNs32 g) :
    aux_sym_388 (r * (2 * g + r)) (auxDef_3176 (φ := φ) 𝓛) := by
  have hρ : ∀ i, aux_sym_388 g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (aux_lem_31905 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (h_step_52938.2.2 i) _
  have hd : ∀ i (k : Fin r), aux_sym_388 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (aux_lem_31905 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have aux_sym_6395 := (aux_lem_31905 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at aux_sym_6395
  exact (aux_lem_31905 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ aux_sym_758 s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 aux_sym_6395 _

private theorem aux_lem_32911 [Fintype φ] {D W T θ e t g : ℕ} (h_step_10179 : cardDef_60 D W T θ e t g P 𝓛)
    (i : auxDef_14162 s r φ) : aux_sym_388 ((g + 2) ^ 4) (auxDef_3914 P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := h_step_10179.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact aux_sym_6714 h1 (mvpoly_lem_226 _)
  · exact aux_sym_6714 h1 (mvpoly_lem_226 _)
  · exact aux_sym_6714 h1 (mvpoly_lem_226 _)
  · refine aux_sym_6714 ?_ (aux_lem_7647 P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show aux_sym_388 _ (aux_sym_10066 j f (k, k))
    simp only [aux_sym_10066, le_refl, ↓reduceIte]
    exact aux_sym_6714 h1 (mvpoly_lem_226 _)
  · refine aux_sym_6714 ?_ (aux_lem_13305 𝓛 h_step_10179.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R)

private theorem prod_eq_lem_55 (g : ℕ) :
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) = ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g := by
  simp [aux_decl_360, map_prod, map_pow]

private theorem prod_lem_6 (g : ℕ) (k : auxDef_14162 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    aux_sym_636 c x (aux_decl_9 P 𝓛 g k a) =
      aux_sym_636 c x a * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ (aux_sym_203 g - k i) := by
  simp [aux_decl_9, map_mul, map_prod, map_pow]

private theorem aux_lem_2953 (hFE : prodDef_80) {g : ℕ}
    (h_step_43002 : ∀ k a, aux_sym_388 ((g + 2) ^ 4) a → aux_sym_388 ((g + 2) ^ 20) (aux_decl_9 P 𝓛 g k a))
    (E : R) (hE : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : aux_sym_388 ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ aux_sym_758 s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      aux_sym_636 c x a = E * aux_sym_636 c x A := by
  have h_step_42058 : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [← prod_eq_lem_55, mul_comm]; exact hE
  have h := hFE R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g) 0 E
    (aux_sym_636 c x a) (fun _ => Nat.zero_le _) h_step_42058
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨aux_decl_9 P 𝓛 g 0 a, (h_step_43002 0 a ha).1, ?_⟩
  rw [prod_lem_6]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem mvpoly_le_lem_24 [DecidableEq φ] (hFE : prodDef_80) {g : ℕ}
    (h_step_43002 : ∀ k a, aux_sym_388 ((g + 2) ^ 4) a → aux_sym_388 ((g + 2) ^ 20) (aux_decl_9 P 𝓛 g k a))
    (E : R) (hE : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1) (i : auxDef_14162 s r φ) :
    ∃ a', aux_sym_636 c x (auxDef_3914 P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ aux_sym_758 s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * aux_sym_636 c x A := by
  have h_step_42058 : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [← prod_eq_lem_55, mul_comm]; exact hE
  have hk : ∀ i', aux_sym_227 i 1 i' ≤ aux_sym_203 g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold aux_sym_227 aux_sym_203
    split_ifs <;> omega
  have h := hFE R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g)
    (aux_sym_227 i 1) E 1 hk h_step_42058
  have aux_sym_8200 : ∏ i', aux_sym_636 c x (auxDef_3914 P 𝓛 i') ^ aux_sym_227 i 1 i' = aux_sym_636 c x (auxDef_3914 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [aux_sym_227]
    · intro b _ hb; simp [aux_sym_227, hb]
    · simp
  rw [aux_sym_8200] at h
  refine ⟨E * aux_sym_636 c x (aux_decl_9 P 𝓛 g (aux_sym_227 i 1) 1), ?_,
    aux_decl_9 P 𝓛 g (aux_sym_227 i 1) 1, (h_step_43002 _ 1 (aux_sym_6714 (Nat.one_le_pow _ _ (by omega)) aux_sym_413)).1, rfl⟩
  rw [prod_lem_6, map_one]
  linear_combination h

end AuxNs2267

open AuxNs2267 in
theorem aux_lem_16542 : AuxNs2267 := by
  intro hFE h_step_34781 aux_sym_5952 s r D W T θ e t g φ _ _ P 𝓛 h_step_10179 h_step_43002 R _ c x E hE q q' z
  have key : ∀ i, q' (aux_sym_636 c x (auxDef_3914 P 𝓛 i)) := fun i =>
    ⟨aux_lem_2953 P 𝓛 c x hFE h_step_43002 E hE _ (aux_lem_32911 P 𝓛 h_step_10179 i),
      mvpoly_le_lem_24 P 𝓛 c x hFE h_step_43002 E hE i⟩
  have aux_sym_3753 : q' 1 := by
    have h1 : aux_sym_388 ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      aux_sym_6714 (Nat.one_le_pow _ _ (by omega)) aux_sym_413
    obtain ⟨A, hA, hA'⟩ := aux_lem_2953 P 𝓛 c x hFE h_step_43002 E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (aux_sym_636 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact aux_sym_3753
    · exact key (.inr (.inr (.inl ())))
  · rw [← (h_step_34781 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => aux_sym_636 c x (aux_sym_271 l)) _)
    rw [aux_sym_5952 s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end aux_sym_5167.AuxNs1036
