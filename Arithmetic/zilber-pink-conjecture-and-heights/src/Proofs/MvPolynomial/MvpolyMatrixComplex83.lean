import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero8
import Proofs.MvPolynomial.MvpolyMatrixDetDefs16

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816)
open AuxNs2714 (hom)
variable {D : AuxStruct54} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y₀ : aux_sym_3583 D.n ℝ}
  {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {𝒞 : aux_sym_3583 D.n ℝ → Prop}
theorem aux_sym_216 (c : AuxStruct245 D β cd) (it : aux_sym_2962.auxDef_4442) (pr : aux_sym_10278.compactDef_4) (z : aux_sym_6058 Z) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (aux_sym_7418 : AuxStruct23.aux_sym_7418 D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : aux_sym_10430 β α q δ) (q0 : 0 < q) (aux_sym_5270 : k ≠ 0) (c₀ : 𝒞 y₀) (fx : aux_sym_816 α y₀ = y₀) (li : ∀ u a, aux_sym_2962.complexEventuallyNhdsDef_25 D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (aux_sym_816 α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (aux_decl_190 D + 1) → Fin r)
    (n₀ : W.aux_decl_357 D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (aux_decl_190 D + 1) * (Δ * (w * (aux_decl_190 D + 1) + 1) ^ aux_decl_190 D + 1)) (hj : j = w * (aux_decl_190 D + 1) + 1)
    (l : aux_decl_190 D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (aux_decl_190 D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.AuxStruct153 (M * q) k (f · i)) → aux_sym_7591 D f → n ≤ Δ * (k + 1) ^ aux_decl_190 D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.AuxStruct153 (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, aux_sym_1701 Z (t * η y i)) ∧ ∀ i, aux_sym_1701 Z (t * (k * (δ y ^ w * η (aux_sym_816 α y) i)))) :
    aux_sym_3715 D (aux_sym_1701 (A 11 Z)) j η fun y I => W.aux_decl_357 D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : aux_sym_3583 D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (aux_sym_816 α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (aux_decl_190 D + 1) → Fin r) → aux_sym_3583 D.n ℝ → ℂ, ∀ I y, N I y = W.aux_decl_357 D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : aux_sym_3583 D.n ℝ → ℂ, ∀ y, N' y = W.aux_decl_357 D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have aux_sym_1305 := aux_lem_5866 aux_sym_7418
  have f1 : ∀ i, D.AuxStruct153 (M * q) w (η · i) := fun i => aux_lem_14267 (aux_sym_1305 i) (dvd_mul_right M q)
  have f2 : ∀ i, D.AuxStruct153 (M * q) w (η' · i) := fun i => aux_lem_7548 (of_complex_lem_757 k (h.aux_sym_4243 M w _ (aux_sym_1305 i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have aux_sym_2616 : ∀ I, D.AuxStruct153 M (w * j) (N I) := fun I => aux_lem_7548 (hj ▸ aux_sym_7250 (pr D M w r η β I M0 aux_sym_7414 aux_sym_1305 c.bs).1 w) fun y _ => hN I y
  have aux_sym_9157 : D.AuxStruct153 (M * q) (w * j) N' :=
    aux_lem_7548 (hj ▸ aux_sym_7250 (pr D _ w r η' β I₀ (mul_pos M0 q0) (aux_sym_7414.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have aux_sym_3991 := fun I => aux_lem_14267 (aux_sym_2616 I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (aux_sym_816 α y) := fun y m => by
    have := c.aux_eq_lem_6319 (g := fun x => k * δ x ^ w) (s := fun x => η (aux_sym_816 α x) ∘ I₀) (fun i => h.ne.2.2 _ (aux_sym_1305 _).1.1)
      ((aux_decl_241 D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (aux_sym_1305 _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (aux_sym_816 α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (aux_sym_816 α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, aux_sym_1701 Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, aux_sym_6713, G, g1, ⟨x₁, x1, aux_sym_9368⟩, g2⟩ := aux_sym_138 c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at aux_sym_6713
  have kl : ∀ H, D.AuxStruct153 (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.aux_sym_10829 g1.1.1 a.1.1 (s _ (Nat.add_le_add_right aux_sym_6713 _) _ (aux_lem_6664 g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => aux_sym_9368 (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, aux_sym_6438⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (aux_decl_190 D + 1) → Fin r) → ℂ, (∀ y o, aux_sym_1701 (A 7 Z) (a y o) ∧ aux_sym_1701 (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (aux_decl_190 D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (aux_sym_7418.2 j _).1 (aux_sym_2616 I)
  have aux_sym_2344 := aux_sym_6445.aux_le_lem_2368 7 Z
  obtain ⟨Q, ρ, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := exists_of_mvpoly_complex_lem_2 (Z := A 7 Z) ((aux_sym_10768 z).aux_sym_8675 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans aux_sym_2344), l'.2.1.trans aux_sym_2344,
    by simpa using l'.2.2.trans aux_sym_2344⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨aux_lem_7231 (t1 y y.2 i) aux_sym_2344, aux_lem_7231 (t2 y y.2 i) aux_sym_2344⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (aux_sym_1323 _).1] at aux_sym_1492 aux_sym_4257 aux_sym_9620
  have aux_sym_2362 := fun I => aux_lem_1535 f1 (aux_sym_1323 I).1
  have aux_sym_7635 := fun I => kl _ (aux_lem_22914 (aux_lem_6664 (aux_sym_2362 I) (aux_sym_3991 I₀)) (aux_lem_6664 (aux_sym_3991 I) (aux_sym_2362 I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (aux_sym_6438 ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * aux_sym_1492 ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have aux_sym_4725 := kl _ (aux_lem_22914 (aux_lem_6664 (aux_lem_1535 f2 (aux_sym_1323 I₀).1) (aux_sym_3991 I₀)) (of_complex_lem_757 ρ (aux_lem_6664 aux_sym_9157 (aux_sym_2362 I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (aux_sym_6438 ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * aux_sym_4257 ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have aux_sym_6544 := right_ne_zero_of_mul aux_sym_9620
  have aux_sym_5959 := aux_sym_6944 c it h m₀ fx li (aux_sym_2362 I₀).1.1 (aux_sym_2616 I₀).1.1 aux_sym_6544 n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero aux_sym_5270 (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := aux_sym_4725 y m
      simp only [e1 (aux_sym_1323 _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ aux_sym_5270)
  have aux_sym_1186 := div_ne_zero aux_sym_6544 n1
  refine ⟨_, Q, inv_ne_zero aux_sym_1186, fun I => ⟨(aux_sym_1323 I).1, aux_eq_lem_9196 4 7 Z ▸ (aux_sym_1323 I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ aux_sym_1186).2
    (sub_eq_zero.1 ((c.aux_sym_10829 (aux_sym_2616 I₀).1.1 (aux_lem_22914 (of_complex_lem_757 _ (aux_sym_3991 I)) (aux_sym_2362 I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -aux_sym_7635 I x m - N I x * aux_sym_5959 x m
end aux_sym_4729.aux_sym_6445.AuxNs3854
