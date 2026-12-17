import Proofs.MvPolynomial.MvpolyMatrixDet184
import Proofs.MvPolynomial.MvpolyPolyMatrix156

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991

namespace AuxNs4830

variable {s r : ℕ} {φ : Type}

theorem prod_eq_lem_85 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : auxDef_14162 s r φ → R) (i₀ : auxDef_14162 s r φ) (n : ℕ) :
    ∏ i, F i ^ AuxNs3991.aux_sym_227 i₀ n i = F i₀ ^ n := by
  simp [AuxNs3991.aux_sym_227, pow_ite]

theorem aux_sym_9974 {ι : Type} [Fintype ι] (κ : AuxNs38 ι) (D W : ℕ) :
    κ.aux_sym_308 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold AuxNs38.aux_sym_308
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_lem_238 {κ : AuxNs38 (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.auxDef_3529 W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem aux_le_lem_6468 [Fintype φ] [DecidableEq φ] {P : aux_sym_3711 s r φ} {D W T θ g : ℕ}
    (hP : P.AuxNs4519 W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : auxDef_14162 s r φ) : auxDef_1022 P D W j f i ≤ aux_sym_203 g := by
  obtain ⟨-, -, -, h_step_3829, hG, -⟩ := hP
  have h1 := aux_sym_9974 (P.shape f) D W
  have h2 := sum_lem_238 (h_step_3829 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : auxDef_14162 s r φ) n, AuxNs3991.aux_sym_227 i₀ n i ≤ n := fun i₀ n => by
    unfold AuxNs3991.aux_sym_227
    split_ifs <;> omega
  have hk : auxDef_1022 P D W j f i ≤ (P.shape f).aux_sym_308 D W + P.G j := by
    have h5 := hs (auxDef_10874 (P.shape f).real) ((P.shape f).aux_sym_308 D W)
    have aux_sym_10106 := hs auxDef_12527 (P.G j)
    simp only [auxDef_1022, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold aux_sym_203
  nlinarith

theorem prod_lem_96 [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ auxDef_1022 P D W j f i =
      aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^ (P.shape f).aux_sym_308 D W *
        aux_sym_636 c x (size (P.shape f).real) ^ P.G j := by
  simp only [auxDef_1022, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_85]
  cases (P.shape f).real
  · simp [auxDef_3914, auxDef_10874, size]
  · simp only [↓reduceIte, prod_eq_lem_85]
    simp [auxDef_3914, auxDef_10874, auxDef_12527, size]

end AuxNs4830

open AuxNs4830 in
theorem aux_lem_20694 : AuxNs4830 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_step_10179 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_step_10179
  have hden : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [mul_comm, ← hE]
    simp [aux_decl_360, map_prod, map_pow]
  have key := hFE R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g)
    (auxDef_1022 P D W j f) E (aux_sym_636 c x (prodDef_51 P 𝓛 D T j f))
    (fun i => aux_le_lem_6468 hP (by omega) j f i) hden
  rw [prod_lem_96] at key
  calc z.β (some j) f * u ^ κ.aux_sym_308 D W * v ^ P.G j
      = E * (aux_sym_636 c x (prodDef_51 P 𝓛 D T j f) * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^
          (aux_sym_203 g - auxDef_1022 P D W j f i)) * (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) ^
          (P.shape f).aux_sym_308 D W * aux_sym_636 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, auxDef_7563, optionDef_74, aux_decl_9, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = aux_sym_636 c x (prodDef_51 P 𝓛 D T j f) := key
    _ = _ := by simp [z, auxDef_7563, prodDef_51, map_prod, map_pow]

end aux_sym_5167.AuxNs1036

end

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
    (aux_lem_31905 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1
        (h_step_52938.2.2 i) _
  have hd : ∀ i (k : Fin r), aux_sym_388 (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (aux_lem_31905 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have aux_sym_6395 := (aux_lem_31905 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r)
      (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k)
        (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at aux_sym_6395
  exact (aux_lem_31905 ((𝓛.γ ⊕ Fin s) ⊕ Fin r)
      (𝓛.γ ⊕ aux_sym_758 s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 aux_sym_6395 _

private theorem aux_lem_32911 [Fintype φ] {D W T θ e t g : ℕ}
    (h_step_10179 : cardDef_60 D W T θ e t g P 𝓛)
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
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
        Nat.mul_le_mul le_rfl (by nlinarith)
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
  have aux_sym_8200 : ∏ i', aux_sym_636 c x (auxDef_3914 P 𝓛 i') ^ aux_sym_227 i 1 i' =
      aux_sym_636 c x (auxDef_3914 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [aux_sym_227]
    · intro b _ hb; simp [aux_sym_227, hb]
    · simp
  rw [aux_sym_8200] at h
  refine ⟨E * aux_sym_636 c x (aux_decl_9 P 𝓛 g (aux_sym_227 i 1) 1), ?_,
    aux_decl_9 P 𝓛 g (aux_sym_227 i 1) 1, (h_step_43002 _ 1
        (aux_sym_6714 (Nat.one_le_pow _ _ (by omega)) aux_sym_413)).1, rfl⟩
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

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

private lemma mvpoly_lem_168 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    aux_sym_388 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma mvpoly_lem_268 {σ : Type} (n : ℕ) : aux_sym_388 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma aux_lem_27174 {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    aux_sym_388 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact mvpoly_lem_268 n
  · exact mvpoly_lem_168 hn _

private lemma aux_eq_lem_5960 (hF : prodDef_80) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : aux_sym_758 s r φ → R) (E : R) (hE : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : aux_sym_636 c x a = E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 a) := by
  have h_step_42058 : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [mul_comm]
    simpa [aux_decl_360, map_prod, map_pow] using hE
  have h := hF R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g) 0 E
    (aux_sym_636 c x a) (fun _ => Nat.zero_le _) h_step_42058
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [aux_decl_9, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem aux_lem_9187 : mvpolyDef_224 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_step_1308 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, aux_sym_388 ((g + 2) ^ 4) a → q (aux_sym_636 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, aux_eq_lem_5960 hF P 𝓛 g c x E hE a⟩
  have aux_sym_6188 : ∀ j f i, q (E * aux_sym_636 c x (auxDef_11667 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_step_1308 j f i).1, rfl⟩
  have aux_sym_4111 : ∀ j f i a, auxDef_11667 P 𝓛 g j f i = aux_decl_9 P 𝓛 g 0 a → q (aux_sym_636 c x a) :=
    fun j f i a h => ⟨_, (h_step_1308 j f i).1, by rw [h]; exact aux_eq_lem_5960 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (mvpoly_lem_168 hpos _), fun k => free _ (mvpoly_lem_168 hpos _)⟩,
    fun a => ⟨free _ (mvpoly_lem_168 hpos _), free _ (aux_lem_27174 hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact aux_sym_4111 0 f (.inl (.inl (.inl none))) _ rfl
  · exact aux_sym_6188 0 f _
  · exact aux_sym_6188 0 f _
  · exact aux_sym_6188 _ f _
  · exact aux_sym_4111 0 f (.inr none) _ rfl
  · exact aux_sym_4111 (j.getD 0) f (.inr (some q')) _ rfl

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs5757

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem aux_eq_lem_10893 (hF : prodDef_80) (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r)
    (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R)
    (hden : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 a) = aux_sym_636 c x a := by
  have hE : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [aux_decl_360, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g) 0 E
    (aux_sym_636 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [aux_decl_9, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end AuxNs5757

open AuxNs5757 in
theorem aux_lem_8633 : AuxNs5757 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, aux_sym_3711.aux_sym_201, auxDef_7563, auxDef_11667, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (aux_eq_lem_10893 hF P 𝓛 c x E hden _).symm

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open AuxNs3991

theorem aux_lem_5340 : auxDef_9449 := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs2105

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem aux_eq_lem_16643 (c : γ → F) (z : AuxNs117 s r φ F) (l : Fin s ⊕ Fin r) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_271 (γ := γ) (φ := φ) l) = z.x l := by
  simp [aux_sym_636, aux_sym_271, auxDef_6660]

theorem aux_eq_lem_3886 (c : γ → F) (z : AuxNs117 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_7892 (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [aux_sym_636, aux_sym_7892, auxDef_6660]

theorem aux_eq_lem_13916 (c : γ → F) (z : AuxNs117 s r φ F) (a : Bool) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_4795 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [aux_sym_636, aux_sym_4795, auxDef_6660]

theorem aux_eq_lem_7320 (c : γ → F) (z : AuxNs117 s r φ F) :
    aux_sym_636 c (auxDef_6660 z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [aux_sym_636, size, auxDef_6660]

theorem aux_eq_lem_578 (c : γ → F) (z : AuxNs117 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_10066 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [aux_sym_636, aux_sym_10066, auxDef_6660]

end AuxNs2105

open AuxNs2105 in
theorem aux_lem_22463 : AuxNs2105 := by
  intro hF aux_sym_5952 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU h_step_4656
  rw [aux_decl_360, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show auxDef_3914 P 𝓛 (.inl l) = aux_sym_271 l from rfl, aux_eq_lem_16643]
    exact hU.1 l
  · rw [show auxDef_3914 P 𝓛 (.inr (.inl a)) = aux_sym_4795 a from rfl, aux_eq_lem_13916]
    exact (hU.2.1 a).1
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, aux_eq_lem_7320]
    exact (hU.2.1 true).2
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inr (.inl j)))) = detDef_24 P j from rfl,
      (hF s r φ 𝓛.γ F P c (auxDef_6660 z) z fun l k => (aux_eq_lem_3886 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      aux_sym_10066 j f (i, i) from rfl, aux_eq_lem_578]
    exact (hU.2.2 j).2 f i
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = auxDef_3176 𝓛 from rfl,
      ← aux_sym_5952 s r φ F 𝓛 c (auxDef_6660 z)]
    simpa only [aux_eq_lem_16643] using h_step_4656

end aux_sym_5167.AuxNs1036

end
