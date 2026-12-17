import Proofs.MvPolynomial.MvpolyMatrixDet184

namespace aux_sym_5167.AuxNs1036
open Fintype (card)
open AuxNs3991 (aux_sym_758)

namespace AuxNs1584

theorem card_lem_77 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (aux_sym_758 s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [aux_sym_758, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem aux_le_lem_6850 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem aux_le_lem_5683 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end AuxNs1584

theorem aux_lem_16690 : AuxNs1584 := by
  intro s r φ _
  rw [AuxNs1584.card_lem_77]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := AuxNs1584.aux_le_lem_6850 (n := s + r) hs
  have h2 := AuxNs1584.aux_le_lem_5683 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

theorem aux_lem_5923 : mvpolyCardProdDef := by
  intro hL σ ι _ F a N B b k ha hF
  have aux_sym_5406 : ∀ i, aux_sym_388 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have aux_sym_8200 : aux_sym_388 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => aux_sym_5406 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha aux_sym_8200

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open Fintype (card)

namespace AuxNs2903

variable {σ : Type}

theorem aux_sym_6714 (hL : AuxNs3435) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem mvpoly_lem_83 (hL : AuxNs3435) (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem mvpoly_lem_226 (hL : AuxNs3435) (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem aux_sym_413 (hL : AuxNs3435) : aux_sym_388 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem mvpoly_lem_307 (hL : AuxNs3435) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem aux_sym_10023 {τ : Type} (hL : AuxNs3435) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P)
    (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem det_of_mvpoly_matrix_lem_9 (hL : AuxNs3435) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem aux_lem_31534 (hL : AuxNs3435) {s r : ℕ} {φ γ : Type} (P : aux_sym_3711 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    aux_sym_388 1 (P.aux_sym_288 (auxDef_10086 (γ := γ) (φ := φ)) j l k) := by
  unfold aux_sym_3711.aux_sym_288
  split_ifs
  · exact mvpoly_lem_226 hL _
  · exact aux_sym_413 hL
  · exact mvpoly_lem_83 hL 1

theorem aux_lem_9438 (hL : AuxNs3435) {s r : ℕ} {φ γ : Type} (P : aux_sym_3711 s r φ) (j : ℕ) :
    aux_sym_388 ((s + r) * (1 + (s + r))) (detDef_24 (γ := γ) (φ := φ) P j) :=
  det_of_mvpoly_matrix_lem_9 hL _ fun _ _ => aux_lem_31534 hL P j _ _

theorem aux_lem_25479 (hL : AuxNs3435) {s r g : ℕ} {φ : Type} (𝓛 : AuxNs455 (Fin s) r)
    (h : 𝓛.AuxNs32 g) : aux_sym_388 (r * (2 * g + r)) (auxDef_3176 (φ := φ) 𝓛) := by
  unfold auxDef_3176 aux_sym_343
  refine aux_sym_10023 hL (det_of_mvpoly_matrix_lem_9 hL _ fun i j => ?_) _
  exact mvpoly_lem_307 hL (aux_sym_10023 hL (h.2.2 i) _) _

end AuxNs2903

open AuxNs2903 in
theorem aux_lem_2481 : AuxNs2903 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact aux_sym_6714 hL h1 (mvpoly_lem_226 hL _)
  · exact aux_sym_6714 hL h1 (mvpoly_lem_226 hL _)
  · exact aux_sym_6714 hL h1 (by simpa [auxDef_3914, size] using mvpoly_lem_226 hL _)
  · refine aux_sym_6714 hL ?_ (aux_lem_9438 hL P j)
    nlinarith
  · refine aux_sym_6714 hL h1 ?_
    show aux_sym_388 1 (aux_sym_10066 _ _ _)
    simpa [aux_sym_10066] using mvpoly_lem_226 hL _
  · refine aux_sym_6714 hL ?_ (aux_lem_25479 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open Fintype (card)

namespace AuxNs6830

theorem card_le_lem_163 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (auxDef_14162 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [auxDef_14162, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem aux_lem_6643 (hL : AuxNs3435) (hF : mvpolyCardProdDef) (hU : AuxNs2903)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : aux_sym_3711 s r φ} {𝓛 : AuxNs455 (Fin s) r}
    (hP : cardDef_60 D W T θ e t g P 𝓛) (k : auxDef_14162 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : aux_sym_388 b a) : aux_sym_388 (b + 9 * (g + 2) ^ 7) (aux_decl_9 P 𝓛 g k a) := by
  have hc : card (auxDef_14162 s r φ) ≤ (g + 2) ^ 3 :=
    card_le_lem_163 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (auxDef_3914 P 𝓛) a (aux_sym_203 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (auxDef_14162 s r φ) * (aux_sym_203 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (aux_sym_203 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_step_33036 : (g + 2) ^ 3 * (aux_sym_203 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [aux_sym_203]; ring
  omega

theorem aux_le_lem_8701 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end AuxNs6830

open AuxNs6830 in
theorem aux_lem_21479 : AuxNs6830 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_42554 := aux_le_lem_8701 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : aux_sym_388 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ aux_sym_758 s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := aux_lem_6643 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : aux_decl_9 P 𝓛 g (fun _ => 0) 1 = aux_decl_360 P 𝓛 g := by
      simp [aux_decl_9, aux_decl_360]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := aux_lem_6643 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs3127

variable {σ : Type}

private lemma mono (hL : AuxNs3435) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma mvpoly_lem_82 (hL : AuxNs3435) (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma mvpoly_lem_227 (hL : AuxNs3435) (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma mvpoly_lem_257 (hL : AuxNs3435) (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma mvpoly_lem_116 (hL : AuxNs3435) (i : σ) (k : ℕ) :
    aux_sym_388 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_lem_82 hL i) k

private lemma mvpoly_lem_179 (hL : AuxNs3435) (i i' : σ) (k : ℕ) :
    aux_sym_388 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (mvpoly_lem_82 hL i) (mvpoly_lem_116 hL i' k)

end AuxNs3127

open AuxNs3127 in
theorem aux_lem_18063 : AuxNs3127 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, aux_sym_388 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (mvpoly_lem_82 hL i)
  have h0 : aux_sym_388 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := mvpoly_lem_227 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact mvpoly_lem_257 hL _
  · unfold aux_sym_10066
    split_ifs
    · exact hX _
    · exact h0
  · unfold aux_sym_931
    split_ifs
    · exact hX _
    · exact h0
  · unfold auxDef_7043 aux_sym_271 aux_sym_4795
    have := hW f l
    exact mono hL (by omega) (mvpoly_lem_179 hL _ _ _)
  · unfold auxDef_10921 aux_sym_4795
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (mvpoly_lem_116 hL _ _)
  · unfold auxDef_3256 aux_sym_271
    exact mono hL (by split_ifs <;> omega) (mvpoly_lem_116 hL _ _)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

private theorem aux_sym_6714 (hL : AuxNs3435) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem aux_sym_413 (hL : AuxNs3435) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : aux_sym_388 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem mvpoly_lem_56 (hL : AuxNs3435) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem aux_lem_16499 (hL : AuxNs3435) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem aux_lem_33424 (hL : AuxNs3435) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 (hL : AuxNs3435) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_lem_9332 (hL : AuxNs3435) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem sum_prod_mem_of_mvpoly_lem_6 (hL : AuxNs3435) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem det_of_mvpoly_matrix_lem_9 (hL : AuxNs3435) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem aux_lem_27841 (hL : AuxNs3435) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : aux_sym_388 1 (aux_sym_10066 (γ := γ) j f q) := by
  apply aux_sym_413 hL
  unfold aux_sym_10066
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem matrix_lem_93 (hL : AuxNs3435) (𝓛 : AuxNs455 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    aux_sym_388 ((s + r) * (1 + (s + r))) ((matrixDef_215 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := det_of_mvpoly_matrix_lem_9 hL (g := 1) ((matrixDef_215 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply aux_sym_413 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact aux_lem_27841 hL j f (a, b))
  simpa using h

private theorem aux_lem_13754 (hL : AuxNs3435) {g : ℕ} (P : aux_sym_3711 s r φ)
    (𝓛 : AuxNs455 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : aux_sym_388 (g + 2) (matrixDef_128 P 𝓛 j f l k) := by
  have hu : aux_sym_388 1 (aux_sym_4795 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    aux_sym_413 hL (Or.inl ⟨_, rfl⟩)
  have aux_sym_6589 : aux_sym_388 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply aux_sym_413 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : aux_sym_388 1 (P.aux_sym_288 (auxDef_10086 (γ := 𝓛.γ)) j l k) := by
    apply aux_sym_413 hL
    unfold aux_sym_3711.aux_sym_288
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := aux_lem_8754 hL (aux_lem_8754 hL hu (aux_lem_9332 hL aux_sym_6589 (P.σ j k))) hF
  refine aux_sym_6714 hL ?_ h
  have := hσ j k
  omega

theorem aux_lem_14082 : auxDef_2732 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_step_38855, h_step_45734, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (h_step_45734 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : aux_sym_388 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrixDef_128 P 𝓛 j f * (matrixDef_215 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (sum_prod_mem_of_mvpoly_lem_6 hL Finset.univ _ (fun k _ =>
      aux_lem_8754 hL (aux_lem_13754 hL P 𝓛 hσ j f l k) (matrix_lem_93 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : aux_sym_388 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply mvpoly_lem_56 hL
    have h1 := (h_step_38855 f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : aux_sym_388 1 (aux_sym_931 (γ := 𝓛.γ) P j f i) := by
    apply aux_sym_413 hL
    unfold aux_sym_931
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : aux_sym_388 ((s + r) * 1) (∏ i' : Fin (s + r), aux_sym_10066 (γ := 𝓛.γ) j f (i', i')) := by
    have h := (sum_prod_mem_of_mvpoly_lem_6 hL Finset.univ _ (fun i' _ =>
      aux_lem_27841 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := aux_lem_8754 hL (aux_lem_8754 hL he hy) hd
  have hB' : aux_sym_388 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := aux_sym_6714 hL (by omega) hB
  have hsub := aux_lem_33424 hL hA (aux_lem_16499 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine aux_sym_6714 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end aux_sym_5167.AuxNs1036

end
