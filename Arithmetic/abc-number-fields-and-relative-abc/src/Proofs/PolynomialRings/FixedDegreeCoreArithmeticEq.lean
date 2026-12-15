import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120Part2

namespace Arithmetic2.FixedDegree
open Fintype (card)
open PolynomialRingsValuesNs4 (WittSubspaceNs120)

namespace CoreArithmeticNs854

theorem core_arithmetic_eq_lem_12766 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (WittSubspaceNs120 s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [WittSubspaceNs120, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem core_arithmetic_le_lem_4444 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem abelian_heights_le_lem_614 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end CoreArithmeticNs854

theorem core_arithmetic_le_lem_3480 : CoreArithmeticNs854 := by
  intro s r φ _
  rw [CoreArithmeticNs854.core_arithmetic_eq_lem_12766]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := CoreArithmeticNs854.core_arithmetic_le_lem_4444 (n := s + r) hs
  have h2 := CoreArithmeticNs854.abelian_heights_le_lem_614 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

theorem polynomial_rings_eq_lem_1264 : IsMvpolyPolyProdEqPred := by
  intro hL σ ι _ F a N B b k ha hF
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, Bounded2 (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => deriv_coeff_nat_deg_le_lem_6 i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Fintype (card)

namespace PolynomialRingsNs952

variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hL : CombinatoricsGraphNs518) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem mvpoly_poly_le_lem_90 (hL : CombinatoricsGraphNs518) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (hL : CombinatoricsGraphNs518) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_eq_lem_34 (hL : CombinatoricsGraphNs518) : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem deriv_prop_of_mvpoly_poly_lem_30 (hL : CombinatoricsGraphNs518) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} (hL : CombinatoricsGraphNs518) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P)
    (f : σ → τ) : Bounded2 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem det_card_prop_of_mvpoly_poly_lem_8 (hL : CombinatoricsGraphNs518) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem polynomial_rings_prop_lem_1906 (hL : CombinatoricsGraphNs518) {s r : ℕ} {φ γ : Type} (P : WittSubspaceNs422 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded2 1 (P.matrixDef_10 (polynomialRingsDef_908 (γ := γ) (φ := φ)) j l k) := by
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs
  · exact mvpoly_poly_inj_le_lem_8 hL _
  · exact mvpoly_poly_eq_lem_34 hL
  · exact mvpoly_poly_le_lem_90 hL 1

theorem polynomial_rings_prop_lem_582 (hL : CombinatoricsGraphNs518) {s r : ℕ} {φ γ : Type} (P : WittSubspaceNs422 s r φ) (j : ℕ) :
    Bounded2 ((s + r) * (1 + (s + r))) (polynomialRingsDef_1222 (γ := γ) (φ := φ) P j) :=
  det_card_prop_of_mvpoly_poly_lem_8 hL _ fun _ _ => polynomial_rings_prop_lem_1906 hL P j _ _

theorem polynomial_rings_prop_lem_1554 (hL : CombinatoricsGraphNs518) {s r g : ℕ} {φ : Type} (𝓛 : PolynomialRingsNs116 (Fin s) r)
    (h : 𝓛.PolynomialRingsNs10 g) : Bounded2 (r * (2 * g + r)) (polynomialRingsDef_294 (φ := φ) 𝓛) := by
  unfold polynomialRingsDef_294 matrixDetDerivDef
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1020 hL (det_card_prop_of_mvpoly_poly_lem_8 hL _ fun i j => ?_) _
  exact deriv_prop_of_mvpoly_poly_lem_30 hL (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hL (h.2.2 i) _) _

end PolynomialRingsNs952

open PolynomialRingsNs952 in
theorem polynomial_rings_eq_lem_506 : PolynomialRingsNs952 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 (mvpoly_poly_inj_le_lem_8 hL _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 (mvpoly_poly_inj_le_lem_8 hL _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 (by simpa [IsAbsLtPred12, size] using mvpoly_poly_inj_le_lem_8 hL _)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ (polynomial_rings_prop_lem_582 hL P j)
    nlinarith
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL h1 ?_
    show Bounded2 1 (IsPolynomialRingsLePred192 _ _ _)
    simpa [IsPolynomialRingsLePred192] using mvpoly_poly_inj_le_lem_8 hL _
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ (polynomial_rings_prop_lem_1554 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Fintype (card)

namespace PolynomialRingsNs2318

theorem polynomial_rings_le_lem_692 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (PolynomialRingsStruct460 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [PolynomialRingsStruct460, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem polynomial_rings_prop_lem_410 (hL : CombinatoricsGraphNs518) (hF : IsMvpolyPolyProdEqPred) (hU : PolynomialRingsNs952)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : WittSubspaceNs422 s r φ} {𝓛 : PolynomialRingsNs116 (Fin s) r}
    (hP : IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛) (k : PolynomialRingsStruct460 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded2 b a) : Bounded2 (b + 9 * (g + 2) ^ 7) (polynomialRingsDef P 𝓛 g k a) := by
  have hc : card (PolynomialRingsStruct460 s r φ) ≤ (g + 2) ^ 3 :=
    polynomial_rings_le_lem_692 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (IsAbsLtPred12 P 𝓛) a (combinatoricsGraphDef_18 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (PolynomialRingsStruct460 s r φ) * (combinatoricsGraphDef_18 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (combinatoricsGraphDef_18 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_eq_hyp_5750 : (g + 2) ^ 3 * (combinatoricsGraphDef_18 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [combinatoricsGraphDef_18]; ring
  omega

theorem polynomial_rings_le_lem_1590 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end PolynomialRingsNs2318

open PolynomialRingsNs2318 in
theorem polynomial_rings_le_lem_1262 : PolynomialRingsNs2318 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_48100 := polynomial_rings_le_lem_1590 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded2 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ WittSubspaceNs120 s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := polynomial_rings_prop_lem_410 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : polynomialRingsDef P 𝓛 g (fun _ => 0) 1 = mvpolyPolyDerivDef_4 P 𝓛 g := by
      simp [polynomialRingsDef, mvpolyPolyDerivDef_4]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := polynomial_rings_prop_lem_410 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs1042

variable {σ : Type}

private lemma mono (hL : CombinatoricsGraphNs518) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma mvpoly_poly_eq_lem_636 (hL : CombinatoricsGraphNs518) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma mvpoly_poly_eq_lem_1932 (hL : CombinatoricsGraphNs518) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma mvpoly_poly_eq_lem_2136 (hL : CombinatoricsGraphNs518) (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma mvpoly_poly_prop_lem_150 (hL : CombinatoricsGraphNs518) (i : σ) (k : ℕ) :
    Bounded2 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_poly_eq_lem_636 hL i) k

private lemma mvpoly_poly_prop_lem_224 (hL : CombinatoricsGraphNs518) (i i' : σ) (k : ℕ) :
    Bounded2 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (mvpoly_poly_eq_lem_636 hL i) (mvpoly_poly_prop_lem_150 hL i' k)

end PolynomialRingsNs1042

open PolynomialRingsNs1042 in
theorem polynomial_rings_eq_lem_4006 : PolynomialRingsNs1042 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded2 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (mvpoly_poly_eq_lem_636 hL i)
  have h0 : Bounded2 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := mvpoly_poly_eq_lem_1932 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact mvpoly_poly_eq_lem_2136 hL _
  · unfold IsPolynomialRingsLePred192
    split_ifs
    · exact hX _
    · exact h0
  · unfold polynomialRingsDef_106
    split_ifs
    · exact hX _
    · exact h0
  · unfold polynomialRingsDef_626 artinGaloisDef_50 deriv_norm_eventually_lem
    have := hW f l
    exact mono hL (by omega) (mvpoly_poly_prop_lem_224 hL _ _ _)
  · unfold matrixDef_754 deriv_norm_eventually_lem
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (mvpoly_poly_prop_lem_150 hL _ _)
  · unfold IsPolynomialRingsLePred48 artinGaloisDef_50
    exact mono hL (by split_ifs <;> omega) (mvpoly_poly_prop_lem_150 hL _ _)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hL : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_34 (hL : CombinatoricsGraphNs518) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : Bounded2 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem mvpoly_poly_prop_lem_78 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem mvpoly_poly_tot_deg_eq_lem_20 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hL : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hL : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem sum_prod_mem_of_mvpoly_poly_lem_16 (hL : CombinatoricsGraphNs518) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem det_card_prop_of_mvpoly_poly_lem_8 (hL : CombinatoricsGraphNs518) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem polynomial_rings_prop_lem_1688 (hL : CombinatoricsGraphNs518) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : Bounded2 1 (IsPolynomialRingsLePred192 (γ := γ) j f q) := by
  apply mvpoly_poly_eq_lem_34 hL
  unfold IsPolynomialRingsLePred192
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem card_prop_of_mvpoly_poly_lem_14 (hL : CombinatoricsGraphNs518) (𝓛 : PolynomialRingsNs116 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    Bounded2 ((s + r) * (1 + (s + r))) ((matrixDef_558 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := det_card_prop_of_mvpoly_poly_lem_8 hL (g := 1) ((matrixDef_558 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply mvpoly_poly_eq_lem_34 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact polynomial_rings_prop_lem_1688 hL j f (a, b))
  simpa using h

private theorem polynomial_rings_prop_lem_870 (hL : CombinatoricsGraphNs518) {g : ℕ} (P : WittSubspaceNs422 s r φ)
    (𝓛 : PolynomialRingsNs116 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : Bounded2 (g + 2) (matrixDef_350 P 𝓛 j f l k) := by
  have hu : Bounded2 1 (deriv_norm_eventually_lem (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    mvpoly_poly_eq_lem_34 hL (Or.inl ⟨_, rfl⟩)
  have core_arithmetic_eq_lem_15176 : Bounded2 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply mvpoly_poly_eq_lem_34 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : Bounded2 1 (P.matrixDef_10 (polynomialRingsDef_908 (γ := 𝓛.γ)) j l k) := by
    apply mvpoly_poly_eq_lem_34 hL
    unfold WittSubspaceNs422.matrixDef_10
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_of_mvpoly_poly_lem_300 hL hu (polynomial_rings_prop_of_mvpoly_poly_lem_318 hL core_arithmetic_eq_lem_15176 (P.σ j k))) hF
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ h
  have := hσ j k
  omega

theorem polynomial_rings_eq_lem_3120 : IsPolynomialRingsEqPred256 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, h_eq_hyp_6774, h_step_hyp_51644, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (h_step_hyp_51644 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (sum_prod_mem_of_mvpoly_poly_lem_16 hL Finset.univ _ (fun k _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_lem_870 hL P 𝓛 hσ j f l k) (card_prop_of_mvpoly_poly_lem_14 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : Bounded2 g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply mvpoly_poly_prop_lem_78 hL
    have h1 := (h_eq_hyp_6774 f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : Bounded2 1 (polynomialRingsDef_106 (γ := 𝓛.γ) P j f i) := by
    apply mvpoly_poly_eq_lem_34 hL
    unfold polynomialRingsDef_106
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : Bounded2 ((s + r) * 1) (∏ i' : Fin (s + r), IsPolynomialRingsLePred192 (γ := 𝓛.γ) j f (i', i')) := by
    have h := (sum_prod_mem_of_mvpoly_poly_lem_16 hL Finset.univ _ (fun i' _ =>
      polynomial_rings_prop_lem_1688 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := polynomial_rings_prop_of_mvpoly_poly_lem_300 hL (polynomial_rings_prop_of_mvpoly_poly_lem_300 hL he hy) hd
  have hB' : Bounded2 (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := witt_subspace_prop_of_mvpoly_poly_lem_190 hL (by omega) hB
  have hsub := polynomial_rings_prop_of_mvpoly_poly_lem_1126 hL hA (mvpoly_poly_tot_deg_eq_lem_20 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end Arithmetic2.FixedDegree

end
