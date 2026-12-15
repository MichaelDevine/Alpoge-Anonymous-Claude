module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs1906TraceCoeffNatDeg
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs1906
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section WittSubspaceNs138
variable {F : Type} [Field F] [NumberField F]

def IsArtinGaloisEqPred1538 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  IsCoeffNatDegLePred8 p (G^[k] g) (G^[k] g * (1 + H))

def IsArtinGaloisLePred166 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  IsCoeffNatDegLePred4 A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem artin_galois_prop_lem_304 (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : IsCoeffNatDegLePred8 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : IsArtinGaloisEqPred1538 G g k H p :=
  combinatorics_graph_prop_lem_686 h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem artin_galois_prop_lem_210 (hH : 0 ≤ H) {A : F[X][X]} {CoreArithmeticNs834 PolynomialRingsNs280 k X : ℕ} {c : ℝ}
    (h : IsCoeffNatDegLePred4 A CoreArithmeticNs834 PolynomialRingsNs280 c) (h_step_hyp_13630 : CoreArithmeticNs834 ≤ G^[k] g) (h_step_hyp_24056 : PolynomialRingsNs280 ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : IsArtinGaloisLePred166 G g k H A :=
  ⟨h.1.trans h_step_hyp_13630, fun i => artin_galois_prop_lem_304 hH (h.2 i) h_step_hyp_24056 hX hc⟩

theorem artin_galois_prop_lem_484 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : IsArtinGaloisEqPred1538 G g k H p) (hk : k ≤ k') : IsArtinGaloisEqPred1538 G g k' H p :=
  artin_galois_prop_lem_304 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem artin_galois_prop_lem_898 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : IsArtinGaloisLePred166 G g k H A) (hk : k ≤ k') : IsArtinGaloisLePred166 G g k' H A :=
  artin_galois_prop_lem_210 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem artin_galois_le_lem_1396 (hG : CoreArithmeticNs3170 G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.core_arithmetic_le_lem_5132 (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem artin_galois_le_lem_1120 (hG : CoreArithmeticNs3170 G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.core_arithmetic_le_lem_5132 (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem artin_galois_prop_lem_1434 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : IsArtinGaloisEqPred1538 G g k H p) (hq : IsArtinGaloisEqPred1538 G g k H q) : IsArtinGaloisEqPred1538 G g (k + 1) H (p - q) := by
  refine artin_galois_prop_lem_304 hH (combinatorics_graph_prop_lem_740 hp hq) (hG.up le_rfl (by omega))
    (artin_galois_le_lem_1120 hG le_rfl) ?_
  push_cast
  nlinarith

theorem artin_galois_prop_lem_608 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : IsArtinGaloisEqPred1538 G g k H p) (hq : IsArtinGaloisEqPred1538 G g k H q) : IsArtinGaloisEqPred1538 G g (k + 2) H (p * q) := by
  have h1 := artin_galois_le_lem_1120 hG (g := g) (k := k) le_rfl
  have h2 := artin_galois_le_lem_1396 hG (g := g) (k := k) le_rfl
  refine artin_galois_prop_lem_304 hH (combinatorics_graph_prop_lem_1226 hp hq) ?_ (hG.tensor_liouville_le_lem_8 h1 h2) ?_
  · exact hG.up (hG.log_le_lem_14 le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem artin_galois_prop_lem_1086 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : IsArtinGaloisEqPred1538 G g k H p) : IsArtinGaloisEqPred1538 G g (k + 1) H ((n : F[X]) * p) := by
  refine artin_galois_prop_lem_304 hH (combinatorics_graph_prop_lem_1180 n hp) (hG.up le_rfl (by omega)) (hG.log_le_lem_14 le_rfl hn) ?_
  push_cast
  nlinarith

theorem sum_mem_of_card_lem_2 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, IsArtinGaloisLePred166 G g k H (f i)) :
    IsArtinGaloisLePred166 G g (k + 2) H (∑ i ∈ s, f i) := by
  refine artin_galois_prop_lem_210 hH (card_sum_mem_lem_28 s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.tensor_liouville_le_lem_8 (hG.up hs (Nat.le_succ k)) (artin_galois_le_lem_1396 hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem artin_galois_le_lem_316 (hG : CoreArithmeticNs3170 G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.core_arithmetic_le_lem_2840 (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem prod_mem_of_card_lem_4 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, IsArtinGaloisEqPred1538 G g k H (f i)) :
    IsArtinGaloisEqPred1538 G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := artin_galois_le_lem_1120 hG (g := g) (k := k) le_rfl
  have h2 := artin_galois_le_lem_1396 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.artin_galois_le_of_nat_deg_lem h1 (hG.up hs (by omega))
  refine artin_galois_prop_lem_304 hH (card_prod_mem_lem_18 s f (by positivity) h) ?_
    (hG.tensor_liouville_le_lem_8 hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.tensor_liouville_le_lem_8 hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem det_nat_deg_le_of_matrix_lem (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := artin_galois_le_lem_1120 hG (g := g) (k := k) le_rfl
  have h2 := artin_galois_le_lem_1396 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.artin_galois_le_of_nat_deg_lem h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.tensor_liouville_le_lem_8 hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.log_le_lem_14 h3 (hG.up (artin_galois_le_lem_316 hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.tensor_liouville_le_lem_8 (hG.up (hG.core_arithmetic_le_lem_62 hr) (by omega)) h4, ?_⟩
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ r := by positivity
  have hf : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  push_cast
  have : (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1 ≤
      ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg hq hH, mul_nonneg (mul_nonneg hq h0) hH]
  calc (r.factorial : ℝ) *
        ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ r.factorial *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this hf
    _ = _ := by ring

theorem det_prop_of_matrix_lem_38 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, IsArtinGaloisEqPred1538 G g k H (M i j)) :
    IsArtinGaloisEqPred1538 G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := det_nat_deg_le_of_matrix_lem hG hH (g := g) hr
  exact artin_galois_prop_lem_304 hH (det_prop_of_matrix_lem_36 M (by positivity) h)
    (hG.up (hG.tensor_liouville_le_lem_8 hr le_rfl) (by omega)) hb hc

theorem artin_galois_prop_of_matrix_lem_34 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, IsArtinGaloisEqPred1538 G g k H (M i j))
    (i j : Fin r) : IsArtinGaloisEqPred1538 G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := det_nat_deg_le_of_matrix_lem hG hH (g := g) hr
  exact artin_galois_prop_lem_304 hH (combinatorics_graph_prop_of_matrix_lem_22 M (by positivity) h i j)
    (hG.up (hG.tensor_liouville_le_lem_8 hr le_rfl) (by omega)) hb hc

theorem artin_galois_prop_lem_1704 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : IsArtinGaloisLePred166 G g k H A) (hB : IsArtinGaloisLePred166 G g k H B) : IsArtinGaloisLePred166 G g (k + 4) H (A * B) := by
  have h1 := artin_galois_le_lem_1120 hG (g := g) (k := k) le_rfl
  have h2 := artin_galois_le_lem_1396 hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.log_le_lem_14 (hG.up (hG.tensor_liouville_le_lem_8 h1 h2) (by omega)) (artin_galois_le_lem_316 hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.log_le_lem_14 le_rfl le_rfl) (by omega)
  refine artin_galois_prop_lem_210 hH (combinatorics_graph_prop_lem_898 hA hB) hd hd
    (hG.tensor_liouville_le_lem_8 (hG.up h1 (by omega)) h3) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  have e1 : ((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1 ≤ 2 * (G^[k] g : ℕ) + 4 := by linarith
  have e2 : (((G^[k] g : ℕ) : ℝ) + 1) *
      ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1
      ≤ ((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1) *
        ((((G^[k] g : ℕ) : ℝ) + 1) *
          ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem artin_galois_prop_lem_146 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : IsArtinGaloisEqPred1538 G g k H p) (hA : IsArtinGaloisLePred166 G g k H A) : IsArtinGaloisLePred166 G g (k + 2) H (C p * A) := by
  have h1 := artin_galois_le_lem_1120 hG (g := g) (k := k) le_rfl
  have h2 := artin_galois_le_lem_1396 hG (g := g) (k := k) le_rfl
  refine artin_galois_prop_lem_210 hH (combinatorics_graph_prop_lem_1534 hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.log_le_lem_14 le_rfl le_rfl) (by omega)) (hG.tensor_liouville_le_lem_8 h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem artin_galois_prop_of_coeff_nat_deg_lem_8 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : IsArtinGaloisLePred166 G g k H A) : IsArtinGaloisEqPred1538 G g (k + 7) H (coeffNatDegSumDef_16 P A) := by
  have hg : g ≤ G^[k] g := hG.core_arithmetic_le_lem_262 k g
  have hnk : P.natDegree ≤ G^[k] g := IsPolyCoeffNatDegLePred6.1.trans hg
  have h := nat_deg_prop_of_coeff_lem_6 hm hn IsPolyCoeffNatDegLePred6 hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (artin_galois_le_lem_1396 hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (artin_galois_le_lem_1120 hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.log_le_lem_14 hnk le_rfl) (hG.up hg (by omega)))
      (artin_galois_le_lem_316 hG (k := k) (c := 2) (by norm_num))
  have polynomial_rings_le_lem_1128 : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have mvpoly_poly_eq_lem_1986 : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (artin_galois_le_lem_1120 hG (artin_galois_le_lem_1396 hG le_rfl))
    exact hG.artin_galois_le_of_nat_deg_lem mvpoly_poly_eq_lem_1986 (hG.up (hG.log_le_lem_14 hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 a1 a2) (hG.up a3 (by omega)))
      (hG.up polynomial_rings_le_lem_1128 (by omega))) (hG.up a2 (by omega))
  refine artin_galois_prop_lem_304 hH h ?_ hX ?_
  · exact hG.up (hG.log_le_lem_14 (hG.up le_rfl (by omega)) (hG.tensor_liouville_le_lem_8 (hG.log_le_lem_14 hnk le_rfl)
      (hG.up hg (by omega)))) (by omega)
  · have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hc : (N : ℝ) * (1 + H) + H + 2 ≤ ((N : ℝ) + 2) * (1 + H) := by nlinarith
    have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
        (2 * (g : ℝ) + 6) ^ (n + N) := by positivity
    calc ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          ((N : ℝ) * (1 + H) + H + 2)
        ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          (((N : ℝ) + 2) * (1 + H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by push_cast; ring

theorem artin_galois_prop_of_coeff_nat_deg_lem_16 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : IsArtinGaloisEqPred1538 G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (h_submodule_eq_hyp_14 : D * Q = N) : IsArtinGaloisEqPred1538 G g (k + 5) H Q := by
  have h := combinatorics_graph_prop_of_coeff_nat_deg_lem hD0 hD.2 hN hQ h_submodule_eq_hyp_14
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.tensor_liouville_le_lem_8 (artin_galois_le_lem_1396 hG le_rfl) (artin_galois_le_lem_1396 hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.log_le_lem_14 (hG.log_le_lem_14 (hG.up le_rfl (by omega)) a1) (artin_galois_le_lem_316 hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.tensor_liouville_le_lem_8 (hG.up (hG.core_arithmetic_le_lem_770 (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine artin_galois_prop_lem_304 hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end WittSubspaceNs138

end Corollaries.Curves.ArtinGaloisNs1906
