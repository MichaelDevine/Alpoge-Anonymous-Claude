module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly72
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs4171
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section AuxNs896
variable {F : Type} [Field F] [NumberField F]

def polyDef_150 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  polyCoeffDef_36 p (G^[k] g) (G^[k] g * (1 + H))

def polyDef_203 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  polyCoeffDef_24 A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem of_poly_lem_36 (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : polyCoeffDef_36 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : polyDef_150 G g k H p :=
  of_poly_lem_137 h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem of_poly_lem_24 (hH : 0 ≤ H) {A : F[X][X]} {aux_sym_2073 AuxStruct54 k X : ℕ} {c : ℝ}
    (h : polyCoeffDef_24 A aux_sym_2073 AuxStruct54 c) (h_step_12033 : aux_sym_2073 ≤ G^[k] g) (h_step_21322 : AuxStruct54 ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : polyDef_203 G g k H A :=
  ⟨h.1.trans h_step_12033, fun i => of_poly_lem_36 hH (h.2 i) h_step_21322 hX hc⟩

theorem of_poly_lem_57 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : polyDef_150 G g k H p) (hk : k ≤ k') : polyDef_150 G g k' H p :=
  of_poly_lem_36 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem of_poly_lem_93 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : polyDef_203 G g k H A) (hk : k ≤ k') : polyDef_203 G g k' H A :=
  of_poly_lem_24 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem aux_le_lem_4112 (hG : aux_sym_8606 G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.aux_le_lem_7996 (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem aux_le_lem_3250 (hG : aux_sym_8606 G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.aux_le_lem_7996 (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem of_poly_lem_136 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : polyDef_150 G g k H p) (hq : polyDef_150 G g k H q) : polyDef_150 G g (k + 1) H (p - q) := by
  refine of_poly_lem_36 hH (of_poly_lem_149 hp hq) (hG.up le_rfl (by omega))
    (aux_le_lem_3250 hG le_rfl) ?_
  push_cast
  nlinarith

theorem of_poly_lem_67 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : polyDef_150 G g k H p) (hq : polyDef_150 G g k H q) : polyDef_150 G g (k + 2) H (p * q) := by
  have h1 := aux_le_lem_3250 hG (g := g) (k := k) le_rfl
  have h2 := aux_le_lem_4112 hG (g := g) (k := k) le_rfl
  refine of_poly_lem_36 hH (of_poly_lem_225 hp hq) ?_ (hG.aux_sym_351 h1 h2) ?_
  · exact hG.up (hG.aux_sym_266 le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem poly_lem_54 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : polyDef_150 G g k H p) : polyDef_150 G g (k + 1) H ((n : F[X]) * p) := by
  refine of_poly_lem_36 hH (poly_lem_130 n hp) (hG.up le_rfl (by omega)) (hG.aux_sym_266 le_rfl hn) ?_
  push_cast
  nlinarith

theorem sum_mem_of_poly_finset_lem_6 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, polyDef_203 G g k H (f i)) :
    polyDef_203 G g (k + 2) H (∑ i ∈ s, f i) := by
  refine of_poly_lem_24 hH (card_sum_mem_of_poly_lem s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.aux_sym_351 (hG.up hs (Nat.le_succ k)) (aux_le_lem_4112 hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem aux_le_lem_972 (hG : aux_sym_8606 G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.aux_le_lem_4309 (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem prod_mem_of_poly_finset_lem (hG : aux_sym_8606 G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, polyDef_150 G g k H (f i)) :
    polyDef_150 G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := aux_le_lem_3250 hG (g := g) (k := k) le_rfl
  have h2 := aux_le_lem_4112 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.aux_sym_32 h1 (hG.up hs (by omega))
  refine of_poly_lem_36 hH (card_prod_mem_of_poly_lem_3 s f (by positivity) h) ?_
    (hG.aux_sym_351 hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.aux_sym_351 hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem aux_le_lem_4056 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := aux_le_lem_3250 hG (g := g) (k := k) le_rfl
  have h2 := aux_le_lem_4112 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.aux_sym_32 h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.aux_sym_351 hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.aux_sym_266 h3 (hG.up (aux_le_lem_972 hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.aux_sym_351 (hG.up (hG.aux_le_lem_55 hr) (by omega)) h4, ?_⟩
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

theorem det_of_poly_matrix_lem_3 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, polyDef_150 G g k H (M i j)) :
    polyDef_150 G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := aux_le_lem_4056 hG hH (g := g) hr
  exact of_poly_lem_36 hH (det_of_poly_matrix_lem_2 M (by positivity) h)
    (hG.up (hG.aux_sym_351 hr le_rfl) (by omega)) hb hc

theorem matrix_of_poly_lem_7 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, polyDef_150 G g k H (M i j))
    (i j : Fin r) : polyDef_150 G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := aux_le_lem_4056 hG hH (g := g) hr
  exact of_poly_lem_36 hH (matrix_of_poly_lem_6 M (by positivity) h i j)
    (hG.up (hG.aux_sym_351 hr le_rfl) (by omega)) hb hc

theorem of_poly_lem_158 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : polyDef_203 G g k H A) (hB : polyDef_203 G g k H B) : polyDef_203 G g (k + 4) H (A * B) := by
  have h1 := aux_le_lem_3250 hG (g := g) (k := k) le_rfl
  have h2 := aux_le_lem_4112 hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.aux_sym_266 (hG.up (hG.aux_sym_351 h1 h2) (by omega)) (aux_le_lem_972 hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.aux_sym_266 le_rfl le_rfl) (by omega)
  refine of_poly_lem_24 hH (of_poly_lem_174 hA hB) hd hd
    (hG.aux_sym_351 (hG.up h1 (by omega)) h3) ?_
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

theorem of_poly_lem_19 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : polyDef_150 G g k H p) (hA : polyDef_203 G g k H A) : polyDef_203 G g (k + 2) H (C p * A) := by
  have h1 := aux_le_lem_3250 hG (g := g) (k := k) le_rfl
  have h2 := aux_le_lem_4112 hG (g := g) (k := k) le_rfl
  refine of_poly_lem_24 hH (of_poly_lem_274 hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.aux_sym_266 le_rfl le_rfl) (by omega)) (hG.aux_sym_351 h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem of_poly_coeff_lem_10 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (aux_sym_8921 : auxDef_682 P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : polyDef_203 G g k H A) : polyDef_150 G g (k + 7) H (aux_sym_8915 P A) := by
  have hg : g ≤ G^[k] g := hG.aux_sym_582 k g
  have hnk : P.natDegree ≤ G^[k] g := aux_sym_8921.1.trans hg
  have h := poly_of_coeff_lem_3 hm hn aux_sym_8921 hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (aux_le_lem_4112 hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (aux_le_lem_3250 hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.aux_sym_266 (hG.aux_sym_351 (hG.aux_sym_266 hnk le_rfl) (hG.up hg (by omega)))
      (aux_le_lem_972 hG (k := k) (c := 2) (by norm_num))
  have aux_sym_6438 : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have aux_sym_8407 : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (aux_le_lem_3250 hG (aux_le_lem_4112 hG le_rfl))
    exact hG.aux_sym_32 aux_sym_8407 (hG.up (hG.aux_sym_266 hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.aux_sym_351 (hG.aux_sym_351 (hG.aux_sym_351 (hG.aux_sym_351 a1 a2) (hG.up a3 (by omega)))
      (hG.up aux_sym_6438 (by omega))) (hG.up a2 (by omega))
  refine of_poly_lem_36 hH h ?_ hX ?_
  · exact hG.up (hG.aux_sym_266 (hG.up le_rfl (by omega)) (hG.aux_sym_351 (hG.aux_sym_266 hnk le_rfl)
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

theorem of_poly_coeff_lem_38 (hG : aux_sym_8606 G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : polyDef_150 G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (h_step_36950 : D * Q = N) : polyDef_150 G g (k + 5) H Q := by
  have h := of_poly_coeff_lem_19 hD0 hD.2 hN hQ h_step_36950
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.aux_sym_351 (aux_le_lem_4112 hG le_rfl) (aux_le_lem_4112 hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.aux_sym_266 (hG.aux_sym_266 (hG.up le_rfl (by omega)) a1) (aux_le_lem_972 hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.aux_sym_351 (hG.up (hG.aux_sym_1341 (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine of_poly_lem_36 hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end AuxNs896

end AuxNs3019.AuxNs6255.AuxNs4171
