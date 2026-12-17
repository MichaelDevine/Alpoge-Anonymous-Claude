import Proofs.NumberField.NumberFieldPlacePoly5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def AuxNs238 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L),
  ∃ τ A, S.auxDef_1821 τ A

def aux_sym_7370 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L) (τ : AuxNs2911 K L)
  (A : Finset K), S.auxDef_1821 τ A → ∃ aux_sym_4578, S.auxDef_2247 aux_sym_4578

def aux_sym_9301 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L) (τ : AuxNs2911 K L)
  (A : Finset K), S.auxDef_1821 τ A → S.aux_decl_768 τ

def aux_sym_448 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L) (τ : AuxNs2911 K L)
  (aux_sym_1797 : L[X][X]), AuxNs699 S.P.m aux_sym_1797 → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on aux_sym_1797).card →
  ∃ aux_sym_2678 : Finset (L × L), aux_sym_2678.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev aux_sym_1797 z = 0 → z ∉ aux_sym_2678 →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.aux_sym_246 τ z ≤ S.Λ.wt

def complexNormFinsetDef_10 : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def aux_sym_7618 : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → AuxNs5479 U n (T : Set K) → T.card < 65 * n ^ 2

def aux_sym_10280 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L)
  (aux_sym_4578 aux_sym_1797 : L[X][X]), S.auxDef_2247 aux_sym_4578 → S.auxDef_4857 aux_sym_4578 aux_sym_1797 → ∃ ρ, S.auxDef_5211 aux_sym_1797 ρ

def AuxNs119 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L)
  (aux_sym_4578 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : AuxNs2911 K L), S.AuxNs2000 aux_sym_4578 O₁ O₂ ρ₁ ρ₂ →
  ∃ aux_sym_9380 : Finset L, aux_sym_9380.card ≤ 3 * S.P.m * S.P.aux_sym_4386 ∧ ∀ x, x ∉ aux_sym_9380 → ∀ n, aux_decl_607 aux_sym_4578 (n + 2) x →
    aux_sym_142 O₁ O₂ x ∧ (∃ x', AuxNs57 O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ aux_sym_8060 O₁ x, S.auxDef_8452 τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ aux_sym_8060 (swap O₂) y, S.auxDef_8452 τ₁ τ₂ ρ₂ (x', y) ∧ aux_decl_607 aux_sym_4578 n x'

def aux_sym_2639 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : AuxNs2911 K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.auxDef_8452 τ₁ τ₂ ρ₁ (x, y) → S.auxDef_8452 τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.aux_sym_10526) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.aux_sym_10526) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.auxDef_4316 τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.auxDef_4316 τ₂ x x' ≤ 2 * S.Λ.wt

def aux_sym_6929 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L)
  (aux_sym_4578 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : AuxNs2911 K L), S.AuxNs2000 aux_sym_4578 O₁ O₂ ρ₁ ρ₂ → S.aux_decl_768 τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ aux_sym_995, S.aux_sym_107 O₁ O₂ τ₂ (S.s x) aux_sym_995

def aux_sym_3065 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (aux_sym_995 : Finset L), AuxNs699 m O₁ → AuxNs699 m O₂ →
  aux_decl_550 O₁ * polyDef_208 O₂ ≤ polyDef_208 O₁ * aux_decl_550 O₂ → (∀ v ∈ aux_sym_995, aux_sym_142 O₁ O₂ v ∧ ∀ v', AuxNs57 O₁ O₂ v v' → v' ∈ aux_sym_995) →
    ∑ v ∈ aux_sym_995, aux_sym_4184 O₁ O₂ v = 0

def AuxNs301 : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (aux_sym_995 : Finset L), aux_sym_995.Nonempty →
  (∀ v ∈ aux_sym_995, aux_sym_142 O₁ O₂ v ∧ (∃ v', AuxNs57 O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', AuxNs57 O₁ O₂ v v' → v' ∈ aux_sym_995) →
    ∃ v ∈ aux_sym_995, aux_sym_4184 O₁ O₂ v ≠ 0

def numberFieldPlacePolyDef_13 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def finsetCardDef_68 : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def numberFieldPlacePolyDef_12 : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def numberFieldPlaceLogDef_4 : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def numberFieldPlacePolyDef_2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ aux_sym_78 w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def AuxNs13 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L)
  (aux_sym_4578 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.AuxNs2000 aux_sym_4578 O₁ O₂ ρ₁ ρ₂

def AuxNs115 {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def aux_sym_7586 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L) (aux_sym_4578 : L[X][X]),
  S.AuxNs392 aux_sym_4578 → AuxNs115 S.s S.s' S.X (2 * S.P.m * S.P.N)

def polyRingHomFinsetDef_2 : Prop := ∀ (G : aux_sym_4014[X][X]) (V : Finset aux_sym_4014) (n : ℕ), ∃ Y : Finset aux_sym_4014,
  ∀ (L : Type) [Field L] (j : L →+* aux_sym_4014), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → aux_decl_607 H n v

def AuxNs411 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* aux_sym_4014) (P : aux_sym_5591) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → AuxNs5263 σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : AuxNs421 L P (U * finrank ℚ L), A.AuxNs1035 s X t) →
    AuxNs115 σ σ' X (2 * P.m * P.N)

structure AuxNs6619 : Prop where
  p1 : aux_sym_918
  p2 : aux_sym_918 → aux_sym_3199
  aux_sym_838 : aux_sym_7320
  aux_sym_6053 : aux_sym_7320 → place_ring_hom_aux
  aux_sym_4793 : aux_decl_683
  aux_sym_7804 : aux_sym_918 → aux_sym_7320 → aux_decl_800
  aux_sym_7726 : aux_sym_2651
  aux_sym_9678 : aux_sym_918 → aux_sym_4887
  aux_sym_9482 : aux_sym_2651 → aux_sym_4887 → aux_sym_10220
  x1 : aux_sym_8729
  aux_sym_9368 : aux_sym_8729 → aux_sym_5471
  aux_sym_9616 : aux_sym_5185
  aux_sym_647 : aux_sym_5471 → aux_sym_9015
  aux_sym_3929 : aux_sym_3199 → aux_sym_7320 → aux_sym_5185 → aux_sym_9015 → polyFinrankSubmoduleDef → polySubmoduleEvalDef → aux_sym_6276
  aux_sym_6912 : polyFinrankSubmoduleDef
  aux_sym_6340 : polyFinrankSubmoduleDef → polyCardDef_3
  aux_sym_4742 : polyFinrankSubmoduleDef → finsetCardDef_34
  aux_sym_5166 : polyFinrankSubmoduleDef → polySubmoduleEvalDef
  c1 : polyFinrankSubmoduleDef → AuxNs335
  c2 : polyFinrankSubmoduleDef → polyCardDef_3 → AuxNs335 → aux_sym_2246
  aux_sym_10146 : polyFinrankSubmoduleDef → aux_sym_2246 → aux_sym_6164
  aux_sym_10046 : aux_sym_8862
  aux_sym_4544 : polyFinrankSubmoduleDef → AuxNs335 → aux_sym_2246 → aux_sym_8862 → aux_sym_11020
  aux_sym_6327 : polyFinrankSubmoduleDef → aux_sym_10324
  aux_sym_6317 : polyFinrankSubmoduleDef → aux_sym_6541
  aux_sym_4986 : polyFinrankSubmoduleDef → polyCardDef_3 → aux_sym_2246 → aux_sym_2359
  aux_sym_6475 : polyFinrankSubmoduleDef → polyCardDef_3 → eval_aux
  s1 : aux_sym_7320 → AuxNs238
  s2 : aux_sym_7320 → place_ring_hom_aux → aux_decl_800 → aux_sym_6276 → polyFinrankSubmoduleDef → finsetCardDef_34 → aux_sym_7370
  aux_sym_7098 : aux_sym_7320 → place_ring_hom_aux → aux_sym_6276 → polyFinrankSubmoduleDef → finsetCardDef_34 → aux_sym_9301
  aux_sym_9858 : place_ring_hom_aux → aux_decl_800 → aux_sym_6276 → polyFinrankSubmoduleDef → aux_sym_2246 → aux_sym_6164 → aux_sym_448
  aux_sym_4434 : complexNormFinsetDef_10
  aux_sym_4813 : aux_sym_5185 → aux_sym_9015 → complexNormFinsetDef_10 → aux_sym_7618
  e1 : polyFinrankSubmoduleDef → polyCardDef_3 → aux_sym_2246 → aux_sym_11020 → aux_sym_10324 → aux_sym_6541 → aux_sym_10280
  e2 : polyFinrankSubmoduleDef → polyCardDef_3 → aux_sym_2246 → aux_sym_6541 → aux_sym_2359 → aux_sym_448 → AuxNs119
  aux_sym_7858 : place_ring_hom_aux → aux_sym_2639
  aux_sym_755 : place_ring_hom_aux → AuxNs119 → aux_sym_2639 → aux_sym_6929
  aux_sym_6595 : polyFinrankSubmoduleDef → polyCardDef_3 → aux_sym_3065
  aux_sym_8197 : AuxNs301
  aux_sym_6300 : numberFieldPlacePolyDef_13
  aux_sym_6219 : finsetCardDef_68
  aux_sym_6502 : aux_sym_918 → numberFieldPlacePolyDef_12
  aux_sym_10255 : numberFieldPlaceLogDef_4
  aux_sym_7038 : aux_sym_7320 → numberFieldPlacePolyDef_13 → finsetCardDef_68 → numberFieldPlacePolyDef_12 → numberFieldPlacePolyDef_2
  aux_sym_8291 : aux_sym_918 → place_ring_hom_aux → eval_aux → AuxNs238 → aux_sym_9301 → aux_sym_6929 → aux_sym_3065 → AuxNs301 → numberFieldPlaceLogDef_4 → numberFieldPlacePolyDef_2 → AuxNs13
  aux_sym_1340 : aux_decl_683 → polyFinrankSubmoduleDef → aux_sym_6541 → aux_sym_10280 → AuxNs13 → aux_sym_7586
  aux_sym_10981 : polyRingHomFinsetDef_2
  key : polyFinrankSubmoduleDef → AuxNs238 → aux_sym_7370 → aux_sym_7586 → polyRingHomFinsetDef_2 → AuxNs411

theorem AuxNs6619.aux_sym_4991 (h : AuxNs6619) : aux_sym_10220 ∧ aux_sym_7618 ∧ AuxNs411 := by
  have p2 := h.p2 h.p1
  have aux_sym_6053 := h.aux_sym_6053 h.aux_sym_838
  have aux_sym_7804 := h.aux_sym_7804 h.p1 h.aux_sym_838
  have aux_sym_647 := h.aux_sym_647 (h.aux_sym_9368 h.x1)
  have b := h.aux_sym_6340 h.aux_sym_6912
  have c := h.aux_sym_4742 h.aux_sym_6912
  have aux_sym_3929 := h.aux_sym_3929 p2 h.aux_sym_838 h.aux_sym_9616 aux_sym_647 h.aux_sym_6912 (h.aux_sym_5166 h.aux_sym_6912)
  have c1 := h.c1 h.aux_sym_6912
  have c2 := h.c2 h.aux_sym_6912 b c1
  have aux_sym_6317 := h.aux_sym_6317 h.aux_sym_6912
  have s1 := h.s1 h.aux_sym_838
  have aux_sym_9858 := h.aux_sym_9858 aux_sym_6053 aux_sym_7804 aux_sym_3929 h.aux_sym_6912 c2 (h.aux_sym_10146 h.aux_sym_6912 c2)
  have aux_sym_755 := h.aux_sym_755 aux_sym_6053 (h.e2 h.aux_sym_6912 b c2 aux_sym_6317 (h.aux_sym_4986 h.aux_sym_6912 b c2) aux_sym_9858) (h.aux_sym_7858 aux_sym_6053)
  have aux_sym_8291 := h.aux_sym_8291 h.p1 aux_sym_6053 (h.aux_sym_6475 h.aux_sym_6912 b) s1 (h.aux_sym_7098 h.aux_sym_838 aux_sym_6053 aux_sym_3929 h.aux_sym_6912 c) aux_sym_755 (h.aux_sym_6595 h.aux_sym_6912 b) h.aux_sym_8197 h.aux_sym_10255
    (h.aux_sym_7038 h.aux_sym_838 h.aux_sym_6300 h.aux_sym_6219 (h.aux_sym_6502 h.p1))
  have e1 := h.e1 h.aux_sym_6912 b c2 (h.aux_sym_4544 h.aux_sym_6912 c1 c2 h.aux_sym_10046) (h.aux_sym_6327 h.aux_sym_6912) aux_sym_6317
  exact ⟨h.aux_sym_9482 h.aux_sym_7726 (h.aux_sym_9678 h.p1), h.aux_sym_4813 h.aux_sym_9616 aux_sym_647 h.aux_sym_4434,
    h.key h.aux_sym_6912 s1 (h.s2 h.aux_sym_838 aux_sym_6053 aux_sym_7804 aux_sym_3929 h.aux_sym_6912 c) (h.aux_sym_1340 h.aux_sym_4793 h.aux_sym_6912 aux_sym_6317 e1 aux_sym_8291) h.aux_sym_10981⟩

end AuxNs604.AuxStruct23
