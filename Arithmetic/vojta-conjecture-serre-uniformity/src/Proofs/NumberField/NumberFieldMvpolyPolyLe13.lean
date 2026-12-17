module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.MvPolynomial.MvpolyPolyMatrix9
public import Proofs.NumberField.NumberFieldMvpolyPoly46
public import Proofs.NumberField.NumberFieldMvpolyPolyEq13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.AuxNs35 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.NumberFieldMvpolyNs24

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem aux_le_lem_4221 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem aux_le_lem_2123 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := aux_le_lem_4221 hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem aux_le_lem_4309 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := aux_le_lem_4221 hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem aux_sym_582 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := aux_le_lem_2123 hG b; omega).trans (aux_sym_582 hG k (G b))

theorem aux_le_lem_10168 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (aux_sym_582 h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem aux_le_lem_9241 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (b : ℕ) : G b ≤ G' b :=
  aux_le_lem_10168 h (i := 1) (by norm_num) b

theorem aux_le_lem_523 (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem aux_le_lem_7351 (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem aux_le_lem_2409 {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem aux_le_lem_2297 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := aux_le_lem_7351 _
  have h1 := aux_le_lem_4221 h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := aux_le_lem_10168 h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem aux_le_lem_8403 (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    AuxNs333.auxDef_6344 M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold AuxNs333.auxDef_6344
  refine (aux_le_lem_523 _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem aux_le_lem_10141 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) :
    AuxNs333.auxDef_952 (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with h_step_20107
  set Q := a + M + 4 with h_step_49587
  have hM : 1000 ≤ M := aux_le_lem_4309 h.1 _
  have h_step_27082 : Q ^ 8 ≤ G' g := aux_le_lem_2297 h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h_step_27082)
  have aux_sym_10470 := aux_le_lem_8403 M Q (by omega)
  have h_step_30992 : 2 ≤ AuxNs333.auxDef_6344 M M := by
    unfold AuxNs333.auxDef_6344
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have h_step_40633 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have aux_sym_7858 : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := h_step_40633
  have hbase : AuxNs333.auxDef_6344 M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc AuxNs333.auxDef_6344 M M + (M + 1) + 3 ≤ AuxNs333.auxDef_6344 M M * (M + 4) := by
          have := aux_le_lem_2409 h_step_30992 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul aux_sym_10470 Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold AuxNs333.auxDef_952
  conv_lhs => unfold AuxNs333.auxDef_6344
  calc (AuxNs333.auxDef_6344 M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) aux_sym_7858

theorem aux_le_lem_8986 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have h_step_2695 : G g ≤ G (G (G g)) := aux_sym_582 h.1 2 (G g)
  have h_step_39004 : G (G g) ≤ G (G (G g)) := aux_sym_582 h.1 1 (G (G g))
  have h_step_27082 := aux_le_lem_2297 h g
  set M := G (G (G g)) with h_step_20107
  set Q := a + M + 4 with h_step_49587
  have hM : 1000 ≤ M := aux_le_lem_4309 h.1 _
  set aux_sym_5370 := AuxNs333.auxDef_6344 M M with h_step_39339
  have aux_sym_10470 : aux_sym_5370 ≤ 2 ^ (8 * Q ^ 4) := aux_le_lem_8403 M Q (by omega)
  have aux_sym_4200 : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have aux_sym_1386 : 1 ≤ Q := by omega
  have aux_sym_5010 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right aux_sym_1386 (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right aux_sym_1386 (by norm_num)
  have h_step_3077 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have h_step_40530 : 13 ≤ Q ^ 5 := by omega
  have h_step_40633 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : aux_sym_5370 ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc aux_sym_5370 ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left aux_sym_10470 M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right aux_sym_1386 aux_sym_4200
      _ ≤ 2 ^ (Q * Q) := aux_le_lem_523 Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : aux_sym_5370 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have aux_sym_755 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have aux_sym_10106 : (aux_sym_5370 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : aux_sym_5370 ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left aux_sym_10470 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with h_step_41183
  have hP : (aux_sym_5370 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul aux_sym_10106 h3) hsq
      _ = 2 ^ E := by rw [h_step_41183, pow_add, pow_add]
  have h1P : 1 + (aux_sym_5370 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have h_step_11323 : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have h_step_41390 : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [h_step_41183]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul h_step_11323 h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h_step_41390

theorem aux_lem_23 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := aux_le_lem_4221 h.1 (G g)
  have h2 : G (G g) ≤ G' g := aux_le_lem_10168 h (i := 2) (by norm_num) g
  have hG := aux_le_lem_4309 h.1 g
  have aux_sym_10627 : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with h_step_37092
  have h_step_47965 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := h_step_47965.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := h_step_47965.trans (h1.trans h2)

theorem aux_lem_22205 {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : mvpolyDef_257 e R t) : mvpolyDef_257 e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem aux_lem_7501 {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem of_mvpoly_lem_436 (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.AuxNs32 ρ g) : 𝒮.AuxNs32 ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs4315 g q → AuxNs4315 g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => AuxNs3435.aux_sym_6714 hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => AuxNs3435.aux_sym_6714 hg (hρ i)⟩

theorem aux_lem_31054 {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : AuxNs6360 g (w ∘ f) v) : AuxNs6360 g w v := by
  obtain ⟨p, q, hp, hq, aux_sym_8036, heq⟩ := h
  refine ⟨rename f p, rename f q, AuxNs3435.aux_sym_10023 hp f, AuxNs3435.aux_sym_10023 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem aux_sym_6339 (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910

namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.AuxNs35
  aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.NumberFieldMvpolyNs24

theorem aux_lem_18031 : AuxNs4486 := by
  intro hT hS h_step_28865 a G G' aux_sym_5024 h_step_39645 h_step_18235 h_step_18403 h_step_20369 σ _ _ r 𝓛 g x V A ha hρ hsize h_step_31185
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := aux_le_lem_2123 aux_sym_5024.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h_step_13691 : 1 ≤ 𝓛.aux_decl_136 := by
    unfold AuxNs455.aux_decl_136
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => aux_sym_6339 (𝓛.c k)]
  have hgg : G g ≤ G' g := aux_le_lem_9241 aux_sym_5024 g
  have aux_sym_5406 : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases h_step_39645 σ r 𝓛 g x V A ρ ha' hρ hsize h_step_31185 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_step_40194, hc, aux_sym_1515, hreg, h_step_40667, hq,
    h_step_44368, hlast⟩
  · exact Or.inr (Or.inl (aux_lem_22205 hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with h_step_26333
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have h_step_40784 : Monotone G := aux_sym_5024.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_step_6674 : 𝒮.AuxNs32 ρ (G (G g)) := of_mvpoly_lem_436 𝒮 ρ h1 h_step_40194
  obtain ⟨κ, _, V', h_step_7843, hV'⟩ := h_step_20369 γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' h_step_40194
  obtain ⟨ι, κ₂, _, _, Y, hι, h_step_5484, hY⟩ := h_step_18403 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl h_step_6674
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_step_23577 : card (γ ⊕ Bool) ≤ m := by
    have := h_step_40194.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_step_23577 hι (fun i => AuxNs3435.aux_sym_6714 h2 (h_step_7843 i))
    (fun i => AuxNs3435.aux_sym_10023 (h_step_5484 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_step_30317, aux_sym_8282⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_step_41793, hw⟩ := h_step_18235 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' h_step_40194 hvalid h_step_30317 (by rw [aux_sym_8282]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_step_41793 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨aux_sym_1515, hreg, by
    show 𝒮.aux_sym_271 c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [h_step_40667]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_step_36500 | ⟨h_step_6636, h_step_35791⟩
  · left
    refine aux_lem_7501 (aux_le_lem_10141 aux_sym_5024 g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_step_36500
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have h_step_2799 : AuxNs333.mvpolyAevalDef_79 Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨h_step_6636, fun i => ?_⟩
    have := h_step_35791 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, h_step_37304, aux_sym_4653, aux_sym_8921, h_step_9043, h_step_40408⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => h_step_5484 i) h_step_2799
  obtain rfl : h_step_37304 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, h_step_41793, hw, hzy, h_step_31961⟩ := (hY E (algebraMap ℚ E ∘ c)).2 aux_sym_4653 h_step_40408
  classical
  set aux_sym_5370 := AuxNs333.auxDef_6344 m m
  set N := aux_sym_5370 ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (aux_sym_5370 : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.aux_decl_136) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.aux_decl_136) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.aux_decl_136) := by simp
      _ ≤ G g * (G g * 𝓛.aux_decl_136) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_40194.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have aux_sym_10470 : 1 ≤ aux_sym_5370 := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (aux_sym_5370 : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast aux_sym_10470)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => aux_sym_6339 (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h_step_48525, aux_sym_5417, h_step_5253, h_step_49701, h_step_5283⟩ := h_step_28865 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image aux_sym_4653) z q t₀ h_step_41793 hw (aux_sym_8921.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => h_step_9043 l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using h_step_31961 b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    aux_le_lem_8986 aux_sym_5024 g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2) with h_step_19517
  have h_step_20419 : h = (aux_sym_5370 : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N aux_sym_5370
  have h_step_48824 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.aux_decl_136 := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.aux_decl_136 := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + ∑ j, ht (c j)) := by rw [h_step_20419]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * aux_sym_5370 ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.aux_decl_136) := by gcongr
      _ = K * 𝓛.aux_decl_136 := by rw [h_step_19517]; push_cast; ring
  have aux_sym_8602 : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.aux_decl_136 := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.aux_decl_136 ≤ G g * (1 + K) * 𝓛.aux_decl_136 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.aux_decl_136 ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.aux_decl_136 :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ h_step_41793 _ h_step_5253 hw.2.1 h_step_49701 with hrel | h_step_26873
  · refine Or.inr (Or.inl (aux_lem_22205 hgg ?_ hrel))
    rw [abs_of_nonneg aux_sym_8602]
    calc (G g : ℝ) * (𝓛.aux_decl_136 + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.aux_decl_136 + K * 𝓛.aux_decl_136) := by gcongr
      _ = G g * (1 + K) * 𝓛.aux_decl_136 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (aux_lem_23 aux_sym_5024 g (card γ) (card σ) r 𝓛.s h_step_40194.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans aux_sym_5406
    · exact (h_step_5253 b k).trans hΛ
  · intro b l
    refine aux_sym_3880 (aux_lem_23 aux_sym_5024 g (card γ) (card σ) r 𝓛.s h_step_40194.1 hs ha).1 ?_
    refine card_lem_74 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) h_step_40194.2.1 h_step_40194.2.2.1 (h_step_40194.2.2.2.1 l)
      (aux_lem_31054 (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact of_mvpoly_matrix_lem_2 𝓛 x V A h_step_31185 ρ hρ 𝒮 c ϑ h_step_40667 h_step_44368 z' m₀ m₁ h0 h_step_48525 _ (aux_sym_5417.trans hΛ) h_step_26873
      (h_step_5283 t ϑ hreg)

end aux_sym_5167.V.AuxNs391
