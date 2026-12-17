import Proofs.General.AuxLemmas1327

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896 aux_sym_9190.AuxNs4048
open Fintype (card)

namespace AuxNs5461

private theorem aux_sym_6714 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aeval_eq_of_mvpoly_lem_60 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_416 c x P = aeval (Sum.elim c x) P := by
  simp [aux_sym_416, aeval_def, algebraMap_int_eq]

private theorem aux_sym_2151 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (AuxNs3157.AuxNs47.subst c P) = aux_sym_416 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = aux_sym_416 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [aux_sym_416]
    · rintro (k | l) <;> simp [aux_sym_416]
  exact RingHom.congr_fun h P

private theorem mvpoly_lem_10 {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (AuxNs3157.AuxNs47.subst c P) = AuxNs3157.AuxNs47.subst c (pderiv (Sum.inr l)
        P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [AuxNs3157.AuxNs47.subst]
  | add p q hp hq =>
    simp only [AuxNs3157.AuxNs47.subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (AuxNs3157.AuxNs47.subst c (X i)) =
        AuxNs3157.AuxNs47.subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [AuxNs3157.AuxNs47.subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [AuxNs3157.AuxNs47.subst, pderiv_X]
        · simp [AuxNs3157.AuxNs47.subst, pderiv_X, h]
    simp only [AuxNs3157.AuxNs47.subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem mvpoly_matrix_ne_zero_lem_5 {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ)
    (h : mvpolyFinsetAevalDef_14 (Finset.univ.map e) (fun i => AuxNs3157.AuxNs47.subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else aux_sym_416 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply aux_sym_6589
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun h_step_54861 l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun h_step_54861 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [mvpoly_lem_10, aux_sym_2151, mul_comm]

private theorem matrix_det_ne_zero_lem_4 {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((aux_sym_5042 ε x V A ν).A (.inl i))
      ((aux_sym_5042 ε x V A ν).ν (.inl i)) (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((aux_sym_5042 ε x V A ν).A (.inl i))
      ((aux_sym_5042 ε x V A ν).ν (.inl i)) (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [aux_sym_5042, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem aux_eq_lem_4276 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : AuxNs4590 ι s s' r' S)
    (k : auxDef_35 ι s s' r') : aux_sym_2944 (z.map f) k = f (aux_sym_2944 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem aux_eq_lem_1839 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : AuxNs4590 ι s s' r' S)
    (hf : ∀ k, f (aux_sym_2944 z k) = aux_sym_2944 z k) : z.map f = z := by
  cases z
  simp only [AuxNs4590.map, AuxNs4590.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section AuxStruct121
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AuxStruct121 σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_sym_9670 (i : ℕ) : κ.aux_sym_931 i = 0 ∨ κ.aux_sym_931 i = 1 := by
  unfold AuxStruct121.aux_sym_931
  split_ifs <;> simp

omit [Fintype σ] in
private theorem aux_ne_zero_lem_394 {W : ℕ} (z : AuxNs4590 (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.AuxNs315 z W) (i : aux_sym_264 (σ ⊕ Fin r) r' r) : (κ.aux_sym_201 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [AuxStruct121.aux_sym_201, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem aux_ne_zero_lem_819 {D W l' : ℕ} (z : AuxNs4590 (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.AuxNs315 z W) : (κ.aux_sym_5421 z D W l').1 ≠ 0 ∧ (κ.aux_sym_5421 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [AuxStruct121.aux_sym_5421, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem aux_le_lem_1142 {W : ℕ} {S : Type} [CommRing S] (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S)
    (hL : κ.auxDef_3529 W) (i : aux_sym_264 (σ ⊕ Fin r) r' r) :
    (κ.aux_sym_201 z i).2.2.1.natAbs + (κ.aux_sym_201 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [AuxStruct121.aux_sym_201, AuxStruct121.aux_sym_931] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem card_le_lem_241 {D W l' : ℕ} {S : Type} [CommRing S] (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S)
    (hL : κ.auxDef_3529 W) (hD : D ≤ W) :
    (κ.aux_sym_5421 z D W l').2.2.1.natAbs + (κ.aux_sym_5421 z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have h_step_52772 : κ.aux_sym_308 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold AuxStruct121.aux_sym_308
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have h_step_5674 : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.aux_sym_5421 z D W l').2.2.1.natAbs ≤ l' + κ.aux_sym_308 D W := by
    simp only [AuxStruct121.aux_sym_5421]
    rcases aux_sym_9670 κ (s + r) with h | h <;> rcases aux_sym_9670 κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.aux_sym_5421 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [AuxStruct121.aux_sym_5421, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end AuxStruct121

private theorem card_le_lem_331 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (aux_sym_264 (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [aux_sym_264, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem aux_le_lem_2402 {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem aux_sym_1741 (hF : auxDef_8382) {a : ℕ} {G G' : ℕ → ℕ}
    (hS : aux_sym_9190.AuxNs896.AuxNs57 a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ aux_sym_6031 a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨h_step_19720, h_step_256⟩ := hS
  obtain ⟨-, -, h_step_25479⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := h_step_25479 G h_step_19720
  have h1 : g₀ ≤ G^[1] g := h₀.trans (h_step_19720.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h_step_256 g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem of_mvpoly_ideal_lem_34 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : aux_sym_8528.AuxNs6735 γ
    s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : AuxNs91 g 𝓜 I) (hg : g ≤ g') : AuxNs91 g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, h_step_16731, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, aux_sym_6714 hdl hg,
    ⟨hW.1.trans hg, fun k => aux_sym_6714 (hW.2 k) hg⟩, fun f => ⟨(h_step_16731 f).1.trans hg, fun k =>
        aux_sym_6714 ((h_step_16731 f).2 k) hg⟩, fun β => aux_sym_6714 (hP β) hg⟩

private theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : mvpolyDef_267 e r t) (he : e ≤ e') (hr : r ≤ r') : mvpolyDef_267 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem aux_le_lem_10415 (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem aux_le_lem_6507 (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end AuxNs5461

open AuxNs5461 in
theorem aux_lem_25760 : AuxNs5461 := by
  intro hC h_step_9001 hSB h_step_15425 h_step_35481 h_step_16681 hB hF a G G' h_step_49494 hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ
      h0 hsr hr'
    hl' hD hW hsize hγ' hc' aux_sym_8921 h_step_31185 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, h_step_52102, h_step_34045, h_step_53896, h_step_30172⟩ :=
      h_step_16681 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := auxDef_6105 a g
  obtain ⟨hg₀, h_step_42954, h_step_26861⟩ := aux_sym_1741 hF h_step_49494 h_step_30172
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, aux_sym_5417, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) aux_sym_5417
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have h_step_43670 : ∀ y : ℚ, 0 ≤ aux_sym_4157.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have h_step_13691 : 0 ≤ 𝓛.aux_decl_136 := by
    unfold AuxNs455.aux_decl_136
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h_step_43670 (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, aux_sym_4157.ht (Sum.elim 𝓛.c c' k) = 𝓛.aux_decl_136 + ∑ k, aux_sym_4157.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, AuxNs455.aux_decl_136]
    ring
  have h_step_48544 : ∑ k, aux_sym_4157.ht (c' k) ≤ g * Λ :=
    calc ∑ k, aux_sym_4157.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, h_step_26873⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨h_step_28750, h_step_28116, h_step_1246⟩ :=
    h_step_9001 hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize h_step_31185 (by omega) hν
  set P := aux_sym_2469 𝓛 ε W D l' x V A ν span
  let h_step_20903 : Fintype P := h_step_28750.fintype
  have h_step_32987 : card P ≤ auxDef_12751 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact h_step_28116
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      aux_sym_388 (auxDef_1545 (card σ + r) g W D l') n ∧ aux_sym_388 (auxDef_1545 (card σ + r) g W D l') d ∧
        aux_sym_416 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          aux_sym_416 (Sum.elim 𝓛.c c') x d * f = aux_sym_416 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, aux_sym_6653, hnd⟩ := h_step_1246 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [aeval_eq_of_mvpoly_lem_60], by
        rw [aeval_eq_of_mvpoly_lem_60, aeval_eq_of_mvpoly_lem_60]; exact hnd⟩
  choose num den hnum hden h_step_31994 hnd using hq
  have h_step_30978 : ∀ f : P, aux_sym_416 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (h_step_31994 f) f.2.1
  have h_step_50466 := hC σ γ' r g 𝓛 c' x V A hsize h_step_31185
  have h_step_24403 := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c')
      (𝓛.e.trans Function.Embedding.inl)
    (mvpolyDef_219 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => aux_sym_6714 (h_step_50466.1 i) (by omega))
    h_step_50466.2 h_step_31185.ne_zero (fun f => ⟨aux_sym_6714 (hnum f) hb2, aux_sym_6714 (hden f) hb2, h_step_30978 f,
        h_step_31994 f⟩)
  rcases h_step_24403 with hrel | ⟨h_step_2028, Φ, h_step_29008, h_step_43258, 𝓜, aux_sym_3979, h_step_35485, ϑ, v, co, sym, h_step_2949, aux_sym_5794, h_step_26073, aux_sym_8282, h_step_47412, aux_sym_3246⟩
  · left
    refine aux_lem_22205 hrel h_step_42954 ?_
    rw [hsum]
    simpa only [add_zero] using aux_le_lem_2402 (K := G g₀) (K' := G' g)
        (Y := 0) h_step_13691 hΛ le_rfl h_step_48544 h_step_26861
  right
  have h_step_32556 : mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 aux_sym_3979) aux_sym_3979 :=
      fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := aux_sym_3246 ℚ aux_sym_3979 _ ϑ v h_step_32556 h_step_26073
  have aux_sym_6589 : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [h_step_2949.1, aux_sym_8282] at h
    apply mul_left_cancel₀ (h_step_31994 f)
    rw [mul_comm, h, hnd f]
  let z := aux_sym_5042 ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := h_step_31185.ne_zero
  let aux_sym_6703 : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have h_step_43767 : ∀ k, (aux_sym_6703 (aux_sym_2944 z k)).elim 0 v = aux_sym_2944 z k := by
    intro k
    by_cases hk : aux_sym_2944 z k ∈ P
    · simp only [aux_sym_6703, dite_eq_left hk, Option.elim_some]
      exact aux_sym_6589 ⟨_, hk⟩
    · simp only [aux_sym_6703, dite_eq_right hk, Option.elim_none]
      by_contra aux_sym_8036
      exact hk ⟨Ne.symm aux_sym_8036, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.aux_sym_363 z ∨ (∃ i, y = κ.auxDef_116 z i) ∨ y = (κ.aux_sym_5421 z D W l').1 / (κ.aux_sym_5421 z D W l').2.1 ∨
        ∃ i, y = (κ.aux_sym_201 z i).1 / (κ.aux_sym_201 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have h_step_16512 : {κ : AuxStruct121 σ s 𝓛.s r | κ.AuxNs315 z W}.Finite :=
    (h_step_15425 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : AuxStruct121 σ s 𝓛.s r | κ.AuxNs315 z W}
  let h_step_55266 : Fintype ψ := h_step_16512.fintype
  have hgmem : ∀ κ : ψ, (κ.1.aux_sym_5421 z D W l').1 / (κ.1.aux_sym_5421 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (aux_ne_zero_lem_819 (D := D) (l' := l') κ.1 z hx κ.2).1
      (aux_ne_zero_lem_819 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have h_step_10860 : ∀ (κ : ψ) i, (κ.1.aux_sym_201 z i).1 ≠ 0 → (κ.1.aux_sym_201 z i).1 / (κ.1.aux_sym_201 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (aux_ne_zero_lem_394 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : AuxNs471 Φ (Bool × Bool) ψ (aux_sym_264 (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.aux_sym_5421 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.aux_sym_5421 z D W l').2.2.2),
      fun κ i => if h : (κ.1.aux_sym_201 z i).1 = 0 then none else
        some (sym ⟨_, h_step_10860 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.aux_sym_201 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.aux_sym_201 z i).2.2.2)⟩
  let 𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map aux_sym_6703, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.aux_sym_201 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.aux_sym_201 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, h_step_10860 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.aux_sym_201 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.aux_sym_201 z i).2.2.2) := fun κ i h => dite_eq_right h
  have h_step_33781 : 𝒩.name.map (fun o => o.elim 0 v) = aux_sym_5042 ε x V A ν :=
    aux_eq_lem_1839 (fun y => (aux_sym_6703 y).elim 0 v) z h_step_43767
  have h_step_17833 : MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := aux_sym_8921
      point := h_step_31185
      normal := hN.1
      names := h_step_33781
      named := by
        intro k φ hk
        have hk' : aux_sym_6703 (aux_sym_2944 z k) = some φ := (aux_eq_lem_4276 aux_sym_6703 z k).symm.trans hk
        by_cases h : aux_sym_2944 z k ∈ P
        · rw [show aux_sym_6703 (aux_sym_2944 z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show aux_sym_6703 (aux_sym_2944 z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, h_step_31185.aeval_fld_4, Or.inr (Or.inl rfl)⟩, aux_sym_6589 _⟩
      etale := ⟨.inr ⟨_, mvpoly_matrix_ne_zero_lem_5 𝓛.c 𝓛.e 𝓛.R _ h_step_31185.etale, Or.inr (Or.inr (Or.inl rfl))⟩, aux_sym_6589 _⟩
      span := ⟨.inr ⟨_, matrix_det_ne_zero_lem_4 ε x h_step_31185.ne_zero V A ν span h_step_26873,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, aux_sym_6589 _⟩
      fld_2520 := fun κ => κ.2.1
      aux_sym_4365 := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, aux_sym_6589 _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, aux_sym_6589 _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.aux_sym_201 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      aux_sym_8965 := by
        intro κ
        have hg := aux_ne_zero_lem_819 (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.aux_sym_5421 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.aux_sym_5421 z D W l').1
          rw [aux_sym_6589]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.aux_sym_201 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.aux_sym_201 z i).2.1 * v (sym ⟨_, h_step_10860 κ i h⟩) = (κ.1.aux_sym_201 z i).1
            rw [aux_sym_6589]
            exact mul_div_cancel₀ _ (aux_ne_zero_lem_394 κ.1 z hx κ.2 i) }
  refine ⟨h_step_2028, Φ, ψ, h_step_29008, h_step_43258, h_step_55266, 𝓜, aux_sym_4781.AuxNs6735.aux_decl_31 aux_sym_3979, aux_sym_3979, h_step_35485 ∘ Sum.inl, 𝒩, ϑ, v,
      of_mvpoly_ideal_lem_34 aux_sym_5794 h_step_42954,
    ?_, h_step_32556, ?_, ?_, h_step_26073, ?_, h_step_33781, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ auxDef_6097 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (h_step_15425 σ s 𝓛.s r W).1).trans (h_step_15425 σ s 𝓛.s r W).2
      have hE := card_le_lem_331 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, h_step_34045, hg₀]
    · exact (aux_le_lem_10415 _ _ _ _ j).trans ((card_le_lem_241 κ.1 z κ.2.1 hD).trans (h_step_53896.trans hg₀))
    · by_cases h : (κ.1.aux_sym_201 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (aux_le_lem_10415 _ _ _ _ j).trans ((aux_le_lem_1142 κ.1 z κ.2.1 i).trans
          ((aux_le_lem_6507 W D l' (card σ + r)).trans (h_step_53896.trans hg₀)))
  ·
    intro k
    refine (h_step_2949.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using aux_le_lem_2402 (K := G g₀) (K' := G' g)
        (Y := 0) h_step_13691 hΛ le_rfl h_step_48544 h_step_26861
  ·
    intro S _ c'' T Θ v' h_step_5605 h_step_32494
    obtain ⟨hT, hq', h_step_33593⟩ := aux_sym_3246 S c'' T Θ v' h_step_5605 h_step_32494
    have hbound : 2 * (auxDef_4920 (card σ + r) g W D l' + 1) *
        (card P * auxDef_1545 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) h_step_52102
    exact h_step_35481 σ γ' h_step_2028 Φ ψ P s r r' δ g (auxDef_1545 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (aux_sym_4781.AuxNs6735.aux_decl_31 aux_sym_3979) c' h_step_35485 x V A ν
      v num den co sym aux_sym_5794.1 aux_sym_8282 h_step_17833 (fun f =>
          ⟨hnum f, hden f, h_step_31994 f, by rw [aux_sym_6589]; exact hnd f⟩)
      S c'' T Θ v' h_step_5605 h_step_32494 (fun i => congrFun hT i) hq'
          (fun h hh h0 => h_step_33593 h (aux_sym_6714 hh hbound) h0)
  ·
    intro f
    refine (h_step_47412 f).trans ?_
    rw [hsum]
    exact aux_le_lem_2402 h_step_13691 hΛ (Finset.sum_nonneg fun l _ => h_step_43670 (x l)) h_step_48544 h_step_26861
end aux_sym_4781.aux_sym_9190.AuxNs207
