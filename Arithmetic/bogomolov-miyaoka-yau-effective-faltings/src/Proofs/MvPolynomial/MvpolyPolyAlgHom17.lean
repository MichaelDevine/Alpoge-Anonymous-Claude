module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def auxDef_6547 (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def mvpolyPolyEvalDef_10 (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (auxDef_6547 e)).toRingHom (X (.inr (.inr true)))

private theorem aeval_eq_of_mvpoly_poly_lem_4 {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvpolyPolyEvalDef_10 e q) = mvpolyPolyEvalDef_14 c (x ∘ e) ϑ q := by
  unfold mvpolyPolyEvalDef_10 mvpolyPolyEvalDef_14
  refine (Polynomial.hom_eval₂ q (rename (auxDef_6547 e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [aux_sym_636]
    · intro i
      cases i <;> simp [aux_sym_636, auxDef_6547]
  · simp

private theorem of_mvpoly_poly_lem_106 (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : AuxNs4315 b q) : aux_sym_388 (3 * b + 1) (mvpolyPolyEvalDef_10 e q) := by
  unfold mvpolyPolyEvalDef_10
  rw [Polynomial.eval₂_eq_sum_range]
  have h := sum_of_mvpoly_lem_2 (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (auxDef_6547 e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact aux_sym_6714 (by omega) (aux_lem_8754 (aux_sym_10023 (hq.2 i) (auxDef_6547 e))
        (aux_lem_9332 (mvpoly_lem_226 (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact aux_sym_6714 (by have := hq.1; omega) h

end Eval

private theorem of_mvpoly_poly_lem_7 {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : AuxNs4315 b q) : AuxNs4315 b' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

private theorem poly_of_mvpoly_lem {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : AuxNs4315 b q) : AuxNs4315 (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact aux_lem_8754 (hq.2 (k + 1)) (mvpoly_lem_66 hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact mvpoly_lem_83 _

private theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem aux_le_lem_8361 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  have h_step_21241 : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ h_step_21241
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem aux_le_lem_5815 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have aux_sym_8526 : id ≤ G := fun x => aux_le_lem_253 hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le aux_sym_8526 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section AuxNs1544
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem aux_iff_lem_851 (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.AuxNs315 c t ϑ ↔ mvpolyPolyEvalDef_14 c t ϑ 𝒮.W = 0 ∧ mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B) ≠ 0 := by
  simp only [AuxNs1544.AuxNs315, AuxNs1544.aux_sym_271, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def auxDef_8588 : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def mvpolyPolyProdDef (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename auxDef_8588 (Y j i)
  | .inr (.inl _) => mvpolyPolyEvalDef_10 e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (mvpolyPolyEvalDef_10 e (Polynomial.derivative 𝒮.W) * ∏ l, (mvpolyPolyEvalDef_10 e (𝒮.A l) * mvpolyPolyEvalDef_10 e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => mvpolyPolyEvalDef_10 e 𝒮.B * X (.inl l) - mvpolyPolyEvalDef_10 e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem poly_aeval_iff_of_mvpoly_lem_2 (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvpolyPolyProdDef 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ mvpolyPolyEvalDef_14 c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (mvpolyPolyEvalDef_14 c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (mvpolyPolyEvalDef_14 c (x ∘ e) ϑ (𝒮.A l) * mvpolyPolyEvalDef_14 c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, mvpolyPolyEvalDef_14 c (x ∘ e) ϑ 𝒮.B * x l = mvpolyPolyEvalDef_14 c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have aux_sym_5649 : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ auxDef_8588 = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, mvpolyPolyProdDef, aeval_rename, aux_sym_5649, aeval_eq_of_mvpoly_poly_lem_4, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem aeval_iff_of_mvpoly_poly_lem (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.AuxNs315 c t ϑ → (∀ i, aeval (𝒮.aux_sym_271 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.aux_sym_271 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, mvpolyPolyEvalDef_14 c t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          mvpolyPolyEvalDef_14 (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        mvpolyPolyEvalDef_14 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.AuxNs91 ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem of_mvpoly_lem_431 {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : aux_sym_388 n F) :
    aux_sym_388 (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact aux_lem_33424 h (aux_lem_16499 (mvpoly_lem_66 (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem of_mvpoly_card_lem_8 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.AuxNs32 ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, aux_sym_388 ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : aux_sym_388 (G (G g)) (mvpolyPolyProdDef 𝒮 e Y i) := by
  have hW := of_mvpoly_poly_lem_106 e hsize.2.1
  have hB := of_mvpoly_poly_lem_106 e hsize.2.2.1
  have hA := fun l => of_mvpoly_poly_lem_106 e (hsize.2.2.2.1 l)
  have h_step_35702 := aux_le_lem_253 hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine aux_sym_6714 ?_ (aux_sym_10023 (hY j i) auxDef_8588)
    refine le_trans ?_ (hG.2 (G g))
    unfold aux_sym_6031
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact aux_sym_6714 ((aux_le_lem_8361 hG g _ (by nlinarith)).trans h_step_35702) hW
  · have aux_sym_8200 := prod_of_mvpoly_lem_2 Finset.univ _ fun l _ => aux_lem_8754 (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at aux_sym_8200
    have h := of_mvpoly_lem_431 (aux_lem_8754 (mvpoly_lem_226 (.inr (.inr false)))
      (aux_lem_8754 (of_mvpoly_poly_lem_106 e (poly_of_mvpoly_lem hsize.2.1)) aux_sym_8200))
    exact aux_sym_6714 ((aux_le_lem_8361 hG g _ (by nlinarith)).trans h_step_35702) h
  · have h := aux_lem_8754 hB (mvpoly_lem_226 (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [mvpolyPolyProdDef, sub_eq_add_neg]
    have h' := aux_lem_33424 h (aux_lem_16499 (aux_sym_6714 (Nat.le_succ _) (hA (.inl l))))
    exact aux_sym_6714 ((aux_le_lem_8361 hG g _ (by nlinarith)).trans h_step_35702) h'

end AuxNs1544

theorem aux_lem_15785 : auxDef_5782 := by
  intro hRoot h_step_46287 a G G' h_step_49494 γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := h_step_49494
  obtain ⟨J, _, D, P, h_step_42762, hN⟩ := h_step_46287 a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, aux_sym_388 ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          mvpolyPolyEvalDef_14 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (of_mvpoly_poly_lem_7 (aux_le_lem_253 hG g) hsize.2.1) (h_step_42762 j).1 (h_step_42762 j).2
  choose κ hκ Y h_step_5484 hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, mvpolyPolyProdDef 𝒮 e Y,
    fun i => aux_sym_6714 ((aux_le_lem_5815 hG g).trans (hG' g)) (of_mvpoly_card_lem_8 𝒮 ρ hG hσ hsize e Y h_step_5484 i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (poly_aeval_iff_of_mvpoly_lem_2 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.AuxNs315 c (x ∘ e) ϑ := (aux_iff_lem_851 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(aeval_iff_of_mvpoly_poly_lem 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : mvpolyPolyEvalDef_14 c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, AuxNs1544.aux_sym_271]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (aux_iff_lem_851 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (poly_aeval_iff_of_mvpoly_lem_2 𝒮 e Y x c ϑ _).mpr
      ⟨(aeval_iff_of_mvpoly_poly_lem 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : mvpolyPolyEvalDef_14 c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, AuxNs1544.aux_sym_271]
    field_simp

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
