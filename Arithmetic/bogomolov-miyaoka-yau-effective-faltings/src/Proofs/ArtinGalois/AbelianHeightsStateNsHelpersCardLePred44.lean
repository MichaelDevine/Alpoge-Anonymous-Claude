module
public import Proofs.PolynomialRings.WittSubspaceNs874PairAbelianHeightsState
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AbelianHeightsStateNs r p γ K)

def IsCardLePred44 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev ArtinGaloisStruct198 : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def matrixDef_224 (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.ArtinGaloisStruct198 => Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def submoduleDef_2 (hX : X.MatrixLinearNs104 g) (deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).n + 1) → (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev artinGaloisDef_576 (hX : X.MatrixLinearNs104 g) : ArtinGaloisNs758 := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem sum_eq_zero_lem_206 (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem card_le_lem_506 (hX : X.MatrixLinearNs104 g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem card_le_lem_474 (hX : X.MatrixLinearNs104 g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem card_le_lem_268 (hX : X.MatrixLinearNs104 g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem artin_galois_prop_lem_166 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : AlgOfSize (G^[i] g) X.v x) : AlgOfSize (G^[j] g) X.v x :=
  AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 hij le_rfl) h

private theorem artin_galois_prop_lem_428 (hG : CoreArithmeticNs3170 G) (hX : X.MatrixLinearNs104 g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    AlgOfSize (G^[k] g) X.v (X.W i) :=
  artin_galois_prop_lem_166 hG (Nat.zero_le k) (hX.size i)

private theorem artin_galois_prop_lem_2628 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (G^[1] g) X.v (m : K) :=
  (hL.1 (artinGaloisDef_576 hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem artin_galois_prop_lem_1976 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) {x : K} (hx : x = 0 ∨ x = 1) :
    AlgOfSize (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using artin_galois_prop_lem_2628 hL hX 0 (by simp)
  · simpa using artin_galois_prop_lem_2628 hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem artin_galois_prop_lem_318 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) {k : ℕ} {x y : K}
    (hx : AlgOfSize (G^[k] g) X.v x) (hy : AlgOfSize (G^[k] g) X.v y) :
    AlgOfSize (G^[k + 1] g) X.v (x + y) ∧ AlgOfSize (G^[k + 1] g) X.v (x * y) ∧
      AlgOfSize (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (artinGaloisDef_576 hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem det_prop_of_matrix_card_lem_2 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, AlgOfSize (G^[k] g) X.v (M i j)) : AlgOfSize (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (artinGaloisDef_576 hX) _ ι).2 M (hc.trans (hG.core_arithmetic_le_lem_262 k g)) hM

private theorem artin_galois_prop_lem_2802 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, AlgOfSize (G^[k] g) X.v (w l)) (hx : QuotOfSize (G^[k] g) w x) :
    AlgOfSize (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (artinGaloisDef_576 hX) _ ι).1 w x hw hx

private theorem artin_galois_prop_lem_2244 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : AlgOfSize (G^[k] g) X.v x) : AlgOfSize (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.core_arithmetic_le_lem_262 k g
  have sumDef_588 : (artinGaloisDef_576 hX).ConvexMeasureNs1988 (G^[k] g) fun a => D ((artinGaloisDef_576 hX).y a) :=
    ⟨(card_le_lem_506 hX).trans hg, (card_le_lem_506 hX).trans hg,
      fun a => artin_galois_prop_lem_166 hG hk (artin_galois_prop_lem_1976 hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (artinGaloisDef_576 hX) _ D x sumDef_588 hx

private theorem abs_eq_zero_lem_150 (hX : X.MatrixLinearNs104 g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.polynomialRingsDef_44 t') = 0 ∨ X.D t (X.polynomialRingsDef_44 t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem artin_galois_eq_zero_lem_638 (hX : X.MatrixLinearNs104 g) {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem)
    (a c : X.U ⊕ X.T) : deriv_sum_eq_of_coeff_lem a (X.v c) = 0 ∨ deriv_sum_eq_of_coeff_lem a (X.v c) = 1 := by
  rcases a with j | t
  · rw [diff_deriv_eq_lem_12.1 j c]
    split_ifs <;> simp
  · rw [diff_deriv_eq_lem_12.2 t]
    exact abs_eq_zero_lem_150 hX t c

private theorem artin_galois_prop_lem_60 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (b l : Fin (r + 1)) :
    AlgOfSize (G^[2] g) X.v (X.artin_galois_eq_lem_56 b l) := by
  have hb : AlgOfSize (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (artin_galois_prop_lem_318 hL hX (artin_galois_prop_lem_428 hG hX 0 (.inr b)) (artin_galois_prop_lem_428 hG hX 0 (.inr b))).2.2
  rw [artin_galois_eq_lem_56, div_eq_mul_inv]
  exact (artin_galois_prop_lem_318 hL hX (artin_galois_prop_lem_428 hG hX 1 (.inr l)) hb).2.1

private theorem artin_galois_prop_lem_1542 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : AlgOfSize (G^[3] g) X.v (X.coreArithmeticDef_646 b ε l) := by
  have h1 : AlgOfSize (G^[2] g) X.v 1 :=
    artin_galois_prop_lem_166 hG (show 1 ≤ 2 by norm_num) (artin_galois_prop_lem_1976 hL hX (Or.inr rfl))
  unfold coreArithmeticDef_646
  split_ifs
  · exact (artin_galois_prop_lem_318 hL hX h1 (artin_galois_prop_lem_60 hG hL hX b l)).1
  · exact artin_galois_prop_lem_166 hG (show 2 ≤ 3 by norm_num) (artin_galois_prop_lem_60 hG hL hX b l)

private theorem artin_galois_prop_lem_2634 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    AlgOfSize (G^[3] g) X.v (X.matrixDef_10 b ε φ a) := by
  rcases a with j | t
  · exact artin_galois_prop_lem_428 hG hX 3 _
  · exact artin_galois_prop_lem_1542 hG hL hX b ε _

private theorem artin_galois_eq_lem_9994 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g)
    {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    AlgOfSize (G^[6] g) X.v (Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 b ε φ)) := by
  have h_step_hyp_1538 : ∀ a i, AlgOfSize (G^[5] g) X.v (deriv_sum_eq_of_coeff_lem a (X.matrixDef_10 b ε φ i) / X.matrixDef_10 b ε φ i) := by
    intro a i
    have hu := artin_galois_prop_lem_2634 hG hL hX b ε φ i
    have hd := artin_galois_prop_lem_2244 hG hL hX (deriv_sum_eq_of_coeff_lem a) (artin_galois_eq_zero_lem_638 hX diff_deriv_eq_lem_12 a) (show 1 ≤ 3 by norm_num) hu
    have hi := (artin_galois_prop_lem_318 hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (artin_galois_prop_lem_318 hL hX hd hi).2.1
  unfold Arithmetic2.V.abelianHeightsDef_608
  exact det_prop_of_matrix_card_lem_2 hG hL hX _ (card_le_lem_506 hX) fun a i => h_step_hyp_1538 a i

private theorem artin_galois_prop_lem_1266 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (i : Fin p) (t : X.T) :
    AlgOfSize (G^[3] g) X.v (X.convexMeasureDef_8 i t) := by
  have hD : ∀ l, AlgOfSize (G^[2] g) X.v (X.D t (X.polynomialRingsDef_44 l)) := fun l =>
    artin_galois_prop_lem_2244 hG hL hX (X.D t) (abs_eq_zero_lem_150 hX t) le_rfl (artin_galois_prop_lem_428 hG hX 1 (.inr l))
  refine artin_galois_prop_lem_2802 (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.polynomialRingsDef_44 l)) ?_ ?_
  · rintro (j | l)
    · exact artin_galois_prop_lem_428 hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, mvpoly_poly_eq_lem_34 _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Bounded2 (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (mvpoly_poly_inj_le_lem_8 _)
    refine (Bounded2.core_arithmetic_prop_lem_8 _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.log_le_lem_14 (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.core_arithmetic_le_lem_262 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.log_le_lem_14 (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [convexMeasureDef_8, aeval_rename, map_sum]

private theorem artin_galois_prop_lem_1164 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) (s : Option X.T) :
    AlgOfSize (G^[4] g) X.v (X.f s) :=
  det_prop_of_matrix_card_lem_2 hG hL hX _ (card_le_lem_474 hX) fun t t' => artin_galois_prop_lem_1266 hG hL hX _ _

private theorem artin_galois_prop_of_card_lem_52 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : AlgOfSize (G^[1] g) X.v (X.combinatorics_graph_eq_of_finrank_lem b) := by
  induction b using Fin.cases with
  | zero => exact artin_galois_prop_lem_1976 hL hX (Or.inr (by simp [ArtinGaloisNs2802.cardDef_42]))
  | succ b =>
    show AlgOfSize _ _ (ArtinGaloisNs2802.cardDef_42 X.W b.succ)
    rw [ArtinGaloisNs2802.cardDef_42, Fin.cons_succ]
    unfold ArtinGaloisNs2802.artinGaloisDef_62
    split_ifs
    · exact artin_galois_prop_lem_1976 hL hX (Or.inr rfl)
    · exact artin_galois_prop_lem_428 hG hX 1 _

private theorem artin_galois_prop_lem_178 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : AlgOfSize (G^[k] g) X.v x) : QuotOfSize (G^[k + 1] g) X.combinatorics_graph_eq_of_finrank_lem x := by
  have hlt : g < G^[1] g := hG.core_arithmetic_le_lem_36 g
  have h_eq_hyp_4966 : G^[1] g ≤ G^[k] g := hG.core_arithmetic_le_lem_2330 hk le_rfl
  have sumDef_588 : (artinGaloisDef_576 hX).ConvexMeasureNs1988 (G^[k] g) X.combinatorics_graph_eq_of_finrank_lem :=
    ⟨(card_le_lem_506 hX).trans (hG.core_arithmetic_le_lem_262 k g), by have := card_le_lem_268 hX; simp only [Fintype.card_fin]; omega,
      fun b => artin_galois_prop_lem_166 hG hk (artin_galois_prop_of_card_lem_52 hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.combinatorics_graph_eq_of_finrank_lem) = ⊤ :=
    (ArtinGaloisNs2802.card_eq_zero_lem_54 X.W).trans hX.sum_prod_eq_lem_94
  have hmem : x ∈ gen X.combinatorics_graph_eq_of_finrank_lem := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.combinatorics_graph_eq_of_finrank_lem)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (artinGaloisDef_576 hX) _ _ X.combinatorics_graph_eq_of_finrank_lem x sumDef_588 hx hmem

private theorem artin_galois_ne_zero_lem_532 (hX : X.MatrixLinearNs104 g) (a : X.U ⊕ X.T) : X.combinatorics_graph_eq_of_finrank_lem (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [sum_eq_zero_lem_206] at h0 ⊢
  simp [index, ArtinGaloisNs2802.cardDef_42, ArtinGaloisNs2802.artinGaloisDef_62, h0]

private theorem artin_galois_prop_lem_2616 {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : AlgOfSize m y x) : AlgOfSize m (y ∘ e.symm) x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem card_le_lem_300 (hG : CoreArithmeticNs3170 G) (hX : X.MatrixLinearNs104 g) : Fintype.card X.ArtinGaloisStruct198 ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.artin_galois_le_of_nat_deg_lem (i := 0) le_rfl le_rfl
  have deriv_coeff_nat_deg_le_lem_6 : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.core_arithmetic_le_lem_770 (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have mvpoly_poly_tot_deg_le_lem_206 : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.tensor_liouville_le_lem_8 htwo deriv_coeff_nat_deg_le_lem_6
  have norm_le_lem_480 : r + 1 ≤ G^[2] g := hr.trans (hG.core_arithmetic_le_lem_262 2 g)
  have hc : Fintype.card X.ArtinGaloisStruct198 = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [ArtinGaloisStruct198, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.tensor_liouville_le_lem_8 norm_le_lem_480 mvpoly_poly_tot_deg_le_lem_206

private theorem card_le_lem_18 {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have matrix_linear_eq_lem_12938 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have combinatoricsGraphDef_634 := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have core_arithmetic_le_lem_3474 := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 core_arithmetic_le_lem_3474
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hX : X.MatrixLinearNs104 g)
  {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem)
include hG hL hX diff_deriv_eq_lem_12

theorem artin_galois_le_lem_2134 : Field.FewOptimal (IsCardLePred44 G g) X.v (X.matrixDef_224 deriv_sum_eq_of_coeff_lem) := by
  have h_eq_hyp_5498 : ∀ {k}, k ≤ 40 → G^[k] g ≤ IsCardLePred44 G g := fun hk => hG.core_arithmetic_le_lem_2330 hk le_rfl
  refine And.intro ?_ fun x hx => AlgOfSize.mono (h_eq_hyp_5498 (show 6 ≤ 40 by norm_num)) ?_
  · have hF := card_le_lem_300 hG hX
    have hV := card_le_lem_268 hX
    have hT := card_le_lem_474 hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.core_arithmetic_le_lem_36 g; have := hG.core_arithmetic_le_lem_2330 (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.tensor_liouville_le_lem_8 h5 le_rfl
    have hc : (X.matrixDef_224 deriv_sum_eq_of_coeff_lem).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.ArtinGaloisStruct198 + Fintype.card (Option X.T) + 1 := card_le_lem_18 X.W (fun i => (X.W i)⁻¹)
      (fun β : X.ArtinGaloisStruct198 => Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (h_eq_hyp_5498 (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [matrixDef_224, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact artin_galois_prop_lem_428 hG hX 6 i
    · exact artin_galois_prop_lem_166 hG (show 1 ≤ 6 by norm_num)
        (artin_galois_prop_lem_318 hL hX (artin_galois_prop_lem_428 hG hX 0 i) (artin_galois_prop_lem_428 hG hX 0 i)).2.2
    · exact artin_galois_eq_lem_9994 hG hL hX diff_deriv_eq_lem_12 _ _ _
    · exact artin_galois_prop_lem_166 hG (show 4 ≤ 6 by norm_num) (artin_galois_prop_lem_1164 hG hL hX s)
    · exact artin_galois_prop_lem_166 hG (show 5 ≤ 6 by norm_num)
        (artin_galois_prop_lem_318 hL hX (artin_galois_prop_lem_1164 hG hL hX none) (artin_galois_prop_lem_1164 hG hL hX none)).2.2

theorem artin_galois_prop_lem_1056 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).n) : QuotOfSize (IsCardLePred44 G g) (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).x (X.IsWittSubspaceNePred2 hX deriv_sum_eq_of_coeff_lem b ε φ i) :=
  QuotOfSize.mono (hG.core_arithmetic_le_lem_2330 (show 4 ≤ 40 by norm_num) le_rfl)
    (artin_galois_prop_lem_178 hG hL hX (show 1 ≤ 3 by norm_num) (artin_galois_prop_lem_2634 hG hL hX b ε φ _))

theorem artin_galois_eq_lem_8160 : IsWittSubspaceLePred70 (IsCardLePred44 G g) (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem) (X.polynomialRingsDef_90 hX deriv_sum_eq_of_coeff_lem) := by
  have hx : (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).x ∘ X.polynomialRingsDef_90 hX deriv_sum_eq_of_coeff_lem = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => artin_galois_ne_zero_lem_532 hX _
  have h_step_hyp_30518 : G^[1] g ≤ IsCardLePred44 G g := hG.core_arithmetic_le_lem_2330 (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => mvpoly_poly_eq_lem_34 _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ IsCardLePred44 G g
    have := card_le_lem_268 hX
    have : g < G^[1] g := hG.core_arithmetic_le_lem_36 g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact artin_galois_prop_lem_2616 _ (AlgOfSize.mono h_step_hyp_30518 (artin_galois_prop_of_card_lem_52 hG hL hX b))

theorem artin_galois_prop_lem_1136 (i : Fin ((X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).n + 1)) :
    QuotOfSize (IsCardLePred44 G g) (X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem).x (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i / X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem 0) := by
  have h0 : X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem 0 = 1 := by simp [submoduleDef_2]
  rw [h0, div_one]
  refine QuotOfSize.mono (hG.core_arithmetic_le_lem_2330 (show 7 ≤ 40 by norm_num) le_rfl)
    (artin_galois_prop_lem_178 hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact artin_galois_prop_lem_166 hG (show 1 ≤ 6 by norm_num) (artin_galois_prop_lem_1976 hL hX (Or.inr h0))
  | succ i =>
    simp only [submoduleDef_2, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact artin_galois_prop_lem_428 hG hX 6 _
    · show AlgOfSize _ _ (X.f (some s) / X.f none)
      have hi := (artin_galois_prop_lem_318 hL hX (artin_galois_prop_lem_1164 hG hL hX none) (artin_galois_prop_lem_1164 hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (artin_galois_prop_lem_318 hL hX (artin_galois_prop_lem_166 hG (show 4 ≤ 5 by norm_num) (artin_galois_prop_lem_1164 hG hL hX (some s))) hi).2.1

theorem card_le_lem_140 : Fintype.card X.ArtinGaloisStruct198 ≤ IsCardLePred44 G g :=
  (card_le_lem_300 hG hX).trans (hG.core_arithmetic_le_lem_2330 (show 3 ≤ 40 by norm_num) le_rfl)

end Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
