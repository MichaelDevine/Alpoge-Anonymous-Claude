module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs464AbelianHeightsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.PolynomialRingsNs264

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

def frames (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Set (Fin P.n → P.K) :=
  {u | (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧ P.matrixDetDef_90 u ≠ 0}

private theorem inj_le_lem_14 (hP : IsWittSubspaceLePred70 g P T) : P.n ≤ g + 1 := by
  have hT : Function.Injective T := Function.Injective.of_comp hP.2.1.injective
  have h := Fintype.card_le_of_injective T hT
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem artin_galois_ne_zero_lem_336 {F : Type} [Field F] (z : CoreArithmeticNs62 P.K F) {a : P.K} (ha : a ∈ z.A)
    (hai : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 : z.val (1 : P.K) = 1 := by
    rw [AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z z.A.one_mem]
    exact map_one z.φ
  have hm := AbelianHeightsNs390.artin_galois_mem_lem_24 z ha hai
  rw [mul_inv_cancel₀ h, h1, h0, zero_mul] at hm
  exact one_ne_zero hm

theorem ncard_le_lem_64 (hG : CoreArithmeticNs3170 G) (hC : NcardAbsStruct10 G) (hP : IsWittSubspaceLePred70 g P T) :
    (frames g P T).Finite ∧ (frames g P T).ncard ≤ G (g + 1) ^ (g + 1) := by
  classical
  have hn := inj_le_lem_14 hP
  have h_abs_finite_hyp : {f : P.K | AlgOfSize (g + 1) (P.x ∘ T) f}.Finite ∧
      {f : P.K | AlgOfSize (g + 1) (P.x ∘ T) f}.ncard ≤ G (g + 1) :=
    hC (PolynomialRingsNs464.wittSubspaceDef_270 P T hP.2.1) (g + 1)
      (by change Fintype.card (Fin P.n) ≤ g + 1; rw [Fintype.card_fin]; exact hn)
  obtain ⟨hfin, hcard⟩ := h_abs_finite_hyp
  have hsub : frames g P T ⊆ (Fintype.piFinset fun _ : Fin P.n => hfin.toFinset : Set (Fin P.n → P.K)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact AbelianHeightsNs390.artin_galois_prop_lem_3028 (Nat.le_succ g) (hu.1 i)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htc : hfin.toFinset.card ≤ G (g + 1) := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hpos : 0 < G (g + 1) := lt_of_lt_of_le (by omega) (AbelianHeightsNs390.witt_subspace_le_lem_236 hG (g + 1))
  exact (Nat.pow_le_pow_left htc _).trans (Nat.pow_le_pow_right hpos hn)

theorem artin_galois_prop_lem_594 (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hP : IsWittSubspaceLePred70 g P T) {f : P.K}
    (hf : AlgOfSize g (P.x ∘ T) f) : QuotOfSize (G (g + 1)) P.x f := by
  have hn := inj_le_lem_14 hP
  have hM := hP.1
  refine hS.2.2.2.2.1 (PolynomialRingsNs464.wittSubspaceDef_270 P T hP.2.1) (g + 1) (Fin (P.M + 1)) P.x f
    ⟨?_, ?_, fun l => AbelianHeightsNs390.artin_galois_prop_lem_3028 (Nat.le_succ g) (hP.2.2.1 l)⟩
    (AbelianHeightsNs390.artin_galois_prop_lem_3028 (Nat.le_succ g) hf) ?_
  · change Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    omega
  · change f ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.adjoin_x]
    exact IntermediateField.mem_top

theorem artin_galois_ne_zero_lem_272 (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hP : IsWittSubspaceLePred70 g P T) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T)
    {u : Fin P.n → P.K} (hu : u ∈ frames g P T) {F : Type} [Field F] (z : CoreArithmeticNs62 P.K F)
    (hz : IsWittSubspaceMemPred14 (G^[7] (g + 1)) (P.x ∘ T) z) : (∀ i, z.val (u i) ≠ 0) ∧ z.val (P.matrixDetDef_90 u) ≠ 0 := by
  have hg : g ≤ G (g + 1) := by have := AbelianHeightsNs390.witt_subspace_le_lem_236 hG (g + 1); omega
  have hu' : ∀ l, QuotOfSize (G (g + 1)) P.x (u l) := fun l => artin_galois_prop_lem_594 hS hP (hu.1 l)
  have h_step_hyp_17138 := PolynomialRingsNs464.matrix_linear_prop_lem_124 hG hS (AbelianHeightsNs390.abelian_heights_prop_lem_648 hg hP) hD u hu'
  have witt_subspace_eq_zero_lem_174 : ∀ l, u l ≠ 0 := by
    intro l hl
    apply hu.2
    refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
    simp [hl]
  refine ⟨fun l => artin_galois_ne_zero_lem_336 z (hz _ (h_step_hyp_17138.2.2.1 l).1) (hz _ (h_step_hyp_17138.2.2.1 l).2) (witt_subspace_eq_zero_lem_174 l), ?_⟩
  have hj := h_step_hyp_17138.2.2.2.1 id id
  rw [Function.comp_id] at hj
  exact artin_galois_ne_zero_lem_336 z (hz _ hj.1) (hz _ hj.2.1) hu.2

end Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
