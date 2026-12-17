import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldPolyIdealEq2
set_option autoImplicit false

namespace AuxNs6005.Val
open aux_sym_10583 AuxNs3482 AuxNs5267 AuxNs5267.AuxNs2529
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_lem_4494 (n g : ℕ) : aux_sym_2926 (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (aux_lem_30024 _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 _ _)
    have a1 : Le 4 (T 0 g) (aux_decl_242 g) := .add (.mul (.pow x x) x) .aux_sym_373
    have a2 : Le 18 (T 0 g) (aux_sym_6544 (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .aux_sym_373
    have a3 : Le 21 (T 0 g) (aux_sym_1186 (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .aux_sym_373
    have a : aux_sym_6682 (T 8) g ≤ T 28 g := aux_decl_769 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .aux_decl_256 ((ih _).trans (aux_le_lem_10082 a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .aux_decl_256 (a.trans (aux_le_lem_5015 (by omega) le_rfl))
    exact aux_decl_769 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem aux_iff_lem_683 {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : aux_sym_7833 k g y a ↔ aux_sym_3344 k g y a := .rfl
theorem aux_lem_18132 (alg : auxDef_9491) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : aux_sym_1701 k L (T 8) := by
  refine ⟨aux_le_lem_4708 8, fun τ κ _ _ g y u P i l o a d => aux_iff_lem_683.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => aux_iff_lem_683.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem aux_sym_373 {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨aux_decl_769 3 (31 * n) (.mul (.aux_decl_256 (l.trans b)) (.pow (.aux_decl_256 b) (.aux_decl_256 (h.trans (aux_le_lem_4708 _ g))))) (by omega), b.trans (aux_le_lem_5015 (by omega) le_rfl)⟩
attribute [local irreducible] T aux_sym_2926
theorem aux_decl_367 (alg : auxDef_9491) (aux_sym_8547 : auxDef_3254) : AuxNs6005.aux_sym_672 := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have aux_sym_6568 : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_5818 (aux_lem_18132 alg k L) (n + 1) y g A c.tb.1 aux_sym_6568 fun a m => f.2.2 ⟨a, m⟩
  choose U u1 aux_sym_8753 aux_sym_10939 using fun z : Z => aux_sym_8547 k L n D y c _ z.1 (aux_sym_619 z.1 z.2)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_373 (aux_lem_4494 (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le aux_sym_7014)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans aux_sym_8407, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(aux_sym_8753 z u m).1, fun i => ((aux_sym_8753 z u m).2 i).trans aux_sym_6691⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_2634 O
  obtain ⟨u, m', q⟩ := aux_sym_10939 ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s aux_sym_6612 ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := aux_sym_8147 k L n D y c γ r l s aux_sym_6612 reg (W.comap φ) (fun c => (congrArg (· ∈ W) (aux_sym_3055 c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (aux_decl_411 W φ p q).1 ((aux_sym_85 _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [aux_sym_2416 a a1, map_one φ, ← map_one e, ← aux_decl_411, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, aux_decl_411, aux_sym_2416 _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((aux_decl_411 W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, aux_sym_2416 γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using aux_sym_9490 j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (aux_sym_8753 _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end AuxNs6005.Val
