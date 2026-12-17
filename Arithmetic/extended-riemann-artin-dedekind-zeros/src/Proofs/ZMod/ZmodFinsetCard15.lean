module

public import Proofs.ZMod.ZmodLt
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureMatrixRingHom4

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544.Frame

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D] (L : AuxNs4832 S D)

theorem of_card_lem_17 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : AuxNs2909 Z' := by
  choose g hg using aux_sym_5944.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact AuxNs2796.aux_lem_29502 aux_sym_5944 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem aux_eq_lem_5401 {i : ℕ} (hi : i < S.r) (ω : aux_sym_1797) (c : D) : L.aux_sym_7132 (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold AuxNs4832.aux_sym_7132
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem aux_eq_lem_13370 {ω ω' : aux_sym_1797} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.aux_sym_7132 j ω = L.aux_sym_7132 j ω' := by
  funext c
  simp only [AuxNs4832.aux_sym_7132, hV, hA]

theorem aux_eq_lem_15503 {ω ω' : aux_sym_1797} (h_step_51372 : L.aux_sym_1535 ω = L.aux_sym_1535 ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [AuxNs4832.T, h_step_51372]
  | succ j ih => funext c; simp only [AuxNs4832.T, ih, aux_eq_lem_13370 L hV hA j]

theorem zmod_eq_lem_191 {i : ℕ} {ω ω' : aux_sym_1797} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.aux_sym_7132 i ω c : ℤ) : ZMod (S.N i)) = ((L.aux_sym_7132 i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [AuxNs4832.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem eq_of_zmod_lem_42 {i : ℕ} (hi : i < S.r) {ω ω' : aux_sym_1797}
    (h : ∀ c, ((L.aux_sym_7132 (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.aux_sym_7132 (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [aux_eq_lem_5401 L hi, aux_eq_lem_5401 L hi] at e
  simpa using e

theorem zmod_eq_lem_81 (ω : aux_sym_1797) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.aux_sym_1535 ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [AuxNs4832.X, AuxNs4832.aux_sym_7132, AuxNs4832.T, aux_sym_6061]

theorem aux_lt_lem_1309 (ω : aux_sym_1797) (c : D) : S.Ω * (L.V ω c).val + (L.aux_sym_1535 ω c).val < S.N 0 := by
  rw [AuxNs362.aux_sym_4848]
  have h1 : (L.V ω c).val + 1 ≤ S.aux_sym_2654 := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.aux_sym_1535 ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem aux_eq_lem_8106 {ω ω' : aux_sym_1797} (h0 : L.X 0 ω = L.X 0 ω') : L.aux_sym_1535 ω = L.aux_sym_1535 ω' ∧ L.V ω = L.V ω' := by
  have h_step_54887 : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.aux_sym_1535 ω c).val = S.Ω * (L.V ω' c).val + (L.aux_sym_1535 ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [zmod_eq_lem_81, zmod_eq_lem_81] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (aux_lt_lem_1309 L ω c),
      Nat.mod_eq_of_lt (aux_lt_lem_1309 L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div h_step_54887, Nat.mul_add_div h_step_54887, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem aux_eq_lem_15630 {ω ω' : aux_sym_1797} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.aux_sym_1535 ω = L.aux_sym_1535 ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨h_step_51372, hV⟩ := aux_eq_lem_8106 L (hX 0 (Nat.zero_le _))
  have h_step_4202 : ∀ i, i ≤ S.r → L.aux_sym_7132 i ω = L.aux_sym_7132 i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [AuxNs4832.aux_sym_7132, hV], funext fun c => by simp [AuxNs4832.T, h_step_51372]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [AuxNs4832.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have h_step_51209 := eq_of_zmod_lem_42 L (by omega : i < S.r) (zmod_eq_lem_191 L (hX (i + 1) hi) ht')
      rw [aux_eq_lem_5401 L (by omega), aux_eq_lem_5401 L (by omega), h_step_51209]
  refine ⟨h_step_51372, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact eq_of_zmod_lem_42 L hi (zmod_eq_lem_191 L (hX (i + 1) (by omega)) (h_step_4202 (i + 1) (by omega)).2)

theorem aux_lem_18355 (j : ℕ) (hj : j ≤ S.r) :
    AuxNs2909 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (aux_sym_8728 D S.Ω × aux_sym_8728 D S.aux_sym_2654 × ((k : Fin S.r) → aux_sym_8728 D (S.N (k + 1))) ×
      (Fin S.r → aux_sym_8728 D S.aux_sym_3030)) = Fintype.card (((i : Fin j) → aux_sym_8728 D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → aux_sym_8728 D (S.N (j + i))) × (Fin S.r → aux_sym_8728 D S.aux_sym_3030)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have aux_sym_7858 : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have aux_sym_755 := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have aux_sym_6595 := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at aux_sym_755
    rw [e1, e2, aux_sym_7858, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← aux_sym_755, aux_sym_6595, AuxNs362.aux_sym_4848,
      mul_pow]
    ring
  refine of_card_lem_17 L.aux_sym_4795 (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h_step_51372, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [AuxNs4832.X, aux_eq_lem_13370 L hV hA, aux_eq_lem_15503 L h_step_51372 hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [AuxNs4832.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have h_step_30432 : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have aux_sym_8976 : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using h_step_30432 j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [AuxNs4832.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact h_step_30432 i hji hi
      · have e := aux_sym_8976 (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨h_step_51372, hV, hA⟩ := aux_eq_lem_15630 L hX
    exact ⟨h_step_51372, hV, hA, hU⟩

end aux_sym_10207.aux_sym_141.AuxNs5544.Frame
