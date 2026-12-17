module
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixZmod23
public import Proofs.Measure.MeasurableMeasureLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_29351 {r n : ℕ} : auxDef_3059 n (0 : aux_decl_584 r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem prime_of_zmod_lem {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → aux_decl_584 r) (ha : ∀ φ, auxDef_3059 n (a φ)) (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 E) (v : AuxNs269) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    aux_sym_2804 ((w.core P).aux_decl_62 (aux_sym_86.aux_sym_8110 (w := w) P n a E v)) ^ 2 = ∑ φ, primeSumDef (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with h_step_28647
  have h_step_7328 : AuxNs2909 fun o φ => Z φ o := by
    have := aux_sym_1069.aux_lem_17925 hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨h_step_18853, h_step_12450⟩ := aux_iff_lem_1763.1 h_step_7328
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : aux_decl_584 r, auxDef_3059 n b ∧ y = zmodDef_159 S n b (Z φ) v}
  have h0 : ∀ φ, zmodDef_159 S n (0 : aux_decl_584 r) (Z φ) v = 0 := by
    intro φ
    have h := eq_of_nnreal_lem_439 S (aux_lem_29351 (r := r) (n := n)) (0 : ℝ≥0) (h_step_18853 φ) v
    have h' : ((0 : ℝ≥0) • (0 : aux_decl_584 r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, AuxNs5943 (K φ) := by
    intro φ
    refine ⟨⟨0, aux_lem_29351, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => aux_sym_9833.AuxNs3554.of_nnreal_lem_271 (hb i) c, (eq_of_nnreal_lem_439 S hb c (h_step_18853 φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => aux_sym_9833.AuxNs786.of_nnreal_lem_191 (hb i) (hb' i), (aux_eq_lem_12746 S hb hb' (h_step_18853 φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, AuxNs3846 y ∧ aux_sym_34 (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨aux_lem_11483 S hb (h_step_18853 φ) v, aux_lem_4526 S hb (h_step_18853 φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := AuxNs325.aux_lem_29309 (Loc.aux_decl_151 h_step_12450.1)
  have h_step_46827 : aux_sym_34 (fun _ : aux_sym_1797 => ()) (0 : (w.core P).W'.M.F) := fun g _ => aux_sym_9332 g
  obtain ⟨-, hd, -, -⟩ := dist_finset_eq_lem_9 (W := (w.core P).W') h_step_12450 hind hK hN
    (x := fun φ => zmodDef_159 S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) h_step_46827 h_step_46827
  have aux_sym_989 : (aux_sym_4518 Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold aux_sym_4518
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, aux_sym_4274]
  simp only [aux_sym_4274, aux_sym_989, dist_self] at hd
  have hT : aux_sym_86.aux_sym_8110 (w := w) P n a E v = aux_sym_4518 Finset.univ fun φ => zmodDef_159 S n (a φ) (Z φ) v := by
    unfold aux_sym_86.aux_sym_8110
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← aux_sym_2604, ((w.core P).aux_eq_lem_14581 _ _).1, aux_sym_2604, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change aux_sym_2804 _ ^ 2 = _
  rw [← aux_sym_2604]
  exact aux_eq_lem_2989 S (ha φ) (ha φ) (h_step_18853 φ) v

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795
