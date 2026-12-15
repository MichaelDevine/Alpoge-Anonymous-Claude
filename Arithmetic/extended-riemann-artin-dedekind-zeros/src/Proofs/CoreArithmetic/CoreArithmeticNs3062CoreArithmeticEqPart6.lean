module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {R X MatrixLinearNs2282 V : Type} [Fintype X] [Fintype MatrixLinearNs2282] [Fintype V] {J γ : ℕ}

lemma core_arithmetic_eq_lem_14040 {S : MatrixLinearNs2282 → Prop} {n : ℕ} (h : combinatoricsGraphDef_36 S ≤ n) (j : MatrixLinearNs2282) :
    S j ↔ ∃ s : Fin n, core_arithmetic_eq_lem_62 S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (abs_lt_lem_484 hj).trans_le h⟩, core_arithmetic_iff_lem_410.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (core_arithmetic_iff_lem_410.1 e).1⟩

lemma core_arithmetic_eq_lem_6626 {S : MatrixLinearNs2282 → Prop} {i i' : ℕ} {j : MatrixLinearNs2282} (h : core_arithmetic_eq_lem_62 S i = some j)
    (h' : core_arithmetic_eq_lem_62 S i' = some j) : i = i' := by
  exact (core_arithmetic_iff_lem_410.1 h).2.symm.trans (core_arithmetic_iff_lem_410.1 h').2

def ArtinGaloisNs1154 (γ : ℕ) (ac : Bool → MatrixLinearNs2282 → Prop) (j : ℕ) : Prop := ∀ b, combinatoricsGraphDef_36 (ac b) ≤ 2 ^ j * cond b 1 γ
def ArtinGaloisNs950 (γ : ℕ) (ac : X → Bool → MatrixLinearNs2282 → Prop) (j : ℕ) (v : X) : Prop :=
  ArtinGaloisNs1154 γ (ac v) j ∧ (j = 0 ∨ ¬ ArtinGaloisNs1154 γ (ac v) (j - 1))
def coreArithmeticDef_680 (γ : ℕ) (ac : X → Bool → MatrixLinearNs2282 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := core_arithmetic_eq_lem_62 (ArtinGaloisNs950 γ ac p.1) (Fintype.equivFin _ p.2)

lemma ArtinGaloisNs1154.mono {ac : Bool → MatrixLinearNs2282 → Prop} {i j : ℕ} (H : ArtinGaloisNs1154 γ ac i) (h : i ≤ j) : ArtinGaloisNs1154 γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → MatrixLinearNs2282 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma ArtinGaloisNs950.convex_measure_mem_lem_14 {i j : ℕ} {v : X} (hi : ArtinGaloisNs950 γ ac i v) (hj : ArtinGaloisNs950 γ ac j v) : i = j := by
  by_contra coeff_ne_zero_of_val_lem
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma core_arithmetic_eq_lem_16506 (hγ : 1 ≤ γ) (h1 : card MatrixLinearNs2282 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), ArtinGaloisNs950 γ ac j v := by
  have matrix_eq_zero_lem_168 : ArtinGaloisNs1154 γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, matrix_eq_zero_lem_168⟩, Nat.lt_succ_of_le (Nat.find_min' _ matrix_eq_zero_lem_168)⟩, Nat.find_spec ⟨J, matrix_eq_zero_lem_168⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, matrix_eq_zero_lem_168⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma ArtinGaloisNs950.exp_eventually_lem_18 {j : ℕ} {v : X} (h : ArtinGaloisNs950 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + combinatoricsGraphDef_36 (ac v true)) + combinatoricsGraphDef_36 (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [ArtinGaloisNs1154, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma sum_le_lem_276 (j : ℕ) :
    combinatoricsGraphDef_36 (ArtinGaloisNs950 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + combinatoricsGraphDef_36 (ac v true)) + combinatoricsGraphDef_36 (ac v false)) := by
  unfold combinatoricsGraphDef_36
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v core_arithmetic_eq_lem_15176 => ArtinGaloisNs950.exp_eventually_lem_18 (by simpa using core_arithmetic_eq_lem_15176)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma core_arithmetic_le_lem_5600 {p : Σ j, Pl j} {v : X} (h : coreArithmeticDef_680 γ ac Pl p = some v) (b : Bool) :
    combinatoricsGraphDef_36 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (core_arithmetic_iff_lem_410.1 h).1.1 b

lemma core_arithmetic_exists_of_sum_lem (hγ : 1 ≤ γ) (h1 : card MatrixLinearNs2282 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + combinatoricsGraphDef_36 (ac v true)) + combinatoricsGraphDef_36 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, coreArithmeticDef_680 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_16506 (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((sum_le_lem_276 j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (abs_lt_lem_484 hj).trans_le hc⟩⟩, core_arithmetic_iff_lem_410.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (ArtinGaloisNs950.convex_measure_mem_lem_14 (core_arithmetic_iff_lem_410.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (core_arithmetic_iff_lem_410.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma core_arithmetic_prop_lem_1876 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → MatrixLinearNs2282 → Prop)
    (polynomial_rings_eq_lem_1228 : (R → F) → X → MatrixLinearNs2282 → V → F)
    (ha : ∀ v b j, CoreArithmeticNs2252 q fun κ (_ : Unit) => propIndicator (ac κ v b j))
    (core_arithmetic_eq_lem_15176 : ∀ v j k, CoreArithmeticNs2252 q fun κ (_ : Unit) => polynomial_rings_eq_lem_1228 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card MatrixLinearNs2282 ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (core_arithmetic_eq_lem_23628 : card V ≤ q) (h7 : σ ≤ q) (h_dvd_hyp_98 : 10 ^ 5 ≤ q)
    (h_eq_hyp_32 : 2 * N ≤ 2 ^ σ) (h_step_hyp_48100 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    CoreArithmeticNs2252 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (coreArithmeticDef_680 γ (ac κ) Pl y.1).elim 0 fun v =>
        (core_arithmetic_eq_lem_62 (ac κ v y.2.1) y.2.2.1).elim 0 (polynomial_rings_eq_lem_1228 κ v) y.2.2.2 := by
  have h_eq_hyp_8048 : 100000 ≤ q := by simpa using h_dvd_hyp_98
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have matrix_eq_zero_lem_168 : J < 2 ^ J := Nat.lt_two_pow_self
  have absDef_164 : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (core_arithmetic_eq_lem_192 h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have CoreArithmeticNs3954 := CoreArithmeticNs2252.core_arithmetic_prop_lem_58 (s := q) (g := fun κ (t : X × MatrixLinearNs2282 × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => propIndicator (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (polynomial_rings_eq_lem_1228 κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => core_arithmetic_eq_lem_15176 v j k
  have ArtinGaloisNs2546 := CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => propIndicator ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have CoreArithmeticNs2394 := CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((CoreArithmeticNs3954.comp (CoreArithmeticNs2252.coreArithmeticDef_34 fun vb : X × Bool => CoreArithmeticNs2252.convexMeasureDef_48 (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    ArtinGaloisNs2546).comp (CoreArithmeticNs2252.coreArithmeticDef_34 fun j : Fin (J + 1) => CoreArithmeticNs2252.convexMeasureDef_48 (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    CoreArithmeticNs2394).le ?_ ?_
  · have h_le_hyp_14648 : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have h_le_hyp_15188 : card MatrixLinearNs2282 ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := core_arithmetic_le_lem_4460 (by omega)
    have core_arithmetic_exists_lem_182 : 2 ≤ q ^ 1 := core_arithmetic_le_lem_4460 (by omega)
    have h_le_hyp_976 : g + 1 ≤ q ^ 1 := core_arithmetic_le_lem_4460 h5
    have matrix_eq_lem_1980 : J + 1 ≤ q ^ 1 := core_arithmetic_le_lem_4460 h_le_hyp_14648
    have polynomial_rings_eq_lem_2634 : 100000 ≤ q ^ 1 := core_arithmetic_le_lem_4460 h_eq_hyp_8048
    have h_eq_hyp_6930 := core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4460 core_arithmetic_eq_lem_23628) one
    have convexMeasureDef_518 := core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4460 h7) one
    have h_eq_hyp_4468 := abs_eq_lem_82 core_arithmetic_exists_lem_182 (abs_eq_lem_82 h_le_hyp_976 (core_arithmetic_le_lem_4460 core_arithmetic_eq_lem_23628))
    have h_eq_hyp_4254 := abs_eq_lem_82 (core_arithmetic_le_lem_4460 h_le_hyp_15188) (core_arithmetic_le_lem_4540 core_arithmetic_exists_lem_182 h_eq_hyp_6930)
    have nN : N ≤ N * q ^ 0 := core_arithmetic_le_lem_4282 le_rfl
    have prop_fld_2348 : card X ≤ N * q ^ 0 := core_arithmetic_le_lem_4282 h4
    have h_eq_hyp_3572 := core_arithmetic_le_lem_2992 prop_fld_2348 core_arithmetic_exists_lem_182
    have WittSubspaceNs1172 := core_arithmetic_le_lem_2992 prop_fld_2348 matrix_eq_lem_1980
    have SchemesCurvesNs650 := core_arithmetic_le_lem_2992 h_eq_hyp_3572 (abs_eq_lem_82 h_le_hyp_976 h_eq_hyp_6930)
    exact abs_le_lem_42 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_2992 nN h_eq_hyp_4468) matrix_eq_lem_1980) (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_1562 WittSubspaceNs1172 SchemesCurvesNs650) (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_1562 SchemesCurvesNs650 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_2992 prop_fld_2348 h_eq_hyp_4254)
      (core_arithmetic_le_lem_1562 (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_2992 prop_fld_2348 h_eq_hyp_4254) (core_arithmetic_le_lem_4460 le_rfl)) (core_arithmetic_le_lem_2992 h_eq_hyp_3572 (abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 polynomial_rings_eq_lem_2634 (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4460 h_le_hyp_15188) h_le_hyp_976))
      (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4540 h_eq_hyp_6930 (core_arithmetic_le_lem_4460 h7)) one)) (core_arithmetic_le_lem_6130 2 convexMeasureDef_518))))) (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_1562 WittSubspaceNs1172 SchemesCurvesNs650) (core_arithmetic_le_lem_4460 (by omega)))))
      (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_4974 (core_arithmetic_le_lem_1562 prop_fld_2348 nN) polynomial_rings_eq_lem_2634) (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4540 h_eq_hyp_4468 (core_arithmetic_le_lem_4460 h7)) one)) (core_arithmetic_le_lem_6130 2 convexMeasureDef_518)) matrix_eq_lem_1980)))
      (core_arithmetic_le_lem_2992 (core_arithmetic_le_lem_2992 hs h_eq_hyp_4468) (core_arithmetic_le_lem_4460 (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [coreArithmeticDef_680, core_arithmetic_eq_lem_6212, core_arithmetic_eq_lem_3558, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, core_arithmetic_iff_lem_598, absDef_164 _ hj.1, absDef_164 _ hj.2,
    cond_true, cond_false]
  rfl
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
