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

lemma core_arithmetic_eq_lem_14040 {S : MatrixLinearNs2282 → Prop} {n : ℕ} (h : combinatoricsGraphDef_36 S ≤ n) (j : MatrixLinearNs2282) : S j ↔ ∃ s : Fin n, core_arithmetic_eq_lem_62 S s = some j :=
  ⟨fun a => ⟨⟨_, (abs_lt_lem_484 a).trans_le h⟩, core_arithmetic_iff_lem_410.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (core_arithmetic_iff_lem_410.1 a).1⟩

lemma core_arithmetic_eq_lem_6626 {S : MatrixLinearNs2282 → Prop} {i i' : ℕ} {j : MatrixLinearNs2282} (h : core_arithmetic_eq_lem_62 S i = some j) (h' : core_arithmetic_eq_lem_62 S i' = some j) : i = i' :=
  (core_arithmetic_iff_lem_410.1 h).2.symm.trans (core_arithmetic_iff_lem_410.1 h').2

def ArtinGaloisNs1154 (γ : ℕ) (ac : Bool → MatrixLinearNs2282 → Prop) (j : ℕ) : Prop := ∀ b, combinatoricsGraphDef_36 (ac b) ≤ 2 ^ j * cond b 1 γ
def ArtinGaloisNs950 (γ : ℕ) (ac : X → Bool → MatrixLinearNs2282 → Prop) (j : ℕ) (v : X) : Prop :=
  ArtinGaloisNs1154 γ (ac v) j ∧ (j = 0 ∨ ¬ ArtinGaloisNs1154 γ (ac v) (j - 1))
def coreArithmeticDef_680 (γ : ℕ) (ac : X → Bool → MatrixLinearNs2282 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := core_arithmetic_eq_lem_62 (ArtinGaloisNs950 γ ac p.1) (Fintype.equivFin _ p.2)

lemma ArtinGaloisNs1154.mono {ac : Bool → MatrixLinearNs2282 → Prop} {i j : ℕ} (H : ArtinGaloisNs1154 γ ac i) (h : i ≤ j) : ArtinGaloisNs1154 γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (core_arithmetic_eq_lem_192 h))

variable {ac : X → Bool → MatrixLinearNs2282 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma ArtinGaloisNs950.convex_measure_mem_lem_14 {i j : ℕ} {v : X} (hi : ArtinGaloisNs950 γ ac i v) (hj : ArtinGaloisNs950 γ ac j v) : i = j := by
  have k : ∀ i j, ArtinGaloisNs950 γ ac i v → ArtinGaloisNs950 γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma core_arithmetic_eq_lem_16506 (hγ : 1 ≤ γ) (h1 : card MatrixLinearNs2282 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), ArtinGaloisNs950 γ ac j v := by
  have e : ArtinGaloisNs1154 γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma ArtinGaloisNs950.exp_eventually_lem_18 {j : ℕ} {v : X} (h : ArtinGaloisNs950 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + combinatoricsGraphDef_36 (ac v true)) + combinatoricsGraphDef_36 (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * combinatoricsGraphDef_36 (ac v true))]

lemma sum_le_lem_276 (j : ℕ) :
    combinatoricsGraphDef_36 (ArtinGaloisNs950 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + combinatoricsGraphDef_36 (ac v true)) + combinatoricsGraphDef_36 (ac v false)) := by
  rw [combinatoricsGraphDef_36, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.exp_eventually_lem_18
  · simp

lemma core_arithmetic_le_lem_5600 {p : Σ j, Pl j} {v : X} (h : coreArithmeticDef_680 γ ac Pl p = some v) (b : Bool) :
    combinatoricsGraphDef_36 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (core_arithmetic_iff_lem_410.1 h).1.1 b

lemma core_arithmetic_exists_of_sum_lem (hγ : 1 ≤ γ) (h1 : card MatrixLinearNs2282 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + combinatoricsGraphDef_36 (ac v true)) + combinatoricsGraphDef_36 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, coreArithmeticDef_680 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_16506 (ac := ac) hγ h1 v
  have hcap : combinatoricsGraphDef_36 (ArtinGaloisNs950 γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((sum_le_lem_276 j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (abs_lt_lem_484 hj).trans_le hcap⟩⟩, core_arithmetic_iff_lem_410.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := core_arithmetic_iff_lem_410.1 h
  obtain rfl : i = j := Fin.ext (hi.convex_measure_mem_lem_14 hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma core_arithmetic_prop_lem_1876 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → MatrixLinearNs2282 → Prop) (polynomial_rings_eq_lem_1228 : (R → F) → X → MatrixLinearNs2282 → V → F)
    (ha : ∀ v b j, CoreArithmeticNs2252 q fun κ (_ : Unit) => propIndicator (ac κ v b j)) (core_arithmetic_eq_lem_15176 : ∀ v j k, CoreArithmeticNs2252 q fun κ (_ : Unit) => polynomial_rings_eq_lem_1228 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card MatrixLinearNs2282 ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (core_arithmetic_eq_lem_23628 : card V ≤ q) (h7 : σ ≤ q) (h_dvd_hyp_98 : 10 ^ 5 ≤ q)
    (h_eq_hyp_32 : 2 * N ≤ 2 ^ σ) (h_step_hyp_48100 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    CoreArithmeticNs2252 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (coreArithmeticDef_680 γ (ac κ) Pl y.1).elim 0 fun v => (core_arithmetic_eq_lem_62 (ac κ v y.2.1) y.2.2.1).elim 0 (polynomial_rings_eq_lem_1228 κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (core_arithmetic_eq_lem_192 hj) (by cases b <;> simp [hγ]))
  have matrix_eq_zero_lem_168 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := CoreArithmeticNs2252.core_arithmetic_prop_lem_58 (s := q) (g := fun κ (y : X × MatrixLinearNs2282 × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => propIndicator (ac κ y.1 b y.2.1)) fun o => o.elim 1 (polynomial_rings_eq_lem_1228 κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, core_arithmetic_eq_lem_15176 ..])
  have g2 := g1.comp (CoreArithmeticNs2252.coreArithmeticDef_34 fun y : X × Bool => CoreArithmeticNs2252.convexMeasureDef_48 (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have coreArithmeticDef_2204 := g2.comp (CoreArithmeticNs2252.core_arithmetic_prop_lem_58 (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => propIndicator ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => propIndicator ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have artin_galois_eq_lem_10278 := coreArithmeticDef_2204.comp (CoreArithmeticNs2252.coreArithmeticDef_34 fun j : Fin (J + 1) => CoreArithmeticNs2252.convexMeasureDef_48 (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have artin_galois_eq_lem_1364 := artin_galois_eq_lem_10278.comp (CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => CoreArithmeticNs2252.core_arithmetic_eq_lem_1902
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine artin_galois_eq_lem_1364.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card MatrixLinearNs2282 ≤ q := by omega
    clear g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((core_arithmetic_eq_lem_62 (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (polynomial_rings_eq_lem_1228 κ v j)) none = 0) =
      (combinatoricsGraphDef_36 (ac κ v b) ≤ i) := fun v b i => by rw [← core_arithmetic_iff_lem_598]; cases core_arithmetic_eq_lem_62 (ac κ v b) i <;> simp
  simp only [core_arithmetic_eq_lem_6212, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_3558, e, Fin.val_castLE]
  change (core_arithmetic_eq_lem_62 (ArtinGaloisNs950 γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (core_arithmetic_eq_lem_62 (ArtinGaloisNs950 γ (ac κ) _) _) _ _ _
  cases core_arithmetic_eq_lem_62 (ArtinGaloisNs950 γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases core_arithmetic_eq_lem_62 (ac κ _ _) _ <;> rfl

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
