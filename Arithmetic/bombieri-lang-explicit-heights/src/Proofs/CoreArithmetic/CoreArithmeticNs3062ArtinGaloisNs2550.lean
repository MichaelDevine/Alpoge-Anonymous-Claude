module

public import Proofs.CoreArithmetic.CoreArithmeticNs3062CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3062CoreArithmeticEqPart3

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1)) (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F)
variable {X Λ C T coreArithmeticDef_770 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype coreArithmeticDef_770] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494)

abbrev ArtinGaloisNs2550 (coreArithmeticDef_770 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := coreArithmeticDef_770 × Fin (2 ^ (M - j))
def IsCoreArithmeticEqPred1092 (v : X) : Bool → C ⊕ Λ → Prop := arithmeticAction (st v) (op v)
def coreArithmeticDef_984 (j : coreArithmeticDef_770) (p : coreArithmeticDef_1902 J M) : Option X := coreArithmeticDef_680 γ (IsCoreArithmeticEqPred1092 st op) (ArtinGaloisNs2550 coreArithmeticDef_770 J M) ⟨p.1, j, p.2⟩
def coreArithmeticDef_1426 (j : coreArithmeticDef_770) (s : coreArithmeticDef_816 J M) : Option T :=
  (coreArithmeticDef_984 γ st op j s.1).bind fun v => (core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s.2).bind (integrable_norm_eq_of_cont_compact_lem (st v))
def coreArithmeticDef_742 (cl : Option Λ ↪ (Fin J → F)) (j : coreArithmeticDef_770) (y : ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1)) : F :=
  (coreArithmeticDef_984 γ st op j y.1).elim 0 fun v => (core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v y.2.1) y.2.2.1).elim 0 (coreArithmeticDef_1980 e cd (st v) (op v) cl) y.2.2.2
def IsCoreArithmeticExistsPred488 (coreArithmeticDef_770 : Type) [Fintype coreArithmeticDef_770] (J M : ℕ) : Prop := ∀ v, ∃! p : coreArithmeticDef_770 × coreArithmeticDef_1902 J M, coreArithmeticDef_984 γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_sum_le_lem_36 (h : J ≤ M) (j : Fin (J + 1)) : card (ArtinGaloisNs2550 coreArithmeticDef_770 J M j) * 2 ^ j.1 = card coreArithmeticDef_770 * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma core_arithmetic_prop_of_sum_lem_76 (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true)) + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false)) ≤ card coreArithmeticDef_770 * (2 ^ M * γ)) :
    IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := core_arithmetic_exists_of_sum_lem (Pl := ArtinGaloisNs2550 coreArithmeticDef_770 J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_sum_le_lem_36 hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma core_arithmetic_le_lem_4296 {j : coreArithmeticDef_770} {p : coreArithmeticDef_1902 J M} {v : X} (h : coreArithmeticDef_984 γ st op j p = some v) (b : Bool) :
    combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := core_arithmetic_le_lem_5600 h b

lemma core_arithmetic_iff_lem_98 {j : coreArithmeticDef_770} {s : coreArithmeticDef_816 J M} {t : T} : coreArithmeticDef_1426 γ st op j s = some t ↔ ∃ v i, coreArithmeticDef_984 γ st op j s.1 = some v ∧
    core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [coreArithmeticDef_1426, Option.bind_eq_some_iff, integrable_norm_eq_of_cont_compact_lem, Option.join_eq_some_iff]

lemma core_arithmetic_eq_lem_10678 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {s s' : coreArithmeticDef_770 × coreArithmeticDef_816 J M} {v : X} {i : C ⊕ Λ}
    (c : coreArithmeticDef_984 γ st op s.1 s.2.1 = some v) (d : core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s.2.2 = some i)
    (c' : coreArithmeticDef_984 γ st op s'.1 s'.2.1 = some v) (d' : core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (core_arithmetic_eq_lem_6626 d d')]

lemma core_arithmetic_iff_lem_984 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) (t : T) :
    (∃ (j : coreArithmeticDef_770) (s : coreArithmeticDef_816 J M), coreArithmeticDef_1426 γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := core_arithmetic_iff_lem_98.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (core_arithmetic_eq_lem_14040 (core_arithmetic_le_lem_4296 hp true) (.inr i)).1 (by simp [IsCoreArithmeticEqPred1092, arithmeticAction, integrable_norm_eq_of_cont_compact_lem, hi])
  exact ⟨j, ⟨p, s⟩, core_arithmetic_iff_lem_98.2 ⟨v, i, hp, hs, hi⟩⟩

lemma core_arithmetic_iff_lem_112 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) (t : T) :
    (∀ (j : coreArithmeticDef_770) (s : coreArithmeticDef_816 J M), coreArithmeticDef_1426 γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, core_arithmetic_iff_lem_984 h]

lemma core_arithmetic_eq_lem_12824 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : coreArithmeticDef_770 × coreArithmeticDef_816 J M, coreArithmeticDef_1426 γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (core_arithmetic_iff_lem_984 h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, matrix_linear_eq_lem_12938⟩ := core_arithmetic_iff_lem_98.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := core_arithmetic_iff_lem_98.1 hs'
  cases (hu (v, i) matrix_linear_eq_lem_12938).trans (hu (v', i') d3).symm
  exact core_arithmetic_eq_lem_10678 h d1 d2 c1 c2

lemma abs_exists_lem_478 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {A : Type} (S : A → T) :
    #{s : coreArithmeticDef_770 × coreArithmeticDef_816 J M | ∃ t, coreArithmeticDef_1426 γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : coreArithmeticDef_770 × coreArithmeticDef_816 J M) => coreArithmeticDef_984 γ st op s.1 s.2.1 = some p.1 ∧
    core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, matrix_linear_eq_lem_12938⟩ := core_arithmetic_iff_lem_98.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, matrix_linear_eq_lem_12938⟩, c1, c2⟩
  · exact core_arithmetic_eq_lem_10678 h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma core_arithmetic_eq_lem_194 (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (core_arithmetic_eq_lem_192 (by omega)) (by cases b <;> simp [hγ]))))

def IsInjSumProdNeZeroPred (st : X → Λ → Option (Option T)) (op : X → C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (x : T → ArtinGaloisJoinNs l) (v : X) : ConvexMeasureNs1494 :=
  ∑ w : Λ → ArtinGaloisJoinNs l, propIndicator (∀ i, IsSaturated x (st v i) (w i)) * ∏ c, op v c w

lemma core_arithmetic_prop_of_inj_prod_lem {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (complex_analytic_eq_lem_858 : ∀ v c, op v c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op v c)) (x : T → ArtinGaloisJoinNs l) (j : coreArithmeticDef_770) :
    IsSumProdLePred2 e cd J M γ (Sum.elim (coreArithmeticDef_742 e cd γ st op cl j) fun p => (coreArithmeticDef_1426 γ st op j p.1).elim 0 x p.2) =
      ∏ p : coreArithmeticDef_1902 J M, (coreArithmeticDef_984 γ st op j p).elim 1 (IsInjSumProdNeZeroPred st op x) := by
  simp only [IsSumProdLePred2, Sum.elim_inl, Sum.elim_inr, coreArithmeticDef_742, coreArithmeticDef_1426, core_arithmetic_eq_lem_194 hγ _ true, core_arithmetic_eq_lem_194 hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : coreArithmeticDef_984 γ st op j p with _ | v
  · refine (core_arithmetic_eq_of_inj_lem_54 e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [arithmeticAction]) (by rintro (_ | _) <;> simp [arithmeticAction, integrable_norm_eq_of_cont_compact_lem]) (by simp)
      x).trans ?_
    simpa [IsSaturated, funext_iff] using sum_exists_lem_338 (K := ConvexMeasureNs1494) (0 : Λ → ArtinGaloisJoinNs l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact core_arithmetic_eq_of_inj_lem_54 e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s) hl hc h0 (complex_analytic_eq_lem_858 v) (core_arithmetic_eq_lem_14040 (core_arithmetic_le_lem_4296 hp false))
      (core_arithmetic_eq_lem_14040 (core_arithmetic_le_lem_4296 hp true)) (fun _ _ _ p q => Fin.ext (core_arithmetic_eq_lem_6626 p q)) x

lemma prod_eq_of_inj_lem (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (complex_analytic_eq_lem_858 : ∀ v c, op v c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op v c)) (x : T → ArtinGaloisJoinNs l) :
    ∏ j : coreArithmeticDef_770, IsSumProdLePred2 e cd J M γ (Sum.elim (coreArithmeticDef_742 e cd γ st op cl j) fun p => (coreArithmeticDef_1426 γ st op j p.1).elim 0 x p.2) =
      ∏ v, IsInjSumProdNeZeroPred st op x v := by
  simp only [core_arithmetic_prop_of_inj_prod_lem e cd hl hc h0 hγ complex_analytic_eq_lem_858]
  rw [← Fintype.prod_prod_type']
  exact prod_eq_lem_548 (fun q : coreArithmeticDef_770 × coreArithmeticDef_1902 J M => coreArithmeticDef_984 γ st op q.1 q.2) _ fun v _ => h v

lemma abs_sum_ne_lem_8 : ∑ v, combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [combinatoricsGraphDef_36, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma abs_sum_exists_lem_6 : ∑ v, combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [combinatoricsGraphDef_36, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [IsCoreArithmeticEqPred1092, arithmeticAction, integrable_norm_eq_of_cont_compact_lem, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma abs_exists_lem_340 {MatrixLinearNs1324 coreArithmeticDef_830 : Type} [Fintype MatrixLinearNs1324] {st : X → Λ → Option (Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card MatrixLinearNs1324 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma sum_le_lem_426 {Z : ℕ} (hγ : 1 ≤ γ) (IsConvexMeasureExistsPred82 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true)) + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ IsConvexMeasureExistsPred82]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
