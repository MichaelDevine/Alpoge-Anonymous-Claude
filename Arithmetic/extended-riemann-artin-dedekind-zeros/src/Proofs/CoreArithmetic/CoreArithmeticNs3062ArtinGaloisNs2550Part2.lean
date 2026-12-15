module

public import Proofs.CoreArithmetic.CoreArithmeticNs3062CoreArithmeticEqPart4
public import Proofs.CoreArithmetic.CoreArithmeticNs3062CoreArithmeticEqPart6

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1))
  (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F)
variable {X Λ C T coreArithmeticDef_770 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype coreArithmeticDef_770] {J M : ℕ}
  (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494)

abbrev ArtinGaloisNs2550 (coreArithmeticDef_770 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := coreArithmeticDef_770 × Fin (2 ^ (M - j))
def IsCoreArithmeticEqPred1092 (v : X) : Bool → C ⊕ Λ → Prop := arithmeticAction (st v) (op v)
def coreArithmeticDef_984 (j : coreArithmeticDef_770) (p : coreArithmeticDef_1902 J M) : Option X := coreArithmeticDef_680 γ (IsCoreArithmeticEqPred1092 st op) (ArtinGaloisNs2550 coreArithmeticDef_770 J M) ⟨p.1, j, p.2⟩
def coreArithmeticDef_1426 (j : coreArithmeticDef_770) (s : coreArithmeticDef_816 J M) : Option T :=
  (coreArithmeticDef_984 γ st op j s.1).bind fun v => (core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s.2).bind (integrable_norm_eq_of_cont_compact_lem (st v))
def coreArithmeticDef_742 (cl : Option Λ ↪ (Fin J → F)) (j : coreArithmeticDef_770) (y : ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1)) : F :=
  (coreArithmeticDef_984 γ st op j y.1).elim 0 fun v =>
    (core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v y.2.1) y.2.2.1).elim 0 (coreArithmeticDef_1980 e cd (st v) (op v) cl) y.2.2.2
def IsCoreArithmeticExistsPred488 (coreArithmeticDef_770 : Type) [Fintype coreArithmeticDef_770] (J M : ℕ) : Prop :=
  ∀ v, ∃! p : coreArithmeticDef_770 × coreArithmeticDef_1902 J M, coreArithmeticDef_984 γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_sum_le_lem_36 (h : J ≤ M) (j : Fin (J + 1)) :
    card (ArtinGaloisNs2550 coreArithmeticDef_770 J M j) * 2 ^ j.1 = card coreArithmeticDef_770 * 2 ^ M := by
  simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Nat.le_of_lt_succ j.2).trans h)]

lemma core_arithmetic_prop_of_sum_lem_76 (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true)) + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false)) ≤
      card coreArithmeticDef_770 * (2 ^ M * γ)) :
    IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M := by
  intro v
  obtain ⟨⟨j, w, q⟩, core_arithmetic_eq_lem_15176, hu⟩ := core_arithmetic_exists_of_sum_lem (ac := IsCoreArithmeticEqPred1092 st op) (Pl := ArtinGaloisNs2550 coreArithmeticDef_770 J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_sum_le_lem_36 hM, mul_assoc]) v
  exact ⟨⟨w, j, q⟩, core_arithmetic_eq_lem_15176, fun ⟨w', j', q'⟩ h' => by cases hu ⟨j', w', q'⟩ h'; rfl⟩

lemma core_arithmetic_le_lem_4296 {j : coreArithmeticDef_770} {p : coreArithmeticDef_1902 J M} {v : X} (h : coreArithmeticDef_984 γ st op j p = some v) (b : Bool) :
    combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ :=
  core_arithmetic_le_lem_5600 h b

lemma core_arithmetic_iff_lem_98 {j : coreArithmeticDef_770} {s : coreArithmeticDef_816 J M} {t : T} :
    coreArithmeticDef_1426 γ st op j s = some t ↔ ∃ v i, coreArithmeticDef_984 γ st op j s.1 = some v ∧
      core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [coreArithmeticDef_1426, Option.bind_eq_some_iff, Sum.exists, integrable_norm_eq_of_cont_compact_lem, Option.join_eq_some_iff]

lemma core_arithmetic_eq_lem_10678 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {s s' : coreArithmeticDef_770 × coreArithmeticDef_816 J M} {v : X} {i : C ⊕ Λ}
    (c : coreArithmeticDef_984 γ st op s.1 s.2.1 = some v) (d : core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s.2.2 = some i)
    (c' : coreArithmeticDef_984 γ st op s'.1 s'.2.1 = some v) (d' : core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op v true) s'.2.2 = some i) :
    s = s' := by
  obtain ⟨j, p, k⟩ := s
  obtain ⟨j', p', k'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  cases Fin.ext (core_arithmetic_eq_lem_6626 d d')
  rfl

lemma core_arithmetic_iff_lem_984 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) (t : T) :
    (∃ (j : coreArithmeticDef_770) (s : coreArithmeticDef_816 J M), coreArithmeticDef_1426 γ st op j s = some t) ↔
      ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨_, _, hs⟩ => (core_arithmetic_iff_lem_98.1 hs).imp fun _ ⟨i, _, _, hi⟩ => ⟨i, hi⟩,
    fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨k, hk⟩ := (core_arithmetic_eq_lem_14040 (core_arithmetic_le_lem_4296 hp true) (.inr i)).1 (by simp [IsCoreArithmeticEqPred1092, arithmeticAction, integrable_norm_eq_of_cont_compact_lem, hi])
  exact ⟨j, ⟨p, k⟩, core_arithmetic_iff_lem_98.2 ⟨v, i, hp, hk, hi⟩⟩

lemma core_arithmetic_iff_lem_112 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) (t : T) :
    (∀ (j : coreArithmeticDef_770) (s : coreArithmeticDef_816 J M), coreArithmeticDef_1426 γ st op j s ≠ some t) ↔
      ∀ v i, st v i ≠ some (some t) := by
  simpa only [not_exists] using (core_arithmetic_iff_lem_984 h t).not

lemma core_arithmetic_eq_lem_12824 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {t : T}
    (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : coreArithmeticDef_770 × coreArithmeticDef_816 J M, coreArithmeticDef_1426 γ st op s.1 s.2 = some t := by
  obtain ⟨⟨v, i⟩, h_eq_hyp_7176, hu⟩ := ht
  refine existsUnique_of_exists_of_unique (by simpa using (core_arithmetic_iff_lem_984 h t).2 ⟨v, i, h_eq_hyp_7176⟩)
    fun s s' hs hs' => ?_
  obtain ⟨v₁, i₁, c, d, e₁⟩ := core_arithmetic_iff_lem_98.1 hs
  obtain ⟨v₂, i₂, c', d', e₂⟩ := core_arithmetic_iff_lem_98.1 hs'
  cases hu (v₁, i₁) e₁; cases hu (v₂, i₂) e₂
  exact core_arithmetic_eq_lem_10678 h c d c' d'

lemma abs_exists_lem_478 (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {A : Type} (S : A → T) :
    #{s : coreArithmeticDef_770 × coreArithmeticDef_816 J M | ∃ t, coreArithmeticDef_1426 γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton (r := fun s p => coreArithmeticDef_984 γ st op s.1 s.2.1 = some p.1 ∧
    core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_)
    fun p _ s₁ h₁ s₂ h₂ => core_arithmetic_eq_lem_10678 h h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
  obtain ⟨v, i, c, d, hst⟩ := core_arithmetic_iff_lem_98.1 (mem_filter.1 hs).2.choose_spec
  exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, _, hst⟩, c, d⟩

lemma core_arithmetic_eq_lem_194 (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  have := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 j.2)
  have := s.2
  cases b <;> simp only [cond_true, cond_false, mul_one] at this <;> nlinarith

def IsInjSumProdNeZeroPred (st : X → Λ → Option (Option T)) (op : X → C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) (x : T → ArtinGaloisJoinNs l)
    (v : X) : ConvexMeasureNs1494 :=
  ∑ w : Λ → ArtinGaloisJoinNs l, propIndicator (∀ i, IsSaturated x (st v i) (w i)) * ∏ c, op v c w

lemma core_arithmetic_prop_of_inj_prod_lem {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (complex_analytic_eq_lem_858 : ∀ v c, op v c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op v c))
    (x : T → ArtinGaloisJoinNs l) (j : coreArithmeticDef_770) :
    IsSumProdLePred2 e cd J M γ
        (Sum.elim (coreArithmeticDef_742 e cd γ st op cl j) fun p => (coreArithmeticDef_1426 γ st op j p.1).elim 0 x p.2) =
      ∏ p : coreArithmeticDef_1902 J M, (coreArithmeticDef_984 γ st op j p).elim 1 (IsInjSumProdNeZeroPred st op x) := by
  refine prod_congr rfl fun p _ => ?_
  have matrix_linear_eventually_lem_124 : ∀ s : Fin (2 ^ p.1.1 * γ), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    core_arithmetic_eq_lem_194 hγ p.1 false
  have polynomial_rings_prop_lem_528 : ∀ s : Fin (2 ^ p.1.1 * 1), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    core_arithmetic_eq_lem_194 hγ p.1 true
  simp only [Sum.elim_inl, Sum.elim_inr, coreArithmeticDef_742, coreArithmeticDef_1426, matrix_linear_eventually_lem_124, polynomial_rings_prop_lem_528]
  rcases hp : coreArithmeticDef_984 γ st op j p with _ | v
  · refine (core_arithmetic_eq_of_inj_lem_54 e cd (fun _ => none) (fun _ : C => 1) (fun _ => none) (fun _ => none) hl hc h0
      (by simp) (by simp [arithmeticAction, Sum.forall]) (by simp [arithmeticAction, integrable_norm_eq_of_cont_compact_lem, Sum.forall]) (by simp) x).trans
      ((sum_congr rfl fun w _ => ?_).trans (sum_exists_lem_338 0 fun _ => 1))
    simp [IsSaturated, funext_iff]
  · simp only [Option.elim_some, Option.bind_some, IsInjSumProdNeZeroPred]
    exact core_arithmetic_eq_of_inj_lem_54 e cd _ _ _ _ hl hc h0 (complex_analytic_eq_lem_858 v) (core_arithmetic_eq_lem_14040 (core_arithmetic_le_lem_4296 hp false))
      (core_arithmetic_eq_lem_14040 (core_arithmetic_le_lem_4296 hp true)) (fun _ _ _ a b => Fin.ext (core_arithmetic_eq_lem_6626 a b)) x

lemma prod_eq_of_inj_lem (h : IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (complex_analytic_eq_lem_858 : ∀ v c, op v c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op v c)) (x : T → ArtinGaloisJoinNs l) :
    ∏ j : coreArithmeticDef_770, IsSumProdLePred2 e cd J M γ
        (Sum.elim (coreArithmeticDef_742 e cd γ st op cl j) fun p => (coreArithmeticDef_1426 γ st op j p.1).elim 0 x p.2) =
      ∏ v, IsInjSumProdNeZeroPred st op x v := by
  simp only [core_arithmetic_prop_of_inj_prod_lem e cd hl hc h0 hγ complex_analytic_eq_lem_858 x]
  rw [← Fintype.prod_prod_type']
  exact prod_eq_lem_548 _ _ fun v _ => h v

lemma abs_sum_ne_lem_8 : ∑ v, combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [combinatoricsGraphDef_36, card_filter, Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type]
  rw [add_comm]
  congr! 4 <;> rfl

lemma abs_sum_exists_lem_6 :
    ∑ v, combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [combinatoricsGraphDef_36, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_zero fun c _ => if_neg (by simp [IsCoreArithmeticEqPred1092, arithmeticAction, integrable_norm_eq_of_cont_compact_lem]), zero_add]
  congr! with i
  simp [IsCoreArithmeticEqPred1092, arithmeticAction, integrable_norm_eq_of_cont_compact_lem, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma abs_exists_lem_340 {MatrixLinearNs1324 coreArithmeticDef_830 : Type} [Fintype MatrixLinearNs1324] {st : X → Λ → Option (Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card MatrixLinearNs1324 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine (card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_image_le (f := fun o => (h o).exists.choose)).trans_eq card_univ) _))
  obtain ⟨t | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, (h t).unique (h t).exists.choose_spec ht⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma sum_le_lem_426 {Z : ℕ} (hγ : 1 ≤ γ) (IsConvexMeasureExistsPred82 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v true)) + combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v false)) ≤
      card X * (5 * Z * γ) := by
  refine (sum_le_card_nsmul _ _ (5 * Z * γ) fun v _ => ?_).trans (by simp)
  have c (b) : combinatoricsGraphDef_36 (IsCoreArithmeticEqPred1092 st op v b) ≤ 2 * Z := (card_filter_le _ _).trans (card_univ.trans_le h)
  nlinarith [c true, c false]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
