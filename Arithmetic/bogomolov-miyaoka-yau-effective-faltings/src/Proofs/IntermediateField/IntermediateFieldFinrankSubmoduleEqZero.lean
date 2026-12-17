import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

namespace IntermediateFieldFinrankNs8

open Module AuxNs6291 IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (L : AuxNs2638)
include L

theorem aux_lem_603 (P : aux_sym_9762 k F) : P.aux_sym_61 1 = 0 := by
  simpa using L.fld_124 k F P 1 one_ne_zero

theorem aux_lem_108 (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.aux_sym_61 (a ^ c) = c * P.aux_sym_61 a := by
  induction c with
  | zero => simp [aux_lem_603 L P]
  | succ c ih =>
    rw [pow_succ, L.aux_sym_7194 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_15486 (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) : P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := L.aux_sym_7194 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_603 L P] at h
  omega

theorem aux_eq_lem_15604 (P : aux_sym_9762 k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.aux_sym_61 (f / y ^ c) = P.aux_sym_61 f - c * P.aux_sym_61 y := by
  rw [div_eq_mul_inv, L.aux_sym_7194 k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    aux_eq_lem_15486 L P (pow_ne_zero _ hy), aux_lem_108 L P hy]
  ring

theorem aux_sym_171 {y : F} (hy : y ≠ 0) (P : aux_sym_9762 k F) : aux_decl_448 k y P = P.aux_sym_61 y := by
  have h : (Function.support fun P : aux_sym_9762 k F => P.aux_sym_61 y).Finite := L.fld_2726 k F y hy
  unfold aux_decl_448 AuxNs84.auxDef_165
  simp only [h, ↓reduceDIte]
  rfl

omit L

def auxDef_12060 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : AuxNs84 k F :=
  (c : ℤ) • (aux_decl_448 k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [AuxNs699 k F] in
theorem aux_eq_lem_8429 (y : F) (c : ℕ) (P : aux_sym_9762 k F) :
    auxDef_12060 k y c P = c * max 0 (-(aux_decl_448 k y P)) := by
  simp [auxDef_12060]

omit [AuxNs699 k F] in
theorem aux_eq_lem_6651 (y : F) (c : ℕ) : (auxDef_12060 k y c).aux_sym_377 = c * (aux_decl_448 k y).aux_sym_5160 := by
  unfold auxDef_12060 AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem aux_iff_lem_603 {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ aux_sym_2217 k (auxDef_12060 k y c) ↔
    ∀ P : aux_sym_9762 k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.aux_sym_3971 k F]
  refine forall_congr' fun P => ?_
  rw [aux_eq_lem_8429, aux_sym_171 L hy, L.aux_sym_1768 k F P y, L.aux_sym_1768 k F P f, L.aux_sym_1768 k F P (f / y ^ c)]
  simp only [aux_sym_9762.aux_decl_218, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, aux_eq_lem_15604 L P hf hy]
  rcases le_or_gt 0 (P.aux_sym_61 y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.aux_sym_61 y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem finrank_le_of_alg_hom_lem_3 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (aux_sym_2217 k (auxDef_12060 k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.aux_sym_5160 k F y hy
  have h := L.fld_1456 k F (auxDef_12060 k y c) (by rw [aux_eq_lem_6651, hp]; positivity)
  rwa [aux_eq_lem_6651, hp] at h

theorem finrank_le_of_alg_hom_lem {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - aux_sym_2928 k F ≤ finrank k (aux_sym_2217 k (auxDef_12060 k y c)) := by
  obtain ⟨_, hp⟩ := L.aux_sym_5160 k F y hy
  obtain ⟨D, hD⟩ := L.aux_sym_4124 k F y hy
  have h := L.aux_sym_3234 k F ⟨y, D, hD⟩ (auxDef_12060 k y c)
  rw [aux_eq_lem_6651, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (aux_sym_2217 k ((⟨y, D, hD⟩ : Frame k F).K - auxDef_12060 k y c)) := by positivity
  linarith

omit L

theorem alg_hom_ne_of_submodule_lem {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [AuxNs699 k F] in
theorem finrank_le_of_submodule_lem_3 {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section auxDef_4963

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem eventually_mem_lem_3 [∀ i, Nonempty (aux_sym_9762 k (F i))] (hL : AuxNs6770 U φ Φ)
    (hQ : ∀ Q : ∀ i, aux_sym_9762 k (F i), aux_sym_311 U Φ Q ∨ ∃ P : aux_sym_9762 k₀ F₀, eventuallyDef_16 U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : aux_sym_9762 k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : aux_sym_9762 k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine eventually_lem_2 U (fun i (Q : aux_sym_9762 k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.aux_decl_448 f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end auxDef_4963

end IntermediateFieldFinrankNs8

open Module AuxNs6291 IntermediateField Filter IntermediateFieldFinrankNs8

theorem aux_lem_257 : auxDef_5283 := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (aux_sym_9762 k (F i)) := fun i =>
    have := L.fld_2430 k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.aux_sym_5160 k₀ F₀ x hx
  have aux_sym_10764 := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.fld_1753 k₀ F₀ (auxDef_12060 k₀ x (aux_sym_2928 k₀ F₀ + 1))
  let b := Module.finBasis k₀ (aux_sym_2217 k₀ (auxDef_12060 k₀ x (aux_sym_2928 k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (aux_sym_2217 k₀ (auxDef_12060 k₀ x (aux_sym_2928 k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have h_step_28198 := fun j => (aux_iff_lem_603 L hx0 _ (f j)).mp (b j).2
  have aux_sym_398 := eventually_all.mpr fun j => eventually_mem_lem_3 U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (h_step_28198 j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := finrank_le_of_alg_hom_lem L hx (aux_sym_2928 k₀ F₀ + 1)
  filter_upwards [aux_sym_10764, aux_sym_398, hind] with i h1 h2 h3
  have hy := alg_hom_ne_of_submodule_lem _ h1
  refine ⟨hy, ?_⟩
  have hle := finrank_le_of_submodule_lem_3 _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := finrank_le_of_alg_hom_lem_3 L hy (aux_sym_2928 k₀ F₀ + 1)
  have := L.fld_1753 k (F i) (auxDef_12060 k (Φ i x) (aux_sym_2928 k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ aux_sym_2217 k (auxDef_12060 k (Φ i x) (aux_sym_2928 k₀ F₀ + 1)) := fun j =>
    (aux_iff_lem_603 L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : aux_sym_2217 k (auxDef_12060 k (Φ i x) (aux_sym_2928 k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (aux_sym_2217 k₀ (auxDef_12060 k₀ x (aux_sym_2928 k₀ F₀ + 1))) : ℤ) ≤
      finrank k (aux_sym_2217 k (auxDef_12060 k (Φ i x) (aux_sym_2928 k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ aux_sym_2928 k₀ F₀ := by positivity
  nlinarith

end aux_sym_5167.AuxNs6225.AuxNs96
