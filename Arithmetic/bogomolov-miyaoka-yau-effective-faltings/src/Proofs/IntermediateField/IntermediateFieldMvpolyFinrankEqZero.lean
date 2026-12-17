import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : ValuationNormNnrealStruct) (ht : AuxNs311 L t)

include hA ht

theorem aux_sym_8397 : aux_sym_181 (fun _ : aux_sym_3292 L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).fld_1035.aux_sym_256

theorem submodule_eq_zero_of_nnreal_lem (ν : aux_sym_3292 L t → Y → ℝ≥0) : aux_sym_2348 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [aux_sym_2348, aux_sym_10069, aux_sym_1385, aux_sym_8397 hA ht]

theorem of_submodule_nnreal_lem {ν : aux_sym_3292 L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : AuxNs1126 ν U) (h' : U' ≤ U) : AuxNs1126 ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem linear_map_le_of_submodule_nnreal_lem {ν : aux_sym_3292 L t → Y → ℝ≥0} {ν' : aux_sym_3292 L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : AuxNs1126 ν U) (h' : AuxNs1126 ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    aux_sym_2348 ν U ≤ aux_sym_2348 ν (U ⊓ LinearMap.ker f) + aux_sym_2348 ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [aux_sym_1385]; exact aux_lem_23833) (by simpa using hf)
  simp only [aux_sym_1385, aux_sym_8397 hA ht] at this
  linarith

theorem le_of_submodule_linear_map_lem_4 {ν : aux_sym_3292 L t → Y → ℝ≥0} {ν' : aux_sym_3292 L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : AuxNs1126 ν U) (h' : AuxNs1126 ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : aux_sym_2348 ν U ≤ aux_sym_2348 ν' (U.map f) := by
  have := linear_map_le_of_submodule_nnreal_lem hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v aux_sym_6589 => hi v aux_sym_6589.1 aux_sym_6589.2, submodule_eq_zero_of_nnreal_lem hA ht, zero_add] at this

omit hA ht in
theorem AuxNs32.aux_sym_233 {l : aux_sym_3292 L t → ℝ≥0} (h : AuxNs32 l) (b : aux_sym_3292 L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem aux_lem_17924 {J : Type} [Fintype J] {l : J → aux_sym_3292 L t → ℝ≥0} (h : ∀ j, AuxNs32 (l j)) {b : aux_sym_3292 L t} {z : J → Ω}
    {r : ℝ≥0} : aux_decl_431 l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [aux_decl_431, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).aux_sym_233 b), mul_comm]

end Degree

section AuxStruct209

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (hC : AuxNs2638)

theorem finsupp_eq_lem_38 (P : aux_sym_9762 Ω F) (n : ℤ) : AuxNs84.aux_sym_377 (Finsupp.single P n) = n := by simp [AuxNs84.aux_sym_377]

theorem card_finsupp_eq_of_finset_lem (Z : Finset (aux_sym_9762 Ω F)) : AuxNs84.aux_sym_377 (∑ P ∈ Z, Finsupp.single P 1 : AuxNs84 Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [AuxNs84.aux_sym_377]
  | insert P Z h ih => rw [Finset.sum_insert h, AuxNs84.aux_lem_25787, ih, finsupp_eq_lem_38, Finset.card_insert_of_notMem h]; omega

theorem aux_eq_lem_16514 (n : ℕ) (D : AuxNs84 Ω F) : (n • D).aux_sym_377 = n * D.aux_sym_377 := by
  rw [← AuxNs84.aux_lem_9692, natCast_zsmul]

include hC

theorem aux_eq_lem_185 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_decl_448 Ω (a * b) = aux_decl_448 Ω a + aux_decl_448 Ω b := by
  ext P
  rw [Finsupp.add_apply, aux_sym_171 hC.fld_2726 (mul_ne_zero ha hb), aux_sym_171 hC.fld_2726 ha,
    aux_sym_171 hC.fld_2726 hb, hC.aux_sym_7194 Ω F P a b ha hb]

theorem sum_prod_eq_of_finset_lem_12 {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    aux_decl_448 Ω (∏ i ∈ s, a i) = ∑ i ∈ s, aux_decl_448 Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [aux_sym_171 hC.fld_2726, P.aux_lem_603 hC.aux_sym_7194]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, aux_eq_lem_185 hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem aux_lem_6926 {E : AuxNs84 Ω F} {a : F} (ha : a ∈ aux_sym_2217 Ω E) (P : aux_sym_9762 Ω F) : P.aux_decl_218 0 (a * P.aux_sym_350 ^ E P) := by
  have h := P.aux_sym_1014 hC.aux_sym_7194 ((hC.aux_sym_3971 Ω F E a).mp ha P) (m := E P) (b := P.aux_sym_350 ^ E P) (Or.inr (by
    rw [P.aux_eq_lem_11419 hC.aux_sym_7194 (P.aux_ne_zero_lem_266 hC.fld_1474), P.aux_eq_lem_12895 hC.fld_1474, mul_one]))
  rwa [neg_add_cancel] at h

theorem aux_eq_lem_3953 {E E' : AuxNs84 Ω F} {a a' : F} (ha : a ∈ aux_sym_2217 Ω E) (ha' : a' ∈ aux_sym_2217 Ω E') (P : aux_sym_9762 Ω F) :
    P.val (a * a' * P.aux_sym_350 ^ (E + E') P) = P.val (a * P.aux_sym_350 ^ E P) * P.val (a' * P.aux_sym_350 ^ E' P) := by
  rw [← P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (aux_lem_6926 hC ha P) (aux_lem_6926 hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.aux_ne_zero_lem_266 hC.fld_1474), mul_mul_mul_comm]

theorem AuxNs200.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (aux_sym_9762 Ω F)} (h : AuxNs200 L S a Z) :
    (Z.card : ℤ) = (aux_sym_3308 Ω S).aux_sym_377 := by
  rw [← card_finsupp_eq_of_finset_lem, ← h.2.2, AuxNs84.aux_lem_25787, hC.fld_2902 Ω F a h.1, zero_add]

end AuxStruct209

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem aux_sym_9993.aux_decl_262 (hB : AlgHomFinsuppStruct L t x B) {D D' E E' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') (h' : aux_sym_9993 L Ω E E') :
    aux_decl_262 Ω y B D E = aux_decl_262 Ω y B D' E' := by rw [AuxNs4727.aux_decl_262, AuxNs4727.aux_decl_262, h.both hB h']

theorem aux_sym_9993.aux_sym_74 (hB : AlgHomFinsuppStruct L t x B) {D D' : AuxNs190 K} (h : aux_sym_9993 L Ω D D') : aux_sym_74 t y B D = aux_sym_74 t y B D' := by
  rw [AuxNs4727.aux_sym_74, AuxNs4727.aux_sym_74, aux_sym_9993.rfl.aux_decl_262 hB h]

omit [IsAlgClosed K] in
theorem AuxNs29.aux_sym_1626 {N N' : AuxNs190 K} {ν : aux_sym_3292 L t → F → ℝ≥0} {U : Submodule Ω F} (h : AuxNs29 (aux_sym_215 F N) ν U)
    (e : aux_sym_7859 L Ω N N') : AuxNs29 (aux_sym_215 F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [aux_sym_215, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem AuxNs11.aux_sym_1626 (hB : AlgHomFinsuppStruct L t x B) {N N' : AuxNs190 K} (h : AuxNs11 L t y B N) (e : aux_sym_7859 L Ω N' N) : AuxNs11 L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (aux_sym_9993.rfl.aux_decl_262 hB e.aux_sym_378).symm⟩

theorem Loc.aux_lem_143 {E : AuxNs190 K → AuxNs84 Ω F} {l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0} (h : Loc y B E l) {N A : AuxNs190 K}
    (hN : AuxNs111 L Ω F N) (hA : AuxNs111 L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.aux_lem_143 j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
