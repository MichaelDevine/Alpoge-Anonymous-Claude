module

public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmeticNs2198

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
open Flat (PolynomialRingsNs1990)

def coreArithmeticDef_1360 (L : Type) [DecidableEq L] : Finset (CoreArithmeticNs2748 L) := {.o, .z}

theorem core_arithmetic_le_lem_850 {L : Type} [DecidableEq L] : CoreArithmeticNs2748.o ∈ coreArithmeticDef_1360 L := by simp [coreArithmeticDef_1360]

theorem CoreArithmeticNs2198.norm_le_lem_1098 (H : CoreArithmeticNs2198) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ PolynomialRingsNs1990 fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v :=
  (norm_exists_lem_60 hh).ge.trans (tensor_liouville_le_lem_280 (fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) ⟨.o, core_arithmetic_le_lem_850⟩ ⟨.z, by simp [coreArithmeticDef_1360]⟩)

theorem CoreArithmeticNs2198.core_arithmetic_le_of_norm_lem_8 (H : CoreArithmeticNs2198) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    PolynomialRingsNs1990 (H.norm_iff_lem h s) ≤ s + Real.pi * R := by
  refine tensor_liouville_le_of_norm_lem_2 _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K : Type} [Fintype K] {A B C : CoreArithmeticNs3798 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : CoreArithmeticNs3798 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.coreArithmeticDef_2640 h s).ex F G

theorem TensorRestricts.combinatorics_graph_le_lem_722 (hr : A.TensorRestricts B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.IsAbsExistsPred156 h s).combinatorics_graph_le_lem_722 F hG

open Classical in
@[reducible] def core_arithmetic_prop_lem_2 (A : CoreArithmeticNs3798 H K) (p : A.O → A.Z → Prop) : CoreArithmeticNs3798 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem core_arithmetic_le_lem_2246 (A : CoreArithmeticNs3798 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.core_arithmetic_prop_lem_2 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.coreArithmeticDef_2640 h s).X v → ℕ := CoreArithmeticNs2748.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.coreArithmeticDef_2640 h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [CoreArithmeticNs2748.sum_eq]
    simp [g]
  have := (sum_eq_lem_2388 (A.coreArithmeticDef_2640 h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).combinatorics_graph_le_lem_722 F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.coreArithmeticDef_2640 h s).IsCoreArithmeticEqPred1516 T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def convexMeasureDef_462 (A B : CoreArithmeticNs3798 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).coreArithmeticDef_2640 h s).X v → Bool :=
  CoreArithmeticNs2748.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem core_arithmetic_eq_lem_11514 (A B : CoreArithmeticNs3798 H K) (h s : ℝ) : ((A ⊞ B).coreArithmeticDef_2640 h s).IsCombinatoricsGraphNeZeroPred6 (coreArithmeticDef_1360 H.L) (convexMeasureDef_462 A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v core_arithmetic_eq_lem_15176
  simp only [coreArithmeticDef_1360, mem_insert, mem_singleton] at hu core_arithmetic_eq_lem_15176
  rcases hu with rfl | rfl <;> rcases core_arithmetic_eq_lem_15176 with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem core_arithmetic_eq_lem_14196 (A B : CoreArithmeticNs3798 H K) : A.TensorRestricts ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = true) :=
  .core_arithmetic_prop_lem_984 .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem core_arithmetic_eq_lem_10706 (A B : CoreArithmeticNs3798 H K) : B.TensorRestricts ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = false) :=
  .core_arithmetic_prop_lem_984 .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem abs_lt_lem_216 (A B : CoreArithmeticNs3798 H K) : ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = true).TensorRestricts A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem abs_le_lem_620 (A B : CoreArithmeticNs3798 H K) : ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = false).TensorRestricts B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem core_arithmetic_le_lem_4176 (A B : CoreArithmeticNs3798 H K) (hG : 0 < G) (hV : PolynomialRingsNs1990 (H.norm_iff_lem h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).coreArithmeticDef_2640 h s).X v) → ℚ := fun c =>
    (((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = c).coreArithmeticDef_2640 h s).T
  have hT : ∑ c, T c = ((A ⊞ B).coreArithmeticDef_2640 h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := CoreArithmeticNs3752.matrix_sum_prod_eq_lem F ((A ⊞ B).coreArithmeticDef_2640 h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((abs_lt_lem_216 A B).combinatorics_graph_le_lem_722 F hG) ((abs_le_lem_620 A B).combinatorics_graph_le_lem_722 F hG))

theorem core_arithmetic_le_lem_1582 (A B : CoreArithmeticNs3798 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := CoreArithmeticNs3752.sum_le_lem_1292 F ((A ⊞ B).coreArithmeticDef_2640 h s) (coreArithmeticDef_1360 H.L) (convexMeasureDef_462 A B h s) (core_arithmetic_eq_lem_11514 A B h s) core_arithmetic_le_lem_850 hG
    (hh.trans (H.norm_le_lem_1098 (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((core_arithmetic_eq_lem_14196 A B).combinatorics_graph_le_lem_722 F hG) ((core_arithmetic_eq_lem_10706 A B).combinatorics_graph_le_lem_722 F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : CoreArithmeticNs3798 H K) : Prop := ∀ Z : CoreArithmeticNs3798 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem TensorRestricts.le (hr : A.TensorRestricts B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.core_arithmetic_eq_lem_238 Z).combinatorics_graph_le_lem_722 F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.core_arithmetic_lt_lem_524 (h₁ : Le F h s G c A B) (h₂ : B.TensorRestricts C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem TensorRestricts.core_arithmetic_le_lem_34 (h₁ : A.TensorRestricts B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.core_arithmetic_eq_lem_238 (h₁ : Le F h s G c A B) (C : CoreArithmeticNs3798 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((abs_lt_lem_294 A C Z).combinatorics_graph_le_lem_722 F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((abs_lt_lem_504 B C Z).combinatorics_graph_le_lem_722 F hG) hc))

theorem Le.core_arithmetic_prop_lem_10 (h₁ : Le F h s G c A B) (C : CoreArithmeticNs3798 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (abs_lt_lem_462 C A).core_arithmetic_le_lem_34 ((h₁.core_arithmetic_eq_lem_238 C hc hG).core_arithmetic_lt_lem_524 (abs_lt_lem_462 B C) hc hG) hG

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
