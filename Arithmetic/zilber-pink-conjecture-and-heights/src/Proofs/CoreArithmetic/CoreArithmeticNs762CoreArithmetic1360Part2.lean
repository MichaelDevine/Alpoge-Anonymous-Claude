module

public import Proofs.CoreArithmetic.CoreArithmeticNs762CoreArithmeticNs2198Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
open Flat (PolynomialRingsNs1990)

def coreArithmeticDef_1360 (L : Type) [DecidableEq L] : Finset (CoreArithmeticNs2748 L) := {.o, .z}

theorem core_arithmetic_le_lem_850 {L : Type} [DecidableEq L] : CoreArithmeticNs2748.o ∈ coreArithmeticDef_1360 L := by
  simp [coreArithmeticDef_1360]

theorem CoreArithmeticNs2198.norm_le_lem_1098 (H : CoreArithmeticNs2198) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    h ≤ PolynomialRingsNs1990 fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v :=
  (norm_exists_lem_60 hh).symm.le.trans
    (tensor_liouville_le_lem_280 (fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) ⟨.o, core_arithmetic_le_lem_850⟩ ⟨.z, by simp [coreArithmeticDef_1360]⟩)

theorem CoreArithmeticNs2198.core_arithmetic_le_of_norm_lem_8 (H : CoreArithmeticNs2198) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) :
    PolynomialRingsNs1990 (H.norm_iff_lem h s) ≤ s + Real.pi * R :=
  tensor_liouville_le_of_norm_lem_2 _ (hh.trans hs) hR fun v => by
    cases v with
    | o => exact .inl (by simpa [CoreArithmeticNs2198.norm_iff_lem] using hR)
    | z => exact .inr ⟨h, ⟨hh, hs⟩, rfl⟩
    | t => exact .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩
    | coreArithmeticDef_2274 l => exact .inl (hd l)

namespace CoreArithmeticNs3798
variable {H : CoreArithmeticNs2198} {K : Type} [Fintype K] {A B C : CoreArithmeticNs3798 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : CoreArithmeticNs3798 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.coreArithmeticDef_2640 h s).ex F G

theorem TensorRestricts.combinatorics_graph_le_lem_722 (hr : A.TensorRestricts B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G :=
  CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (hr.IsAbsExistsPred156 h s) hG

open Classical in
@[reducible] def core_arithmetic_prop_lem_2 (A : CoreArithmeticNs3798 H K) (p : A.O → A.Z → Prop) : CoreArithmeticNs3798 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem core_arithmetic_le_lem_2246 (A : CoreArithmeticNs3798 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ)
    (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.core_arithmetic_prop_lem_2 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, CoreArithmeticNs2748.lin_indep_exists_lem A.O A.Z K H.X v → ℕ :=
    @CoreArithmeticNs2748.rec _ (fun v => CoreArithmeticNs2748.lin_indep_exists_lem A.O A.Z K H.X v → ℕ) α β (fun _ => 0) fun _ _ => 0
  have hg (x : ∀ v, CoreArithmeticNs2748.lin_indep_exists_lem A.O A.Z K H.X v) : ∑ v, g v (x v) = α (x .o) + β (x .z) := by
    simp [g, CoreArithmeticNs2748.sum_eq]
  have hd := sum_eq_lem_2388 (A.coreArithmeticDef_2640 h s) g e fun x hx => hg x ▸ he _ _ _ _ hx
  have hT : (fun x => if ∑ v, g v (x v) = e then (A.coreArithmeticDef_2640 h s).T x else 0) =
      ((A.core_arithmetic_prop_lem_2 fun a b => α a + β b = e).coreArithmeticDef_2640 h s).T := by
    funext x
    simp only [hg]
    split_ifs <;> rfl
  rw [hT] at hd
  exact CoreArithmeticNs3752.PolynomialRingsLemmasNs.combinatorics_graph_le_lem_722 F hd hG

def convexMeasureDef_462 (A B : CoreArithmeticNs3798 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).coreArithmeticDef_2640 h s).X v → Bool :=
  CoreArithmeticNs2748.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem core_arithmetic_eq_lem_11514 (A B : CoreArithmeticNs3798 H K) (h s : ℝ) : ((A ⊞ B).coreArithmeticDef_2640 h s).IsCombinatoricsGraphNeZeroPred6 (coreArithmeticDef_1360 H.L) (convexMeasureDef_462 A B h s) := by
  intro x hx u hu v core_arithmetic_eq_lem_15176
  obtain ⟨a, b, k, y, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
  simp only [coreArithmeticDef_1360, mem_insert, mem_singleton] at hu core_arithmetic_eq_lem_15176
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact absurd rfl hx | rcases hu with rfl | rfl <;> rcases core_arithmetic_eq_lem_15176 with rfl | rfl <;> rfl

omit [Fintype K] in
theorem core_arithmetic_eq_lem_14196 (A B : CoreArithmeticNs3798 H K) : A.TensorRestricts ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = true) :=
  TensorRestricts.core_arithmetic_prop_lem_984 Sum.inl Sum.inl (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem core_arithmetic_eq_lem_10706 (A B : CoreArithmeticNs3798 H K) : B.TensorRestricts ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = false) :=
  TensorRestricts.core_arithmetic_prop_lem_984 Sum.inr Sum.inr (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem abs_lt_lem_216 (A B : CoreArithmeticNs3798 H K) : ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = true).TensorRestricts A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a = a' then 1 else 0) 0,
    Sum.elim (fun b b' => if b = b' then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

omit [Fintype K] in
theorem abs_le_lem_620 (A B : CoreArithmeticNs3798 H K) : ((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = false).TensorRestricts B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a = a' then 1 else 0,
    Sum.elim 0 fun b b' => if b = b' then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

theorem core_arithmetic_le_lem_4176 (A B : CoreArithmeticNs3798 H K) (hG : 0 < G) (hV : PolynomialRingsNs1990 (H.norm_iff_lem h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  have hs := CoreArithmeticNs3752.matrix_sum_prod_eq_lem F ((A ⊞ B).coreArithmeticDef_2640 h s)
    (fun i => (((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = i).coreArithmeticDef_2640 h s).T) hG hV
  have hT : ∑ i, (((A ⊞ B).core_arithmetic_prop_lem_2 fun a _ => a.isLeft = i).coreArithmeticDef_2640 h s).T = ((A ⊞ B).coreArithmeticDef_2640 h s).T := by
    rw [Fintype.sum_bool]
    funext x
    cases hx : Sum.isLeft (x .o) <;> simp [hx]
  rw [hT, Fintype.sum_bool] at hs
  exact hs.trans
    (add_le_add (TensorRestricts.combinatorics_graph_le_lem_722 F (abs_lt_lem_216 A B) hG) (TensorRestricts.combinatorics_graph_le_lem_722 F (abs_le_lem_620 A B) hG))

theorem core_arithmetic_le_lem_1582 (A B : CoreArithmeticNs3798 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have hc := CoreArithmeticNs3752.sum_le_lem_1292 F ((A ⊞ B).coreArithmeticDef_2640 h s) (coreArithmeticDef_1360 H.L) (convexMeasureDef_462 A B h s) (core_arithmetic_eq_lem_11514 A B h s) core_arithmetic_le_lem_850 hG
    (hh.trans (H.norm_le_lem_1098 (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at hc
  exact (add_le_add (TensorRestricts.combinatorics_graph_le_lem_722 F (core_arithmetic_eq_lem_14196 A B) hG)
    (TensorRestricts.combinatorics_graph_le_lem_722 F (core_arithmetic_eq_lem_10706 A B) hG)).trans hc

def Le (F : Flat) (h s G c : ℝ) (A B : CoreArithmeticNs3798 H K) : Prop :=
  ∀ Z : CoreArithmeticNs3798 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem TensorRestricts.le (hr : A.TensorRestricts B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact TensorRestricts.combinatorics_graph_le_lem_722 F (hr.core_arithmetic_eq_lem_238 Z) hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) :
    Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.core_arithmetic_lt_lem_524 (h₁ : Le F h s G c A B) (h₂ : B.TensorRestricts C) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c A C := fun Z =>
  (h₁ Z).trans (mul_le_mul_of_nonneg_left (TensorRestricts.combinatorics_graph_le_lem_722 F (h₂.core_arithmetic_eq_lem_238 Z) hG) hc)

theorem TensorRestricts.core_arithmetic_le_lem_34 (h₁ : A.TensorRestricts B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C :=
  fun Z => (TensorRestricts.combinatorics_graph_le_lem_722 F (h₁.core_arithmetic_eq_lem_238 Z) hG).trans (h₂ Z)

theorem Le.core_arithmetic_eq_lem_238 (h₁ : Le F h s G c A B) (C : CoreArithmeticNs3798 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  (TensorRestricts.combinatorics_graph_le_lem_722 F (abs_lt_lem_294 A C Z) hG).trans
    ((h₁ (C ⊞ Z)).trans (mul_le_mul_of_nonneg_left (TensorRestricts.combinatorics_graph_le_lem_722 F (abs_lt_lem_504 B C Z) hG) hc))

theorem Le.core_arithmetic_prop_lem_10 (h₁ : Le F h s G c A B) (C : CoreArithmeticNs3798 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (abs_lt_lem_462 C A).core_arithmetic_le_lem_34 ((h₁.core_arithmetic_eq_lem_238 C hc hG).core_arithmetic_lt_lem_524 (abs_lt_lem_462 B C) hc hG) hG

end CoreArithmeticNs3798
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762
