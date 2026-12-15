module

public import Proofs.TensorLiouville.CoreArithmeticNs214TensorLiouvilleNs132Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart4

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def prodDef_34 (V : Val) (φ : @CoreArithmeticNs638 V) (u : @ArtinGaloisNs1916 V → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 := ∏ p, @CoreArithmeticNs638.ev V φ fun r => u r p

def CombinatoricsGraphNs380 (𝓜 : MatrixLinearNs2886 l) (V : Val) : Prop := ∀ φ : @CoreArithmeticNs638 V, 𝓜.ArtinGaloisNs1958 (@ArtinGaloisNs1916 V) (prodDef_34 V φ)

lemma combinatorics_graph_eq_lem_5556 {𝓜 : MatrixLinearNs2886 l} {f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : 𝓜.ArtinGaloisNs1958 Λ f) (r : Λ → Option Λ')
    (t : Λ → BitHypercube l) :
    𝓜.ArtinGaloisNs1958 Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma combinatorics_graph_eq_lem_1590 (𝓜 : MatrixLinearNs2886 l) (k : 𝓜.combinatoricsGraphDef_198) : 𝓜.ArtinGaloisNs1958 (𝓜.ArtinGaloisNs1916 k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma combinatorics_graph_eq_lem_124 (V : Val) (φ : @CoreArithmeticNs638 V) : @ArtinGaloisNs444 V _ l (2 ^ l) (prodDef_34 V φ) := by
  letI := V
  refine ⟨Empty, BitHypercube l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [prodDef_34]

lemma CombinatoricsGraphNs380.IsCoreArithmeticEqPred2 {𝓜 : MatrixLinearNs2886 l} {V : Val} (h : CombinatoricsGraphNs380 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.ArtinGaloisNs1958 Λ fun a => propIndicator (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert combinatorics_graph_eq_lem_5556 (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [prodDef_34, CoreArithmeticNs638.ev, Sum.elim_inl, ← prod_eq_lem_438]
  congr 1
  funext p
  split_ifs <;> simp_all

def CombinatoricsGraphNs916 (𝓜 : MatrixLinearNs2886 l) (D mvpolyPolyDef_182 i : ℕ) (Λ : Type) (f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  (f = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ f) ∧ (∀ a, WittSubspaceNs1200 0 i (f a)) ∧ ∀ a, norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ mvpolyPolyDef_182

section
variable {𝓜 : MatrixLinearNs2886 l} {D mvpolyPolyDef_182 i : ℕ} {V : Val}
lemma CombinatoricsGraphNs916.core_arithmetic_eq_lem_22754 {f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ f) (r : Λ → Option Λ') :
    CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using combinatorics_graph_eq_lem_5556 h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma CombinatoricsGraphNs916.core_arithmetic_eq_lem_140 {f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : f = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ f) (hs : ∀ a, TensorLiouvilleNs178 (f a)) :
    CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ f :=
  ⟨h, fun a => (hs a).tensor_liouville_eq_lem, fun a => (hs a).abs_le_lem_2132.trans (one_le_pow₀ one_le_two)⟩
lemma CombinatoricsGraphNs916.mvpoly_poly_eq_lem : CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ 1 := .core_arithmetic_eq_lem_140 (.inl rfl) fun _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem
lemma CombinatoricsGraphNs916.eq (h : CombinatoricsGraphNs380 𝓜 V) (j k : Λ) : CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ fun a => propIndicator (a j = a k) :=
  .core_arithmetic_eq_lem_140 (.inr (by simpa [← funext_iff] using h.IsCoreArithmeticEqPred2 (· = ·) (some j) (some k))) fun _ => .propIndicator _
lemma CombinatoricsGraphNs916.IsAbelianHeightsLePred24 (h : CombinatoricsGraphNs380 𝓜 V) (c : ConvexMeasureNs1494) (hc : c = 0 ∨ c = 1) : CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .core_arithmetic_eq_lem_140 (.inr (by simpa using h.IsCoreArithmeticEqPred2 (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact CombinatoricsGraphNs916.mvpoly_poly_eq_lem
lemma CombinatoricsGraphNs916.mono {i'} {f : (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (e : i ≤ i') (h : CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ f) :
    CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma CombinatoricsGraphNs916.computable_abs_exists_lem (h : CombinatoricsGraphNs380 𝓜 V) (hV : V.ConvexMeasureSitesNs2 D 0 i) (hm : 2 * 2 ^ l ≤ mvpolyPolyDef_182) (φ : @CoreArithmeticNs638 V)
    (r : @ArtinGaloisNs1916 V → Λ) (t : @ArtinGaloisNs1916 V → BitHypercube l) :
    CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182 i Λ fun a => prodDef_34 V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using combinatorics_graph_eq_lem_5556 (h φ) (some ∘ r) t),
    fun a => TensorLiouvilleNs122.tensor_liouville_eq_lem (combinatorics_graph_eq_lem_124 V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (TensorLiouvilleNs122.abs_le_lem_2132 (combinatorics_graph_eq_lem_124 V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma combinatorics_graph_le_lem_1344 : card (ArtinGaloisJoinNs l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev combinatoricsGraphDef_160 {𝓜 : MatrixLinearNs2886 l} {V : Val} (h : CombinatoricsGraphNs380 𝓜 V) (D mvpolyPolyDef_182 : ℕ) : CoreArithmeticNs1976 where
  W := ArtinGaloisJoinNs l
  ArtinGaloisNs1958 := CombinatoricsGraphNs916 𝓜 D mvpolyPolyDef_182
  core_arithmetic_eq_lem_22754 := CombinatoricsGraphNs916.core_arithmetic_eq_lem_22754
  eq := CombinatoricsGraphNs916.eq h
  IsAbelianHeightsLePred24 := CombinatoricsGraphNs916.IsAbelianHeightsLePred24 h
  mono := CombinatoricsGraphNs916.mono
  D := D
  mvpolyPolyDef_182 := mvpolyPolyDef_182
  lw := 2 ^ l
  tensor_liouville_eq_lem h := h.2.1
  norm_integral_eq_of_measurable_lem h := h.2.2
  card := combinatorics_graph_le_lem_1344

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev absDef_488 (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × tensorLiouvilleDef_140 × H
def MatrixLinearNs806 (H G : Type) [Fintype H] (β ld : ℕ) : absDef_488 H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (combinatoricsGraphDef_248 k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (combinatoricsGraphDef_360 (card H) β ld k.2.1)
instance : ∀ k, Fintype (MatrixLinearNs806 H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def IsAbsLePred32 (A : IsAnalyticCompactExpExistsPred (ArtinGaloisJoinNs l)) (B : H → IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld) : ∀ k, (MatrixLinearNs806 H G β ld k → ArtinGaloisJoinNs l) → ConvexMeasureNs1494
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma abs_le_lem_1452 (k : absDef_488 H) :
    card (MatrixLinearNs806 H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, combinatoricsGraphDef_248 a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (combinatoricsGraphDef_248 k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : combinatoricsGraphDef_360 (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [combinatoricsGraphDef_360]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (combinatoricsGraphDef_360 (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def mvpolyPolySumDef_62 (V : Val) {J : Type} [Fintype J] (A : J → IsAnalyticCompactExpExistsPred (ArtinGaloisJoinNs l)) (B : J → H → IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld) :
    MatrixLinearNs2886 l where
  combinatoricsGraphDef_198 := @CoreArithmeticNs638 V ⊕ J × absDef_488 H
  ArtinGaloisNs1916 := Sum.elim (fun _ => @ArtinGaloisNs1916 V) fun k => MatrixLinearNs806 H G β ld k.2
  core_arithmetic_le_lem_2850 := fun
    | .inl _ => inferInstanceAs (Fintype (@ArtinGaloisNs1916 V))
    | .inr k => inferInstanceAs (Fintype (MatrixLinearNs806 H G β ld k.2))
  base := fun | .inl φ => prodDef_34 V φ | .inr k => IsAbsLePred32 (A k.1) (B k.1) k.2
end

theorem abs_le_lem_804 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {mvpolyPolyDef_780 V : Val} {D i₀ s m : ℕ} {p : TensorLiouvilleNs32} (hD : 0 < D) (hle : mvpolyPolyDef_780.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @TensorLiouvilleNs132 V D j p l s ∧ @TensorLiouvilleNs142 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : MatrixLinearNs2886 l) (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780), card 𝓜.combinatoricsGraphDef_198 ≤ card (@CoreArithmeticNs638 mvpolyPolyDef_780) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.ArtinGaloisNs1916 k) ≤ mvpolyPolyDef_780.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @ArtinGaloisNs444 V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        MatrixLinearNs1970 (combinatoricsGraphDef_160 h D' (2 * s)) p j ∧ IsCombinatoricsGraphPropPred20 (combinatoricsGraphDef_160 h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 val_fld_2436 using hR
  let 𝓜 := mvpolyPolySumDef_62 mvpolyPolyDef_780 A B
  have h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780 := fun φ => combinatorics_graph_eq_lem_1590 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : absDef_488 H),
      (∀ a, WittSubspaceNs1200 (i₀ + j) (i₀ + j + 1) (IsAbsLePred32 (A j) (B j) k a) ∧
        norm_integral_eq_of_measurable_lem D (IsAbsLePred32 (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      CombinatoricsGraphNs916 𝓜 D' (2 * s) (i₀ + j + 1) _ (IsAbsLePred32 (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (combinatorics_graph_eq_lem_1590 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (core_arithmetic_le_lem_4360 hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@CoreArithmeticNs638 mvpolyPolyDef_780 ⊕ Fin m × absDef_488 H) ≤ _
    simp [tensorLiouvilleDef_140, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin mvpolyPolyDef_780.a) ≤ _
      simp
      omega
    · exact (abs_le_lem_1452 k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (TensorLiouvilleNs122.lift' hle (combinatorics_graph_eq_lem_124 mvpolyPolyDef_780 φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (val_fld_2436 j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, h_step_hyp_23498, h_step_hyp_6334⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (h_step_hyp_23498 x).norm_sum_le_lem hD hD', h_step_hyp_6334⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).norm_sum_le_lem hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (val_fld_2436 j q st v).2⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
