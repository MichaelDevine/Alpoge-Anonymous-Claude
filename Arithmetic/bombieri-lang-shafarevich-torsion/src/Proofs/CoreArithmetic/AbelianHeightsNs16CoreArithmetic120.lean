import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
namespace CoreArithmeticNs34
open Polynomial NumberField Finset
open Polynomial.Bivariate (swap)
open scoped Classical

variable {L : Type}

def coreArithmeticDef_120 (IsCombinatoricsGraphLePred60 : L → Finset L) (ArtinGaloisNs2700 : Finset L) (x : L) (i : ℕ) : Finset L :=
  Nat.rec (motive := fun _ => Finset L) {x} (fun _ R => R ∪ (R \ ArtinGaloisNs2700).biUnion IsCombinatoricsGraphLePred60) i

variable (IsCombinatoricsGraphLePred60 : L → Finset L) (ArtinGaloisNs2700 : Finset L) (x : L)

theorem mono_exists_lem_14 : Monotone (coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem core_arithmetic_exists_lem_506 (I : ℕ → L → Prop) (m : ℕ) (h0 : I 0 x)
    (hs : ∀ i v v', i < m → I i v → v ∉ ArtinGaloisNs2700 → v' ∈ IsCombinatoricsGraphLePred60 v → I (i + 1) v') :
    ∀ i ≤ m, ∀ v ∈ coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x i, ∃ j ≤ i, I j v := by
  intro i
  induction i with
  | zero => intro _ v core_arithmetic_eq_lem_15176; exact ⟨0, le_rfl, by rw [mem_singleton.1 core_arithmetic_eq_lem_15176]; exact h0⟩
  | succ i ih =>
    intro hi v core_arithmetic_eq_lem_15176
    rcases mem_union.1 core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · obtain ⟨j, hj, h⟩ := ih (by omega) v core_arithmetic_eq_lem_15176
      exact ⟨j, by omega, h⟩
    · obtain ⟨u, hu, core_arithmetic_eq_lem_15176⟩ := mem_biUnion.1 core_arithmetic_eq_lem_15176
      obtain ⟨j, hj, h⟩ := ih (by omega) u (mem_sdiff.1 hu).1
      exact ⟨j + 1, by omega, hs j u v (by omega) h (mem_sdiff.1 hu).2 core_arithmetic_eq_lem_15176⟩

theorem finrank_exists_of_submodule_lem_16 (m : ℕ) (hc : (coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x m).card ≤ m) :
    ∃ i < m, coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x (i + 1) = coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x i := by
  by_contra h
  push Not at h
  have : ∀ i ≤ m, i + 1 ≤ (coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x i).card := by
    intro i
    induction i with
    | zero => intro _; simp [coreArithmeticDef_120]
    | succ i ih =>
      intro hi
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨mono_exists_lem_14 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x (Nat.le_succ i), (h i (by omega)).symm⟩)
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  have := this m le_rfl
  omega

theorem core_arithmetic_iff_lem_854 (i : ℕ) (hs : coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x (i + 1) = coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x i)
    (hB : ∀ v ∈ coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x i, v ∉ ArtinGaloisNs2700) (v : L) :
    v ∈ coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x i ↔ Relation.ReflTransGen (fun a b => b ∈ IsCombinatoricsGraphLePred60 a) x v := by
  constructor
  · intro core_arithmetic_eq_lem_15176
    obtain ⟨_, _, h⟩ := core_arithmetic_exists_lem_506 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x (fun _ v => Relation.ReflTransGen (fun a b => b ∈ IsCombinatoricsGraphLePred60 a) x v) i .refl
      (fun _ _ _ _ h _ h' => h.tail h') i le_rfl v core_arithmetic_eq_lem_15176
    exact h
  · intro h
    induction h with
    | refl => exact mono_exists_lem_14 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 x (Nat.zero_le i) (mem_singleton_self x)
    | tail _ h' ih =>
      rw [← hs]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2 ⟨ih, hB _ ih⟩, h'⟩)

end CoreArithmeticNs34

open CoreArithmeticNs34 Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

theorem matrix_linear_eq_lem_662 : FinPlaceSumStruct4 → EuclideanPlaneR2 → PolynomialRingsNs606 → CoreArithmeticNs2568 := by
  intro val_fld_3634 e2 matrix_linear_eq_lem_9940 K L _ _ _ _ S CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  obtain ⟨ArtinGaloisNs2700, hB, h_step_hyp_58940⟩ := e2 K L S CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨h_step_hyp_15458, -, -, r₁, r₂, r₁₂, -, -⟩ := hD
  set IsCombinatoricsGraphLePred60 : L → Finset L := fun v => (matrix_linear_nonempty_lem_12 O₁ v).biUnion fun y => matrix_linear_nonempty_lem_12 (swap O₂) y with hnx
  have core_arithmetic_exists_lem_630 : CoreArithmeticNs24 O₁ O₂ = fun a b => b ∈ IsCombinatoricsGraphLePred60 a := by
    funext a b; simp [CoreArithmeticNs24, hnx]
  have dist := val_fld_3634 K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hwt : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((dist 0 0 0).1 w hw).le
  have hm := S.P.prop_fld_212
  have hM : 1 ≤ S.P.M := by have := S.P.hM; omega
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have hT : 16 * S.P.m ≤ S.P.T := by
    refine le_trans ?_ S.P.hT
    calc 16 * S.P.m = 16 * 1 * S.P.m ^ 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hs₀ : 1 ≤ S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hE : 1 ≤ S.P.E := le_trans (by have := S.P.hs₁; exact Nat.succ_le_of_lt (by
    have : 0 < S.P.s₁ := by omega
    positivity)) S.P.hE
  have hG : (1 : ℝ) ≤ 12 * S.P.m * S.P.PolynomialRingsNs2238 := by
    have : 1 ≤ 12 * S.P.m * S.P.PolynomialRingsNs2238 := Nat.succ_le_of_lt (by unfold ConvexMeasureNs1122.PolynomialRingsNs2238; positivity)
    exact_mod_cast this
  let I : L → ℕ → L → Prop := fun x i v => (∃ n, n + 2 * i = 2 * S.P.m + 2 ∧ IsMatrixLinearPropPred40 CoreArithmeticNs1748 n v) ∧
    S.P.E * S.A.hh v ≤ (i + 1) * (12 * S.P.m * S.P.PolynomialRingsNs2238) * S.U ∧ S.P.s₀ * S.A.hh v ≤ S.U ∧
    S.P.T * S.wittSubspaceDef_366 τ₁ x v ≤ 2 * i * S.Λ.wt ∧ S.P.T * S.wittSubspaceDef_366 τ₂ x v ≤ 2 * i * S.Λ.wt
  have hI0 : ∀ x ∈ S.X, I (S.s x) 0 (S.s x) := by
    intro x hx
    have h := (S.convex_measure_eq_zero_lem_160 x hx).2.2
    have h0 := S.A.nonneg (S.s x)
    have a : (1 : ℝ) ≤ S.P.s₀ := by exact_mod_cast hs₀
    have b : (1 : ℝ) ≤ S.P.E := by exact_mod_cast hE
    refine ⟨⟨_, rfl, (h_step_hyp_15458.2 x hx).1⟩, ?_, ?_, ?_, ?_⟩
    · have : S.P.E * S.A.hh (S.s x) ≤ S.U := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.E) h0]
      push_cast; nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.s₀) h0]
    · simp [ConvexMeasureNs30.wittSubspaceDef_366, (dist _ 0 0).2.2.2.1 S.P.hD]
    · simp [ConvexMeasureNs30.wittSubspaceDef_366, (dist _ 0 0).2.2.2.1 S.P.hD]
  have h_eq_hyp_5220 : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hI : ∀ x ∈ S.X, ∀ i ≤ S.P.m, ∀ v ∈ coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) i, ∃ j ≤ i, I (S.s x) j v := by
    intro x hx
    refine core_arithmetic_exists_lem_506 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 _ (I (S.s x)) S.P.m (hI0 x hx) ?_
    rintro i v v' hi ⟨⟨n, hn, hd⟩, h₁, -, h₃, h₄⟩ core_arithmetic_eq_lem_15176 hv'
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨y, hy, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨g₁, g₂⟩ := (h_step_hyp_58940 v core_arithmetic_eq_lem_15176 n hd).2.2 y hy
    obtain ⟨g₂, hd'⟩ := g₂ v' hv'
    obtain ⟨k₁, k₂, k₃, k₄⟩ := matrix_linear_eq_lem_9940 K L S ρ₁ ρ₂ τ₁ τ₂ v y v' i r₁.1 r₁₂ r₂.2.1 hi.le g₁ g₂ h₁
    have t₁ : S.wittSubspaceDef_366 τ₁ (S.s x) v' ≤ S.wittSubspaceDef_366 τ₁ (S.s x) v + S.wittSubspaceDef_366 τ₁ v v' := (dist _ _ _).2.2.1
    have t₂ : S.wittSubspaceDef_366 τ₂ (S.s x) v' ≤ S.wittSubspaceDef_366 τ₂ (S.s x) v + S.wittSubspaceDef_366 τ₂ v v' := (dist _ _ _).2.2.1
    refine ⟨⟨n, by omega, hd'⟩, ?_, k₂, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₁ h_eq_hyp_5220]
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₂ h_eq_hyp_5220]
  have sum_ne_zero_of_abs_lem : ∀ (b : ℝ) (j : ℕ), j ≤ S.P.m → S.P.T * b ≤ 2 * j * S.Λ.wt → 8 * b ≤ S.Λ.wt := by
    intro b j hj h
    have a : (16 : ℝ) * S.P.m ≤ S.P.T := by exact_mod_cast hT
    have a' : (j : ℝ) ≤ S.P.m := by exact_mod_cast hj
    have a'' : (3 : ℝ) ≤ S.P.m := by exact_mod_cast hm
    by_contra hb
    push Not at hb
    nlinarith [mul_le_mul_of_nonneg_right a' hwt, mul_le_mul_of_nonneg_right a hwt]
  refine ⟨ArtinGaloisNs2700.biUnion fun b => S.X.filter fun x => b ∈ coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) S.P.m, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ S.P.m fun b _ => ?_).trans ?_
    · rw [← card_image_of_injective _ S.s.injective]
      refine hC (τ₁.u S.s b) _ fun v core_arithmetic_eq_lem_15176 => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 core_arithmetic_eq_lem_15176
      obtain ⟨hx, hb⟩ := mem_filter.1 hx
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl b hb
      exact ⟨(hI0 x hx).2.2.1, sum_ne_zero_of_abs_lem _ j hj h.2.2.2.1⟩
    · calc _ ≤ 3 * S.P.m * S.P.coreArithmeticDef_1150 * S.P.m := Nat.mul_le_mul_right _ hB
        _ = _ := by unfold ConvexMeasureNs1122.fail; ring
  · intro x hx hF
    have hoff : ∀ v ∈ coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) S.P.m, v ∉ ArtinGaloisNs2700 := fun v core_arithmetic_eq_lem_15176 hb =>
      hF (mem_biUnion.2 ⟨v, hb, mem_filter.2 ⟨hx, core_arithmetic_eq_lem_15176⟩⟩)
    have hcard : (coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) S.P.m).card ≤ S.P.m := by
      refine hC (τ₁.u S.s (S.s x)) _ fun v core_arithmetic_eq_lem_15176 => ?_
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl v core_arithmetic_eq_lem_15176
      refine ⟨h.2.2.1, ?_⟩
      rw [(dist _ _ 0).2.1]
      exact sum_ne_zero_of_abs_lem _ j hj h.2.2.2.1
    obtain ⟨i, hi, hs⟩ := finrank_exists_of_submodule_lem_16 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) _ hcard
    have hsub := mono_exists_lem_14 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) hi.le
    refine ⟨coreArithmeticDef_120 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 (S.s x) i, fun v => ?_, (card_le_card hsub).trans hcard, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · rw [core_arithmetic_exists_lem_630]; exact core_arithmetic_iff_lem_854 IsCombinatoricsGraphLePred60 ArtinGaloisNs2700 _ i hs (fun v core_arithmetic_eq_lem_15176 => hoff v (hsub core_arithmetic_eq_lem_15176)) v
    · obtain ⟨j, hj, ⟨n, hn, hd⟩, -, -, -, h⟩ := hI x hx i hi.le v core_arithmetic_eq_lem_15176
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have g := h_step_hyp_58940 v (hoff v (hsub core_arithmetic_eq_lem_15176)) n hd
      refine ⟨g.1, g.2.1, h.trans ?_⟩
      have : (j : ℝ) ≤ S.P.m := by exact_mod_cast (by omega : j ≤ S.P.m)
      gcongr

end MatrixLinearNs184.AbelianHeightsNs16
