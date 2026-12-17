import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
namespace NumberFieldPolyNs
open Polynomial NumberField Finset
open Polynomial.Bivariate (swap)
open scoped Classical

variable {L : Type}

def aux_sym_427 (aux_sym_8270 : L → Finset L) (aux_sym_9380 : Finset L) (x : L) (i : ℕ) : Finset L :=
  Nat.rec (motive := fun _ => Finset L) {x} (fun _ R => R ∪ (R \ aux_sym_9380).biUnion aux_sym_8270) i

variable (aux_sym_8270 : L → Finset L) (aux_sym_9380 : Finset L) (x : L)

theorem aux_lem_29300 : Monotone (aux_sym_427 aux_sym_8270 aux_sym_9380 x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem aux_le_lem_3771 (I : ℕ → L → Prop) (m : ℕ) (h0 : I 0 x)
    (hs : ∀ i v v', i < m → I i v → v ∉ aux_sym_9380 → v' ∈ aux_sym_8270 v → I (i + 1) v') :
    ∀ i ≤ m, ∀ v ∈ aux_sym_427 aux_sym_8270 aux_sym_9380 x i, ∃ j ≤ i, I j v := by
  intro i
  induction i with
  | zero => intro _ v aux_sym_6589; exact ⟨0, le_rfl, by rw [mem_singleton.1 aux_sym_6589]; exact h0⟩
  | succ i ih =>
    intro hi v aux_sym_6589
    rcases mem_union.1 aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    · obtain ⟨j, hj, h⟩ := ih (by omega) v aux_sym_6589
      exact ⟨j, by omega, h⟩
    · obtain ⟨u, hu, aux_sym_6589⟩ := mem_biUnion.1 aux_sym_6589
      obtain ⟨j, hj, h⟩ := ih (by omega) u (mem_sdiff.1 hu).1
      exact ⟨j + 1, by omega, hs j u v (by omega) h (mem_sdiff.1 hu).2 aux_sym_6589⟩

theorem aux_lem_33086 (m : ℕ) (hc : (aux_sym_427 aux_sym_8270 aux_sym_9380 x m).card ≤ m) :
    ∃ i < m, aux_sym_427 aux_sym_8270 aux_sym_9380 x (i + 1) = aux_sym_427 aux_sym_8270 aux_sym_9380 x i := by
  by_contra h
  push Not at h
  have : ∀ i ≤ m, i + 1 ≤ (aux_sym_427 aux_sym_8270 aux_sym_9380 x i).card := by
    intro i
    induction i with
    | zero => intro _; simp [aux_sym_427]
    | succ i ih =>
      intro hi
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨aux_lem_29300 aux_sym_8270 aux_sym_9380 x (Nat.le_succ i), (h i (by omega)).symm⟩)
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  have := this m le_rfl
  omega

theorem aux_iff_lem_1698 (i : ℕ) (hs : aux_sym_427 aux_sym_8270 aux_sym_9380 x (i + 1) = aux_sym_427 aux_sym_8270 aux_sym_9380 x i)
    (hB : ∀ v ∈ aux_sym_427 aux_sym_8270 aux_sym_9380 x i, v ∉ aux_sym_9380) (v : L) :
    v ∈ aux_sym_427 aux_sym_8270 aux_sym_9380 x i ↔ Relation.ReflTransGen (fun a b => b ∈ aux_sym_8270 a) x v := by
  constructor
  · intro aux_sym_6589
    obtain ⟨_, _, h⟩ := aux_le_lem_3771 aux_sym_8270 aux_sym_9380 x (fun _ v => Relation.ReflTransGen (fun a b => b ∈ aux_sym_8270 a) x v) i .refl
      (fun _ _ _ _ h _ h' => h.tail h') i le_rfl v aux_sym_6589
    exact h
  · intro h
    induction h with
    | refl => exact aux_lem_29300 aux_sym_8270 aux_sym_9380 x (Nat.zero_le i) (mem_singleton_self x)
    | tail _ h' ih =>
      rw [← hs]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2 ⟨ih, hB _ ih⟩, h'⟩)

end NumberFieldPolyNs

open NumberFieldPolyNs Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

theorem aux_sym_755 : place_ring_hom_aux → AuxNs119 → aux_sym_2639 → aux_sym_6929 := by
  intro aux_sym_6053 e2 aux_sym_7858 K L _ _ _ _ S aux_sym_4578 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  obtain ⟨aux_sym_9380, hB, h_step_52168⟩ := e2 K L S aux_sym_4578 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨h_step_13645, -, -, r₁, r₂, r₁₂, -, -⟩ := hD
  set aux_sym_8270 : L → Finset L := fun v => (aux_sym_8060 O₁ v).biUnion fun y => aux_sym_8060 (swap O₂) y with hnx
  have aux_sym_5024 : AuxNs57 O₁ O₂ = fun a b => b ∈ aux_sym_8270 a := by
    funext a b; simp [AuxNs57, hnx]
  have dist := aux_sym_6053 K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hwt : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((dist 0 0 0).1 w hw).le
  have hm := S.P.aux_sym_1236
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
  have hG : (1 : ℝ) ≤ 12 * S.P.m * S.P.aux_sym_10526 := by
    have : 1 ≤ 12 * S.P.m * S.P.aux_sym_10526 := Nat.succ_le_of_lt (by unfold aux_sym_5591.aux_sym_10526; positivity)
    exact_mod_cast this
  let I : L → ℕ → L → Prop := fun x i v => (∃ n, n + 2 * i = 2 * S.P.m + 2 ∧ aux_decl_607 aux_sym_4578 n v) ∧
    S.P.E * S.A.hh v ≤ (i + 1) * (12 * S.P.m * S.P.aux_sym_10526) * S.U ∧ S.P.s₀ * S.A.hh v ≤ S.U ∧
    S.P.T * S.auxDef_4316 τ₁ x v ≤ 2 * i * S.Λ.wt ∧ S.P.T * S.auxDef_4316 τ₂ x v ≤ 2 * i * S.Λ.wt
  have hI0 : ∀ x ∈ S.X, I (S.s x) 0 (S.s x) := by
    intro x hx
    have h := (S.aux_sym_1605 x hx).2.2
    have h0 := S.A.nonneg (S.s x)
    have a : (1 : ℝ) ≤ S.P.s₀ := by exact_mod_cast hs₀
    have b : (1 : ℝ) ≤ S.P.E := by exact_mod_cast hE
    refine ⟨⟨_, rfl, (h_step_13645.2 x hx).1⟩, ?_, ?_, ?_, ?_⟩
    · have : S.P.E * S.A.hh (S.s x) ≤ S.U := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.E) h0]
      push_cast; nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.s₀) h0]
    · simp [AuxStruct10.auxDef_4316, (dist _ 0 0).2.2.2.1 S.P.hD]
    · simp [AuxStruct10.auxDef_4316, (dist _ 0 0).2.2.2.1 S.P.hD]
  have h_step_30236 : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hI : ∀ x ∈ S.X, ∀ i ≤ S.P.m, ∀ v ∈ aux_sym_427 aux_sym_8270 aux_sym_9380 (S.s x) i, ∃ j ≤ i, I (S.s x) j v := by
    intro x hx
    refine aux_le_lem_3771 aux_sym_8270 aux_sym_9380 _ (I (S.s x)) S.P.m (hI0 x hx) ?_
    rintro i v v' hi ⟨⟨n, hn, hd⟩, h₁, -, h₃, h₄⟩ aux_sym_6589 hv'
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨y, hy, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨g₁, g₂⟩ := (h_step_52168 v aux_sym_6589 n hd).2.2 y hy
    obtain ⟨g₂, hd'⟩ := g₂ v' hv'
    obtain ⟨k₁, k₂, k₃, k₄⟩ := aux_sym_7858 K L S ρ₁ ρ₂ τ₁ τ₂ v y v' i r₁.1 r₁₂ r₂.2.1 hi.le g₁ g₂ h₁
    have t₁ : S.auxDef_4316 τ₁ (S.s x) v' ≤ S.auxDef_4316 τ₁ (S.s x) v + S.auxDef_4316 τ₁ v v' := (dist _ _ _).2.2.1
    have t₂ : S.auxDef_4316 τ₂ (S.s x) v' ≤ S.auxDef_4316 τ₂ (S.s x) v + S.auxDef_4316 τ₂ v v' := (dist _ _ _).2.2.1
    refine ⟨⟨n, by omega, hd'⟩, ?_, k₂, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₁ h_step_30236]
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₂ h_step_30236]
  have aux_sym_3679 : ∀ (b : ℝ) (j : ℕ), j ≤ S.P.m → S.P.T * b ≤ 2 * j * S.Λ.wt → 8 * b ≤ S.Λ.wt := by
    intro b j hj h
    have a : (16 : ℝ) * S.P.m ≤ S.P.T := by exact_mod_cast hT
    have a' : (j : ℝ) ≤ S.P.m := by exact_mod_cast hj
    have a'' : (3 : ℝ) ≤ S.P.m := by exact_mod_cast hm
    by_contra hb
    push Not at hb
    nlinarith [mul_le_mul_of_nonneg_right a' hwt, mul_le_mul_of_nonneg_right a hwt]
  refine ⟨aux_sym_9380.biUnion fun b => S.X.filter fun x => b ∈ aux_sym_427 aux_sym_8270 aux_sym_9380 (S.s x) S.P.m, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ S.P.m fun b _ => ?_).trans ?_
    · rw [← card_image_of_injective _ S.s.injective]
      refine hC (τ₁.u S.s b) _ fun v aux_sym_6589 => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 aux_sym_6589
      obtain ⟨hx, hb⟩ := mem_filter.1 hx
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl b hb
      exact ⟨(hI0 x hx).2.2.1, aux_sym_3679 _ j hj h.2.2.2.1⟩
    · calc _ ≤ 3 * S.P.m * S.P.aux_sym_4386 * S.P.m := Nat.mul_le_mul_right _ hB
        _ = _ := by unfold aux_sym_5591.fail; ring
  · intro x hx hF
    have hoff : ∀ v ∈ aux_sym_427 aux_sym_8270 aux_sym_9380 (S.s x) S.P.m, v ∉ aux_sym_9380 := fun v aux_sym_6589 hb =>
      hF (mem_biUnion.2 ⟨v, hb, mem_filter.2 ⟨hx, aux_sym_6589⟩⟩)
    have hcard : (aux_sym_427 aux_sym_8270 aux_sym_9380 (S.s x) S.P.m).card ≤ S.P.m := by
      refine hC (τ₁.u S.s (S.s x)) _ fun v aux_sym_6589 => ?_
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl v aux_sym_6589
      refine ⟨h.2.2.1, ?_⟩
      rw [(dist _ _ 0).2.1]
      exact aux_sym_3679 _ j hj h.2.2.2.1
    obtain ⟨i, hi, hs⟩ := aux_lem_33086 aux_sym_8270 aux_sym_9380 (S.s x) _ hcard
    have hsub := aux_lem_29300 aux_sym_8270 aux_sym_9380 (S.s x) hi.le
    refine ⟨aux_sym_427 aux_sym_8270 aux_sym_9380 (S.s x) i, fun v => ?_, (card_le_card hsub).trans hcard, fun v aux_sym_6589 => ?_⟩
    · rw [aux_sym_5024]; exact aux_iff_lem_1698 aux_sym_8270 aux_sym_9380 _ i hs (fun v aux_sym_6589 => hoff v (hsub aux_sym_6589)) v
    · obtain ⟨j, hj, ⟨n, hn, hd⟩, -, -, -, h⟩ := hI x hx i hi.le v aux_sym_6589
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have g := h_step_52168 v (hoff v (hsub aux_sym_6589)) n hd
      refine ⟨g.1, g.2.1, h.trans ?_⟩
      have : (j : ℝ) ≤ S.P.m := by exact_mod_cast (by omega : j ≤ S.P.m)
      gcongr

end AuxNs604.AuxStruct23
