import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe2
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe7
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1831.Y
open MvPolynomial IntermediateField AuxNs5946 Set aux_sym_9017.AuxNs6759
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)
open AuxNs2186.W (aux_sym_2532 aux_sym_5701 aux_le_lem_2605)

theorem aux_decl_403 {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e X) → AuxNs2186.AuxNs397 c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (aux_sym_6010 : AuxNs200 δ Z) (dom : ∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ aux_decl_252 (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, aux_sym_5944⟩ := aux_sym_6010
  obtain ⟨h_step_40589, h_step_54887⟩ : ∃ h_step_40589 : Set (MvPolynomial (Fin N) k), h_step_40589 = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ aux_decl_252 (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ h_step_40589, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ h_step_40589, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [aux_sym_5944]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := aux_decl_456 (Ω := adjoin ℚ t) A
      have aux_sym_8287 : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ h_step_40589 := fun i => by
        rw [h_step_54887]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (aux_sym_5944 ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (alg_hom_eval_iff_of_mvpoly_lem_4 li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (aux_sym_8287 i), mul_zero]
    obtain ⟨P, p1, p2, aux_sym_838⟩ := H Z ⟨h_step_40589, fun A hA => (h_step_54887 ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, aux_sym_838⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [h_step_54887] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def aux_sym_8252 (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (aux_sym_8252 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + aux_sym_8252 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem aux_sym_6283 {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), AuxNs200 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 (c₁ δ) Z)
    (aux_sym_3790 : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), AuxNs200 δ Z → (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ aux_decl_252 Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), AuxNs200 δ X → (∀ Z, auxDef_7465 X Z → (N : ℕ∞) < (mvpolyIdealRingHomDef_36 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ aux_sym_8252 c₁ c₂ n δ ∧ aux_decl_252 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 (aux_sym_8252 c₁ c₂ n δ) Z ∧ ∀ e, ¬ aux_sym_9017.AuxStruct27.AuxNs4911 e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z aux_sym_5944 => ((h Z (h3 Z aux_sym_5944).1).not_ge ?_).elim⟩
    simpa using aux_le_lem_2264 (h3 Z aux_sym_5944).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = aux_sym_8252 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : aux_sym_8252 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ aux_decl_252 Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, auxDef_7465 X Y ∧ AuxNs200 (B₁ + B₃) Y ∧ ∀ e, ¬ aux_sym_9017.AuxStruct27.AuxNs4911 e Y := fun Z aux_sym_5944 => by
      obtain ⟨iZ, aux_sym_6010⟩ := aux_sym_2634 Z aux_sym_5944
      by_cases q : ∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, aux_sym_838⟩ := aux_sym_3790 B₁ n₁ Z (aux_sym_3433 l₁ aux_sym_6010) q
        rw [← e₂] at p1
        obtain ⟨𝒴, aux_sym_2778, y2, h_step_28263⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := aux_sym_6010
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := aux_lem_7972 iZ
            have := aux_lem_7972 iY
            have lt : mvpolyIdealRingHomDef_36 Z < mvpolyIdealRingHomDef_36 Y := ⟨fun A hA => eval_iff_of_mvpoly_lem.2 fun y hy => eval_iff_of_mvpoly_lem.1 hA y (aux_subset_lem_95 iY hy).1,
              fun le => p2 (eval_iff_of_mvpoly_lem.1 (le (eval_iff_of_mvpoly_lem.2 fun y hy => (aux_subset_lem_95 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at aux_sym_2778 h_step_28263
        refine ⟨𝒴, aux_sym_2778.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, aux_sym_838 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, aux_sym_2906, aux_sym_4386⟩ := h_step_28263 Y hY
        refine ⟨⟨?_, iY.2⟩, aux_sym_3433 (Nat.le_add_left _ _) aux_sym_2906, aux_sym_4386⟩
        obtain ⟨T, -, hT⟩ := aux_sym_2906
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨aux_subset_lem_95 iZ (aux_subset_lem_95 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, aux_sym_3433 (l₁.trans (Nat.le_add_right _ _)) aux_sym_6010, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 aux_sym_2616 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (i_union_le_lem_5 (finite_of_encard_le_coe aux_sym_7014) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (aux_sym_7014.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, aux_sym_5944, aux_sym_6084⟩ := aux_sym_619.ge hx.1
      obtain ⟨Y, hY, aux_sym_9477⟩ := f2 Z aux_sym_5944 ⟨aux_sym_6084, hx.2⟩
      exact ⟨Y, mem_biUnion aux_sym_5944 hY, aux_sym_9477⟩
    · obtain ⟨Z, aux_sym_5944, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, aux_sym_2906, q⟩ := aux_sym_2616 Z aux_sym_5944 Y hY
      exact ⟨iY, aux_sym_3433 (Nat.le_add_left _ _) aux_sym_2906, q⟩

theorem aux_le_lem_9101 {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ aux_sym_2532 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ aux_sym_2532 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, aux_sym_8252 c₁ c₂ n δ ≤ aux_sym_2532 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (aux_le_lem_2605 (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = aux_sym_8252 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : aux_sym_8252 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : aux_sym_5701 20 1000000 δ B₁ := e₁ ▸ aux_sym_5701.max (aux_sym_5701.aux_decl_256 le_rfl) ((b₁ δ).trans (aux_le_lem_2605 (by norm_num) (by norm_num) le_rfl))
    have h2 : aux_sym_5701 20 1000100 δ (c₂ B₁) := aux_sym_5701.mono (aux_sym_5701.aux_sym_387 (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : aux_sym_5701 20 1000100 δ B₂ := e₂ ▸ aux_sym_5701.max (aux_sym_5701.mono h1 (by norm_num)) h2
    have h4 : aux_sym_5701 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ aux_sym_5701.aux_sym_387 (ih B₂) h3 le_rfl
    have h5 : aux_sym_5701 20 (1000200 * (n + 1) + 1000100) δ B₁ := aux_sym_5701.mono h1 (by omega)
    rw [eB]
    exact aux_sym_5701.mono (aux_sym_5701.add (aux_sym_5701.mul (aux_sym_5701.mono h5 (Nat.le_succ _)) (aux_sym_5701.aux_decl_289 h4 (by norm_num) (by norm_num)) (by norm_num)) (aux_sym_5701.mono (aux_sym_5701.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem aux_sym_5928 (aux_sym_9559 : AuxNs2186.Y.mvpolyCoeffEvalDef_2) (aux_sym_10253 : AuxNs2186.Y.linearMapEvalIUnionDef) : AuxNs2186.Y.auxDef_10081 := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := aux_sym_9559 v w
  obtain ⟨c₁, b₁, h₁⟩ := aux_sym_10253
  refine ⟨fun s => aux_sym_8252 c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X aux_sym_8599 => ?_⟩
  · have n1 : aux_sym_5701 21 1 s 250 := aux_sym_5701.aux_sym_373 (j := 0) (by norm_num) (by norm_num)
    have aux_sym_6544 : aux_sym_5701 21 2 s (250 * 250) := aux_sym_5701.mul n1 n1 (by norm_num)
    have aux_sym_1186 : aux_sym_5701 21 3 s (250 * 250 * 250) := aux_sym_5701.mul aux_sym_6544 (aux_sym_5701.mono n1 (by norm_num)) (by norm_num)
    have s2 : aux_sym_5701 21 3 s (s + 1 + 1) := aux_sym_5701.mono (aux_sym_5701.aux_decl_289 (aux_sym_5701.aux_decl_289 (aux_sym_5701.aux_decl_256 (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : aux_sym_5701 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (aux_sym_5701.mul aux_sym_1186 s2 (by norm_num))
    exact aux_sym_5701.mono (aux_sym_5701.aux_decl_214 (aux_le_lem_9101 b₁ b₂ (s + 1) s) (aux_sym_5701.aux_decl_256 le_rfl) hb (by norm_num)) (by norm_num)
  · exact aux_sym_6283 (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => aux_decl_403 t (h₂ δ k N hδ t ht)) (s + 1) s hN X aux_sym_8599
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end AuxNs2186.AuxNs1831.Y
