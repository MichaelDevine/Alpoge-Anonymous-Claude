module

public import Proofs.Measure.MeasurePolyMatrixNeZero
public import Proofs.Measure.MeasurePolyTendstoExists
public import Proofs.Topology.TendstoNhdsFilterLe10

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs6303
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_13130 (c : AuxNs66 M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [nnreal_eq_lem_84, nnreal_eq_lem_84, nnreal_eq_lem_84, ← mul_smul, Nat.cast_mul]
theorem aux_eq_lem_3884 (c : AuxNs66 M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [nnreal_eq_lem_22, nnreal_eq_lem_22, nnreal_eq_lem_22, ← mul_smul, Nat.cast_mul]

def aux_decl_576 (Λ : AuxNs1460 K) (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) : M.Sub Unit :=
  𝔟.auxDef_6872 (aux_sym_439 (Λ.aux_sym_196 f s)) c

theorem aux_eq_lem_5363 {f : ℕ} {s : OnePoint K} {c c' : AuxNs66 M} (𝔟 : AuxNs4727 M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    aux_decl_576 Λ f s c' 𝔟 = aux_decl_576 Λ f s c 𝔟 := aux_eq_lem_8764 (aux_sym_8781 _) 𝔟 hz hz'

theorem aux_eq_lem_2610 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) :
    aux_decl_576 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = aux_decl_576 Λ f s c 𝔟 :=
  aux_eq_lem_5363 𝔟 (by simp [nnreal_eq_lem_84]) (by simp [nnreal_eq_lem_22])

theorem aux_eq_lem_8259 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) :
    aux_decl_576 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = aux_decl_576 Λ f s c 𝔟 := by
  rw [aux_decl_576, AuxNs4727.aux_lem_19983, Λ.aux_eq_lem_14833, aux_decl_576]

variable [Infinite K]

theorem aux_lem_477 (f k : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : ∃ h_step_20252 h', aux_sym_8690.gen Λ (f + k) h_step_20252 h' = aux_sym_8690.gen Λ f 𝔟 h ∧
    ∀ s c, aux_decl_576 Λ (f + k) s (c.smul (Λ.q ^ k)) h_step_20252 = aux_decl_576 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => aux_eq_lem_2610 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨h_step_20252, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨h_step_20252.pull Λ, (h_step_20252.aux_lem_3952 Λ).2.1.2 h', by rw [aux_sym_8690.aux_lem_31100 _ h', e], fun s c => ?_⟩
    rw [← e', ← aux_eq_lem_8259 (f + k) s]
    exact aux_eq_lem_5363 _ (by rw [aux_eq_lem_13130, pow_succ']) (by rw [aux_eq_lem_3884, pow_succ'])

def aux_sym_325 (Λ : AuxNs1460 K) (M : aux_sym_3844.{0} K) (j : ℕ) : Set (aux_sym_8690 Λ M) := {x | ∃ i 𝔟 h, x = aux_sym_8690.gen Λ (j + i) 𝔟 h}

theorem aux_mem_lem_540 (j : ℕ) (x : aux_sym_8690 Λ M) : x ∈ AuxStruct315.aux_decl_224 (aux_sym_325 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, aux_sym_3679⟩ := x.2 _ (half_pos hε)
  obtain ⟨h_step_20252, h', e, -⟩ := aux_lem_477 (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨aux_sym_8690.gen Λ f 𝔟 h, ⟨f, h_step_20252, h', e.symm⟩,
    ((aux_sym_8690.aux_iff_lem_1894 x (aux_sym_8690.gen Λ f 𝔟 h) _).2 aux_sym_3679).trans_lt (half_lt_self hε)⟩

private theorem aux_le_lem_5725 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    AuxStruct315.rel (aux_decl_576 Λ f s c 𝔟) (aux_decl_576 Λ f s c h_step_20252) ≤ AuxStruct315.rel (aux_sym_8690.gen Λ f 𝔟 h) (aux_sym_8690.gen Λ f h_step_20252 h') := by
  have le : aux_decl_576 Λ f s c (𝔟.aux_decl_208 h_step_20252) ≤ aux_decl_576 Λ f s c 𝔟 ⊓ aux_decl_576 Λ f s c h_step_20252 :=
    le_inf (AuxNs4727.aux_le_lem_9353 c (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_left)) (AuxNs4727.aux_le_lem_9353 c (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_right))
  have := aux_sym_3844.aux_le_lem_1915 le
  rw [aux_decl_576, AuxNs4727.aux_eq_lem_5322 (aux_sym_8781 _)] at this
  rw [AuxStruct315.rel, AuxStruct315.rel, ← aux_sym_8690.aux_eq_lem_1029, aux_sym_8690.aux_eq_lem_5225, aux_sym_8690.aux_eq_lem_5225, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  rw [aux_decl_576, AuxNs4727.aux_eq_lem_5322 (aux_sym_8781 _), ← aux_decl_576]
  linarith

structure AuxNs5311 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) (F : aux_sym_8690 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (aux_sym_8690.gen Λ (j + i) 𝔟 h) = aux_decl_576 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem aux_exists_lem_559 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : ∃ F : aux_sym_8690 Λ M →o M.Sub Unit, AuxNs5311 j s c F := by
  let P : aux_sym_8690 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = aux_sym_8690.gen Λ (j + i) 𝔟 h ∧ S = aux_decl_576 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ h_step_20252 h', aux_sym_8690.gen Λ (j + i) 𝔟 h = aux_sym_8690.gen Λ (j + (i + k)) h_step_20252 h' ∧
      aux_decl_576 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = aux_decl_576 Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) h_step_20252 := by
    intro i 𝔟 h k
    obtain ⟨h_step_20252, h', e, e'⟩ := aux_lem_477 (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨h_step_20252, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact aux_eq_lem_5363 _ (by rw [aux_eq_lem_13130, pow_add, mul_comm]) (by rw [aux_eq_lem_3884, pow_add, mul_comm])
  refine (AuxStruct315.aux_eq_lem_9419 (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, h_step_20252, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨h_step_28521, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact aux_le_lem_5725 _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, aux_sym_3679⟩ := aux_mem_lem_540 j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, aux_sym_3679⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [aux_sym_8690.aux_eq_lem_5225, aux_sym_3844.aux_eq_lem_4150, aux_decl_576, AuxNs4727.aux_eq_lem_5322 (aux_sym_8781 _)]

theorem aux_eq_lem_7384 (j : ℕ) {L : Type*} [aux_sym_7861 L] {F G : aux_sym_8690 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (aux_sym_7955 : ∀ x, val (F x) = val x) (h_step_29469 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (aux_sym_8690.gen Λ (j + i) 𝔟 h) = G (aux_sym_8690.gen Λ (j + i) 𝔟 h)) (x : aux_sym_8690 Λ M) : F x = G x :=
  AuxStruct315.aux_eq_lem_7791 (aux_mem_lem_540 j) (AuxStruct315.aux_le_lem_4863 hF aux_sym_7955) (AuxStruct315.aux_le_lem_4863 hG h_step_29469)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem aux_eq_lem_1703 (f : ℕ) (S : M.Sub Unit) : aux_sym_8690.aux_sym_2745 Λ S = aux_sym_8690.gen Λ f (AuxNs4727.const S) (AuxNs4727.aux_eq_zero_lem_212 S).1 :=
  aux_sym_8690.ext fun _ => (AuxNs4727.aux_eq_lem_3140 S _).symm

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c : AuxNs66 M} {F : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

theorem aux_le_lem_9037 (x y : aux_sym_8690 Λ M) : AuxStruct315.aux_decl_247 (F x) (F y) ≤ AuxStruct315.aux_decl_247 x y := AuxStruct315.aux_le_lem_4863 F.mono hF.val x y

theorem top : F ⊤ = ⊤ := aux_sym_7861.aux_eq_lem_10454 ((hF.val ⊤).trans aux_sym_8690.aux_sym_10508).ge

theorem aux_decl_417 : F ⊥ = ⊥ := aux_sym_6440.aux_eq_lem_5399 F hF.val

theorem aux_eq_lem_16574 (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : F (aux_sym_8690.gen Λ j 𝔟 h) = aux_decl_576 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (aux_eq_lem_2610 j s c 𝔟)

theorem aux_sym_2745 (S : M.Sub Unit) : F (aux_sym_8690.aux_sym_2745 Λ S) = c.aux_decl_958 Unit S := by
  rw [aux_eq_lem_1703 j, hF.aux_eq_lem_16574, aux_decl_576, AuxNs4727.aux_lem_15493 (aux_sym_8781 _)]

theorem aux_eq_lem_10215 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).aux_decl_958 Unit S = c.aux_decl_958 Unit S := by
  rw [← hF.aux_sym_2745, aux_eq_lem_1703 (j + i), hF.gen, aux_decl_576, AuxNs4727.aux_lem_15493 (aux_sym_8781 _)]

theorem aux_le_lem_7028 {A : M.Sub Unit} (hA : aux_sym_6440.AuxNs6352 c.z c.z' A) {x : aux_sym_8690 Λ M} (hx : x ≤ aux_sym_8690.aux_sym_2745 Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.aux_sym_2745 A).trans (c.aux_eq_lem_15472 hA))
end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
