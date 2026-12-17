module
public import Proofs.Measure.MeasurePolyMatrixNeZero3
public import Proofs.Measure.MeasurePolyTendstoExists2
public import Proofs.Topology.TendstoNhdsFilterLe25

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs6303
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_13130 (c : AuxNs66 M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [nnreal_eq_lem_84, nnreal_eq_lem_84, nnreal_eq_lem_84, smul_smul, Nat.cast_mul]
theorem aux_eq_lem_3884 (c : AuxNs66 M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [nnreal_eq_lem_22, nnreal_eq_lem_22, nnreal_eq_lem_22, smul_smul, Nat.cast_mul]

def aux_decl_576 (Λ : AuxNs1460 K) (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) : M.Sub Unit :=
  𝔟.auxDef_6872 (aux_sym_439 (Λ.aux_sym_196 f s)) c

theorem aux_eq_lem_5363 {f : ℕ} {s : OnePoint K} {c c' : AuxNs66 M} (𝔟 : AuxNs4727 M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    aux_decl_576 Λ f s c' 𝔟 = aux_decl_576 Λ f s c 𝔟 := aux_eq_lem_8764 (aux_sym_8781 _) 𝔟 hz hz'

theorem aux_eq_lem_2610 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) :
    aux_decl_576 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = aux_decl_576 Λ f s c 𝔟 := aux_eq_lem_5363 𝔟 (by simp [nnreal_eq_lem_84]) (by simp [nnreal_eq_lem_22])

theorem aux_eq_lem_8259 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) :
    aux_decl_576 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = aux_decl_576 Λ f s c 𝔟 := by
  unfold aux_decl_576
  rw [AuxNs4727.aux_lem_19983, AuxNs1460.aux_eq_lem_14833]

private theorem aux_eq_lem_6870 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) (𝔟 : AuxNs4727 M) : val (aux_decl_576 Λ f s c 𝔟) = 𝔟.aux_sym_332 :=
  (aux_sym_3844.aux_eq_lem_4150 _).trans (AuxNs4727.aux_eq_lem_5322 (aux_sym_8781 _) 𝔟 c)

variable [Infinite K]

private theorem aux_le_lem_5725 (f : ℕ) (s : OnePoint K) (c : AuxNs66 M) {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    AuxStruct315.rel (aux_decl_576 Λ f s c 𝔟) (aux_decl_576 Λ f s c h_step_20252) ≤ AuxStruct315.rel (aux_sym_8690.gen Λ f 𝔟 h) (aux_sym_8690.gen Λ f h_step_20252 h') := by
  have aux_sym_6589 := AuxStruct315.aux_sym_5520 (le_inf (AuxNs4727.aux_le_lem_9353 c (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_left))
    (AuxNs4727.aux_le_lem_9353 c (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_right)) :
    aux_decl_576 Λ f s c (𝔟.aux_decl_208 h_step_20252) ≤ aux_decl_576 Λ f s c 𝔟 ⊓ aux_decl_576 Λ f s c h_step_20252)
  rw [aux_eq_lem_6870] at aux_sym_6589
  rw [AuxStruct315.rel, AuxStruct315.rel, ← aux_sym_8690.aux_eq_lem_1029, aux_sym_8690.aux_eq_lem_5225, aux_sym_8690.aux_eq_lem_5225, aux_eq_lem_6870]
  linarith

theorem aux_lem_477 (f k : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : ∃ h_step_20252 h', aux_sym_8690.gen Λ (f + k) h_step_20252 h' = aux_sym_8690.gen Λ f 𝔟 h ∧
    ∀ s c, aux_decl_576 Λ (f + k) s (c.smul (Λ.q ^ k)) h_step_20252 = aux_decl_576 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => aux_eq_lem_2610 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨h_step_20252, h', hg, ht⟩ := ih
    refine ⟨h_step_20252.pull Λ, (h_step_20252.aux_lem_3952 Λ).2.1.2 h', (aux_sym_8690.aux_lem_31100 (f + k) h').trans hg, fun s c => ?_⟩
    refine ((aux_eq_lem_5363 _ ?_ ?_).trans (aux_eq_lem_8259 (f + k) s (c.smul (Λ.q ^ k)) h_step_20252)).trans (ht s c) <;>
      simp only [aux_eq_lem_13130, aux_eq_lem_3884, pow_succ']

private theorem aux_eq_lem_1564 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) {i m : ℕ} (hm : i ≤ m) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    ∃ 𝔞 ha, aux_sym_8690.gen Λ (j + m) 𝔞 ha = aux_sym_8690.gen Λ (j + i) 𝔟 h ∧
      aux_decl_576 Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = aux_decl_576 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := aux_lem_477 (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact aux_eq_lem_5363 _ (by rw [aux_eq_lem_13130, ← pow_add, Nat.add_comm k i])
    (by rw [aux_eq_lem_3884, ← pow_add, Nat.add_comm k i])

def aux_sym_325 (Λ : AuxNs1460 K) (M : aux_sym_3844.{0} K) (j : ℕ) : Set (aux_sym_8690 Λ M) := {x | ∃ i 𝔟 h, x = aux_sym_8690.gen Λ (j + i) 𝔟 h}

theorem aux_mem_lem_540 (j : ℕ) (x : aux_sym_8690 Λ M) : x ∈ AuxStruct315.aux_decl_224 (aux_sym_325 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨h_step_20252, h', he, -⟩ := aux_lem_477 (Λ := Λ) f j 𝔟 h
  have aux_sym_3679 : AuxStruct315.aux_decl_247 x (aux_sym_8690.gen Λ f 𝔟 h) ≤ ε / 2 := (aux_sym_8690.aux_iff_lem_1894 _ _ _).2 hn
  refine ⟨_, ⟨f, h_step_20252, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure AuxNs5311 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) (F : aux_sym_8690 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (aux_sym_8690.gen Λ (j + i) 𝔟 h) = aux_decl_576 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem aux_exists_lem_559 (j : ℕ) (s : OnePoint K) (c : AuxNs66 M) : ∃ F : aux_sym_8690 Λ M →o M.Sub Unit, AuxNs5311 j s c F := by
  let P : aux_sym_8690 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = aux_sym_8690.gen Λ (j + i) 𝔟 h ∧ S = aux_decl_576 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → AuxStruct315.rel a' b' ≤ AuxStruct315.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', h_step_20252, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := aux_eq_lem_1564 (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨h_step_20713, ha', aux_sym_4305, h_step_11456⟩ := aux_eq_lem_1564 (Λ := Λ) j s c (le_max_right i i') h_step_20252 h'
    rw [← ga, ← aux_sym_4305, ← ta, ← h_step_11456]
    exact aux_le_lem_5725 _ _ _ ha ha'
  have dense : ∀ a, a ∈ AuxStruct315.aux_decl_224 {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := aux_mem_lem_540 j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [aux_eq_lem_6870, aux_sym_8690.aux_eq_lem_5225]
  obtain ⟨F, hP, aux_sym_6589⟩ := AuxStruct315.aux_eq_lem_9419 short dense val_eq
  exact ⟨F, ⟨aux_sym_6589, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem aux_eq_lem_7384 (j : ℕ) {L : Type*} [aux_sym_7861 L] {F G : aux_sym_8690 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (aux_sym_7955 : ∀ x, val (F x) = val x) (h_step_29469 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (aux_sym_8690.gen Λ (j + i) 𝔟 h) = G (aux_sym_8690.gen Λ (j + i) 𝔟 h)) (x : aux_sym_8690 Λ M) : F x = G x := by
  refine AuxStruct315.aux_eq_lem_7791 (aux_mem_lem_540 j) (f := F) (g := G)
    (AuxStruct315.aux_le_lem_8386 hF fun a b _ => by rw [aux_sym_7955, aux_sym_7955])
    (AuxStruct315.aux_le_lem_8386 hG fun a b _ => by rw [h_step_29469, h_step_29469]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem aux_eq_lem_1703 (f : ℕ) (S : M.Sub Unit) : aux_sym_8690.aux_sym_2745 Λ S = aux_sym_8690.gen Λ f (AuxNs4727.const S) (AuxNs4727.aux_eq_zero_lem_212 S).1 :=
  aux_sym_8690.ext fun _ => (AuxNs4727.aux_eq_lem_3140 S _).symm

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c : AuxNs66 M} {F : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

theorem aux_le_lem_9037 (x y : aux_sym_8690 Λ M) : AuxStruct315.aux_decl_247 (F x) (F y) ≤ AuxStruct315.aux_decl_247 x y :=
  AuxStruct315.aux_le_lem_8386 F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := aux_sym_7861.aux_eq_lem_10454 (by rw [hF.val, aux_sym_3844.aux_sym_10508, ← aux_sym_8690.aux_sym_10508 (Λ := Λ)]; rfl)
theorem aux_decl_417 : F ⊥ = ⊥ := aux_sym_7861.aux_eq_lem_16269 ((hF.val ⊥).trans_le (aux_sym_7861.val_bot (L := aux_sym_8690 Λ M)).le)

theorem aux_eq_lem_16574 (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : F (aux_sym_8690.gen Λ j 𝔟 h) = aux_decl_576 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (aux_eq_lem_2610 j s c 𝔟)

theorem aux_sym_2745 (S : M.Sub Unit) : F (aux_sym_8690.aux_sym_2745 Λ S) = c.aux_decl_958 Unit S := by
  rw [aux_eq_lem_1703 j S, hF.aux_eq_lem_16574]
  exact AuxNs4727.aux_lem_15493 (aux_sym_8781 _) c S

theorem aux_eq_lem_10215 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).aux_decl_958 Unit S = c.aux_decl_958 Unit S := by
  have e := hF.gen i (AuxNs4727.const S) (AuxNs4727.aux_eq_zero_lem_212 S).1
  rw [← aux_eq_lem_1703, hF.aux_sym_2745] at e
  exact (AuxNs4727.aux_lem_15493 (aux_sym_8781 _) _ S).symm.trans e.symm

theorem aux_le_lem_7028 {A : M.Sub Unit} (hA : aux_sym_6440.AuxNs6352 c.z c.z' A) {x : aux_sym_8690 Λ M} (hx : x ≤ aux_sym_8690.aux_sym_2745 Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.aux_sym_2745, c.aux_eq_lem_15472 hA])
end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
