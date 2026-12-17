module
public import Proofs.ZMod.ZmodDefs

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

theorem aux_eq_lem_16287 : L.aux_sym_7269 L.n = aux_sym_1850 L.Z := by
  simp [aux_sym_7269, auxDef_10203]

theorem aux_eq_lem_11650 {k : ℕ} (hk : k < L.n) (ω : aux_sym_1797) :
    L.aux_sym_7269 k ω = (((aux_sym_1850 (L.X k) ω + (L.s : ℤ) * L.aux_sym_7269 (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [aux_sym_7269, h, auxDef_10203]
  rw [h']

theorem aux_le_lem_624 {k : ℕ} (hk : k ≤ L.n) (ω : aux_sym_1797) : 0 ≤ L.aux_sym_7269 k ω ∧ L.aux_sym_7269 k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.aux_eq_lem_11650 h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.aux_eq_lem_16287]
    simp only [aux_sym_1850, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem aux_eq_lem_1016 {j : ℕ} (hj : j ≤ L.n) {ω ω' : aux_sym_1797}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (aux_sym_5944 : L.Z ω = L.Z ω') :
    L.auxDef_10203 j ω = L.auxDef_10203 j ω' := by
  induction j with
  | zero => simp [auxDef_10203, aux_sym_1850, aux_sym_5944]
  | succ j ih =>
    simp only [auxDef_10203, aux_sym_1850]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem aux_eq_lem_4023 (top : aux_sym_1797 → ℤ) : L.small top L.n = top := by
  simp [small, auxDef_10113]

theorem aux_lem_434 (top : aux_sym_1797 → ℤ) {k : ℕ} (hk : k < L.n) (ω : aux_sym_1797) :
    L.small top k ω =
      (((aux_sym_1850 (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.aux_sym_10933 k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, auxDef_10113]
  rw [h']

theorem aux_le_lem_7787 (top : aux_sym_1797 → ℤ) {k : ℕ} (hk : k < L.n) (ω : aux_sym_1797) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.aux_sym_10933 k := by
  rw [L.aux_lem_434 top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem aux_le_lem_4391 {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : aux_sym_1797) :
    0 ≤ L.aux_sym_6888 c ω ∧ L.aux_sym_6888 c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ aux_sym_1850 L.R ω := Int.natCast_nonneg _
  have h1 : aux_sym_1850 L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [aux_sym_1850]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [aux_sym_6888] <;> omega

theorem aux_eq_lem_14075 (top : aux_sym_1797 → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : aux_sym_1797}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.auxDef_10113 top j ω = L.auxDef_10113 top j ω' := by
  induction j with
  | zero => simp [auxDef_10113, ht]
  | succ j ih =>
    simp only [auxDef_10113, aux_sym_1850]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem aux_le_lem_654 {k : ℕ} (hk : k ≤ L.n) :
    auxDef_10189 (L.aux_sym_7269 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.aux_eq_lem_1016 (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem aux_le_lem_7384 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    auxDef_10189 (L.small (L.aux_sym_6888 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.aux_eq_lem_14075 _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [aux_sym_6888, aux_sym_1850, hR]

def auxDef_11736 {k : ℕ} (hk : k < L.n) :=
  fun ω : aux_sym_1797 => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))

theorem aux_lem_15311 {k : ℕ} (hk : k < L.n) : AuxNs2909 (aux_sym_352 (L.X k) (L.auxDef_11736 hk)) := by
  have h := aux_sym_1069.aux_lem_17925 L.aux_sym_4795
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem aux_lem_26675 {k : ℕ} (hk : k < L.n) : AuxNs2909 (L.X k) := (aux_sym_3104.1 (L.aux_lem_15311 hk)).1

theorem aux_lem_16999 {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.auxDef_11736 hk) :=
  (aux_sym_3104.1 (L.aux_lem_15311 hk)).2.2

theorem aux_lem_3392 : AuxNs2909 L.Z :=
  aux_sym_1069.aux_sym_9113 (aux_sym_3104.1 L.aux_sym_4795).2.1

theorem aux_lem_5839 {Γ Δ Θ : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {C : aux_sym_1797 → Θ} (h : auxDef_10189 A B) (h' : auxDef_10189 B C) :
    auxDef_10189 A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem aux_le_lem_865 {k : ℕ} (hk : k < L.n) :
    auxDef_10189 (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.auxDef_11736 hk) := by
  intro ω ω' h
  simp only [auxDef_11736, Prod.mk.injEq] at h
  obtain ⟨hX, aux_sym_5944, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) aux_sym_5944
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem aux_le_lem_777 {k : ℕ} (hk : k < L.n) :
    auxDef_10189 (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.auxDef_11736 hk) := by
  intro ω ω' h
  simp only [auxDef_11736, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem aux_lem_15121 {k : ℕ} (hk : k < L.n) : Indep (L.X k) (aux_sym_4713 (L.M (k + 1)) (L.aux_sym_7269 (k + 1))) :=
  (L.aux_lem_16999 hk).mono (aux_sym_1069.aux_lem_22342 _)
    (aux_lem_5839 (aux_sym_1069.aux_lem_24822 (L.aux_sym_7269 (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (aux_lem_5839 (L.aux_le_lem_654 (by omega)) (L.aux_le_lem_865 hk)))

theorem aux_lem_14304 (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.aux_sym_6888 c) (k + 1)) :=
  (L.aux_lem_16999 hk).mono (aux_sym_1069.aux_lem_22342 _)
    (aux_lem_5839 (L.aux_le_lem_7384 c (by omega)) (L.aux_le_lem_777 hk))

theorem aux_eq_lem_11205 {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem aux_eq_lem_1090 (k : ℕ) : L.aux_sym_10933 k = L.u * L.M (k + 1) := by
  simp only [aux_sym_10933, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem aux_lem_958 (k : ℕ) : L.s ∣ L.aux_sym_10933 k := by
  simp only [s, aux_sym_10933]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.fld_2715
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end AuxNs1641
end aux_sym_9833
