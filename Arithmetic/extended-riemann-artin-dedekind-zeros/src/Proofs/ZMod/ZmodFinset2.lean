module
public import Proofs.ZMod.RingHomZmodLe
public import Proofs.ZMod.ZmodFinsetSumLe2

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

def zmodDef_27 {aux_sym_3604 : ℕ} (T : aux_sym_1797 → ZMod aux_sym_3604) (j : ℕ) : aux_sym_1797 → ℤ := if j < L.n then aux_sym_1850 (L.X j) else aux_sym_1850 T

def zmodDef_118 : aux_sym_1797 → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def zmodDef_36 : aux_sym_1797 → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))

theorem aux_lem_11111 : AuxNs2909 L.zmodDef_118 ∧ AuxNs2909 L.zmodDef_36 ∧ Indep L.zmodDef_118 L.zmodDef_36 :=
  aux_sym_3104.mp L.aux_sym_4795

theorem aux_lem_5337 {j : ℕ} (hj : j < L.n) : AuxNs2909 (L.X j) :=
  ((aux_iff_lem_1763 (E := fun k : Fin L.n => L.X k)).mp L.aux_lem_11111.1).1 ⟨j, hj⟩

theorem aux_lem_12450 : AuxNs2909 L.Z :=
  aux_sym_1069.aux_sym_9113 (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))) L.aux_lem_11111.2.1

theorem aux_lem_26393 : AuxNs2909 L.R :=
  aux_sym_1069.aux_sym_9113 (E' := fun ω => fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))
    (aux_sym_1069.aux_sym_10511 (E := L.Z) L.aux_lem_11111.2.1)

theorem aux_lem_9345 : AuxNs2909 (aux_sym_352 L.zmodDef_118 L.Z) :=
  aux_sym_3104.mpr ⟨L.aux_lem_11111.1, L.aux_lem_12450,
    L.aux_lem_11111.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem aux_lem_32980 : AuxNs2909 (aux_sym_352 L.zmodDef_118 L.R) :=
  aux_sym_3104.mpr ⟨L.aux_lem_11111.1, L.aux_lem_26393,
    L.aux_lem_11111.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def zmodDef_174 {aux_sym_3604 : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod aux_sym_3604 →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod aux_sym_3604) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_surjective_lem_23 {aux_sym_3604 : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.zmodDef_174 (aux_sym_3604 := aux_sym_3604) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [zmodDef_174, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem of_zmod_lem_90 {aux_sym_3604 : ℕ} [NeZero aux_sym_3604] (T : aux_sym_1797 → ZMod aux_sym_3604) (hT : AuxNs2909 (aux_sym_352 L.zmodDef_118 T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.zmodDef_27 T j) (auxDef_10455 (L.n + 1) (L.zmodDef_27 T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := AuxNs2909.comp hT (aux_lem_30302 (L.zmodDef_174 j hjn) (L.aux_surjective_lem_23 j hjn))
    have hI := (aux_sym_3104.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [zmodDef_27, if_pos hjn, aux_sym_1850]
      simp only [Function.comp, zmodDef_174, AddMonoidHom.coe_mk, ZeroHom.coe_mk, aux_sym_352, zmodDef_118] at h
      rw [h]
    · simp only [Function.comp, zmodDef_174, AddMonoidHom.coe_mk, ZeroHom.coe_mk, aux_sym_352, zmodDef_118,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [auxDef_10455, zmodDef_27]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [aux_sym_1850]
        rw [this]
      · rw [if_neg hlt]
        simp only [aux_sym_1850, h2]
  · have hloc : Loc (L.zmodDef_27 T j) := by
      simp only [zmodDef_27, if_neg hjn]
      exact Loc.comp (aux_sym_1069.aux_sym_10511 hT).1 (fun x : ZMod aux_sym_3604 => ((x.val : ℕ) : ℤ))
    exact (AuxNs325.aux_lem_29309 hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem aux_eq_lem_2366 : L.aux_sym_7269 L.n = aux_sym_1850 L.Z := by
  simp [aux_sym_7269, auxDef_10203]

theorem aux_eq_lem_11176 (top : aux_sym_1797 → ℤ) : L.small top L.n = top := by
  simp [small, auxDef_10113]

theorem aux_le_lem_2342 (k : ℕ) : (L.B₀ : ℝ) ≤ L.aux_sym_10933 k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem aux_lt_lem_1255 : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem aux_le_lem_1849 {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : aux_sym_1797 → (Fin (L.n + 1) → ZMod m), AuxNs2909 E ∧
      aux_sym_297 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ aux_sym_4713 m (L.auxDef_4538 k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_sum_le_lem_5 L.n k m hk (L.s : ℤ) 1 (L.zmodDef_27 L.Z) (L.auxDef_4538 k)
    (fun j => if j < L.n then (m : ℝ) / L.aux_sym_10933 j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.aux_sym_10933 j, inferInstance, L.X j, L.aux_lem_5337 hjn, by simp [zmodDef_27, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.aux_lem_12450, by simp [zmodDef_27, hjn], by simp [hjn]⟩)
    (fun j hj => L.of_zmod_lem_90 L.Z L.aux_lem_9345 hj)
    (fun j hj => by simp [auxDef_4538, zmodDef_27, hj, show j < L.n by omega])
    (fun aux_sym_11025 => by simp [auxDef_4538, zmodDef_27, show ¬ L.n < k by omega, aux_eq_lem_2366])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (AuxNs325.aux_eq_lem_4678 fun ω => ?_)) (L.aux_le_lem_6784 hjn)
      have e1 : L.auxDef_4538 k j = L.aux_sym_7269 j := by simp [auxDef_4538, show ¬ j < k by omega]
      have e2 : L.zmodDef_27 L.Z j = aux_sym_1850 (L.X j) := by simp [zmodDef_27, hjn]
      have aux_sym_7858 : (if j + 1 = L.n then (1 : ℤ) * L.auxDef_4538 k L.n ω else L.auxDef_4538 k (j + 1) ω) =
          L.aux_sym_7269 (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [auxDef_4538, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [auxDef_4538, show ¬ j + 1 < k by omega]
      rw [e1, e2, aux_sym_7858])
  refine ⟨E, h_step_50981, le_trans h_step_42209 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.aux_sym_10933 j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.aux_lt_lem_1255 (L.aux_le_lem_2342 j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem aux_le_lem_3146 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : aux_sym_1797 → (Fin (L.n + 1) → ZMod m), AuxNs2909 E ∧
      aux_sym_297 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ aux_sym_4713 m (L.auxDef_2327 c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_sum_le_lem_5 L.n k m hk (L.q₀ : ℤ) c (L.zmodDef_27 L.R) (L.auxDef_2327 c k)
    (fun j => if j < L.n then (m : ℝ) / L.aux_sym_10933 j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.aux_sym_10933 j, inferInstance, L.X j, L.aux_lem_5337 hjn, by simp [zmodDef_27, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.aux_lem_26393, by simp [zmodDef_27, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.of_zmod_lem_90 L.R L.aux_lem_32980 hj)
    (fun j hj => by simp [auxDef_2327, zmodDef_27, hj, show j < L.n by omega])
    (fun aux_sym_11025 => by simp [auxDef_2327, zmodDef_27, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (AuxNs325.aux_eq_lem_4678 fun ω => ?_)) (L.aux_le_lem_5651 hc hjn)
      have e1 : L.auxDef_2327 c k j = L.small (L.aux_sym_6888 c) j := by
        simp [auxDef_2327, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.zmodDef_27 L.R j = aux_sym_1850 (L.X j) := by simp [zmodDef_27, hjn]
      have aux_sym_7858 : (if j + 1 = L.n then c * L.auxDef_2327 c k L.n ω else L.auxDef_2327 c k (j + 1) ω) =
          L.small (L.aux_sym_6888 c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, aux_eq_lem_11176]
          simp [auxDef_2327, aux_sym_6888, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [auxDef_2327, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, aux_sym_7858])
  refine ⟨E, h_step_50981, le_trans h_step_42209 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.aux_sym_10933 i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.aux_lt_lem_1255 (L.aux_le_lem_2342 i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end AuxNs1641
end aux_sym_9833
