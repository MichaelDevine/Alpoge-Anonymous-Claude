module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
namespace ZmodFinsetNs9
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem aux_eq_lem_9790 (v v' : O) : zmodDef_268 b m (v + v') = zmodDef_268 b m v + zmodDef_268 b m v' := by
  funext j
  simp [zmodDef_268]

theorem aux_eq_zero_lem_1771 (w : O) : zmodDef_268 b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [zmodDef_268, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem aux_eq_lem_2846 [NeZero m] (x : aux_sym_8728 D m) : zmodDef_268 b m (aux_sym_1850 b x) = x := by
  funext j
  simp only [zmodDef_268, aux_sym_1850]
  rw [Module.Basis.repr_sum_self]
  simp

theorem aux_eq_lem_13324 {v v' : O} (h : zmodDef_268 b m v = zmodDef_268 b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem aux_eq_lem_10341 (t : O) {v v' : O} (h : zmodDef_268 b m v = zmodDef_268 b m v') :
    zmodDef_268 b m (t * v) = zmodDef_268 b m (t * v') := by
  obtain ⟨w, rfl⟩ := aux_eq_lem_13324 b h
  rw [mul_add, mul_smul_comm, aux_eq_lem_9790, aux_eq_zero_lem_1771, add_zero]

def aux_decl_219 (t : O) (x : aux_sym_8728 D m) : aux_sym_8728 D m := zmodDef_268 b m (t * aux_sym_1850 b x)

theorem aux_eq_lem_881 [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    zmodDef_268 b m v = zmodDef_268 b m l + aux_decl_219 b t (zmodDef_268 b m v') := by
  rw [h, aux_eq_lem_9790]
  unfold aux_decl_219
  rw [aux_eq_lem_10341 b t (aux_eq_lem_2846 b (zmodDef_268 b m v')).symm]

theorem sum_le_of_finset_lem_44 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, aux_sym_297 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AuxNs325.aux_eq_zero_lem_490 (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (AuxNs325.aux_le_lem_2945 (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def auxDef_7495 (g : ℕ → aux_sym_8728 D m) : ℕ → aux_sym_8728 D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + aux_decl_219 b (a (n - (d + 1))) (auxDef_7495 g d)
      else g (n - (d + 1))

def auxDef_9863 (g : ℕ → aux_sym_8728 D m) (j : ℕ) : aux_sym_8728 D m := auxDef_7495 b n k a g (n - j)

theorem aux_eq_lem_877 (g : ℕ → aux_sym_8728 D m) : auxDef_9863 b n k a g n = g n := by
  simp [auxDef_9863, auxDef_7495]

theorem aux_eq_lem_5039 (g : ℕ → aux_sym_8728 D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    auxDef_9863 b n k a g j = g j + aux_decl_219 b (a j) (auxDef_9863 b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [auxDef_9863, e1, auxDef_7495, e2, ite_eq_left hkj]
  rfl

theorem aux_eq_lem_13565 (g : ℕ → aux_sym_8728 D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : auxDef_9863 b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [auxDef_9863, e1, auxDef_7495, e2, ite_eq_right hkj]

def auxDef_8911 (g : Fin (n + 1) → aux_sym_8728 D m) (j : ℕ) : aux_sym_8728 D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem aux_eq_lem_3706 (g : Fin (n + 1) → aux_sym_8728 D m) {j : ℕ} (hj : j < n + 1) : auxDef_8911 n g j = g ⟨j, hj⟩ := by
  simp [auxDef_8911, hj]

def aux_sym_9805 (g : Fin (n + 1) → aux_sym_8728 D m) : Fin (n + 1) → aux_sym_8728 D m := fun j => auxDef_9863 b n k a (auxDef_8911 n g) j

def auxDef_2597 (e : Fin (n + 1) → aux_sym_8728 D m) : Fin (n + 1) → aux_sym_8728 D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - aux_decl_219 b (a j) (auxDef_8911 n e (j + 1)) else e j

theorem aux_eq_lem_2466 (g : Fin (n + 1) → aux_sym_8728 D m) : auxDef_2597 b n k a (aux_sym_9805 b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [auxDef_2597, aux_sym_9805, Fin.val_mk]
  split_ifs with h
  · have h1 : auxDef_8911 n (aux_sym_9805 b n k a g) (j + 1) = auxDef_9863 b n k a (auxDef_8911 n g) (j + 1) := by
      rw [aux_eq_lem_3706 n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, aux_eq_lem_5039 b n k a _ h.1 h.2, aux_eq_lem_3706 n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [aux_eq_lem_13565 b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, aux_eq_lem_3706 n g hj]
    · obtain rfl : j = n := by omega
      rw [aux_eq_lem_877, aux_eq_lem_3706 _    g hj]

theorem aux_injective_lem_182 : Function.Injective (aux_sym_9805 b n k a (m := m)) :=
  Function.LeftInverse.injective (aux_eq_lem_2466 b n k a)

def auxDef_6637 [NeZero m] : (Fin (n + 1) → aux_sym_8728 D m) ≃ (Fin (n + 1) → aux_sym_8728 D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (aux_injective_lem_182 b n k a))

theorem sum_le_lem_102 [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → aux_sym_1797 → O) {F : aux_sym_1797 → (Fin (n + 1) → aux_sym_8728 D m)}
    (hF : AuxNs2909 F) (ε : Fin (n + 1) → ℝ)
    (h_step_46593 : ∀ j : Fin (n + 1), aux_sym_297 (fun ω => F ω j ≠ zmodDef_268 b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (aux_sym_8976 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → aux_sym_297 (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : aux_sym_1797 → (Fin (n + 1) → aux_sym_8728 D m), AuxNs2909 E ∧
      aux_sym_297 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ zmodDef_268 b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => auxDef_6637 b n k a (F ω), aux_sym_1069.aux_lem_17925 hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = zmodDef_268 b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → auxDef_9863 b n k a (auxDef_8911 n (F ω)) j = zmodDef_268 b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have aux_sym_11025 : k < n := by omega
      rw [show j = n by omega, aux_eq_lem_877, htop aux_sym_11025, aux_eq_lem_3706 n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have h_step_28428 : auxDef_8911 n (F ω) j = zmodDef_268 b m (ℓ j ω) := by
        rw [aux_eq_lem_3706 n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [aux_eq_lem_5039 b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), h_step_28428]
        exact (aux_eq_lem_881 b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [aux_eq_lem_13565 b n k a _ hkj hjn, h_step_28428, aux_sym_8976 j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ auxDef_6637 b n k a (F ω) j ≠ zmodDef_268 b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ zmodDef_268 b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, aux_sym_8036⟩
    by_contra hc
    push_neg at hc
    exact aux_sym_8036 (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (AuxNs325.aux_le_lem_3747 hsub) (le_trans (AuxNs325.aux_le_lem_2945 (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (sum_le_of_finset_lem_44 Finset.univ (fun j ω => F ω j ≠ zmodDef_268 b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => h_step_46593 j)
  · refine le_trans (sum_le_of_finset_lem_44 (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end ZmodFinsetNs9
end aux_sym_9833.Field
