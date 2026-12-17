module

public import Proofs.ZMod.ZmodLt

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544.AuxNs413

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D] (L : AuxNs4832 S D)

theorem aux_eq_lem_8402 (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : aux_sym_102 P j a T = aux_sym_102 P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold aux_sym_102
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem aux_eq_lem_11543 (j : ℕ) (ω : aux_sym_1797) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - aux_sym_102 S.P j (L.aux_sym_7132 j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - aux_sym_102 S.P j (L.aux_sym_7132 j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, AuxNs362.aux_eq_lem_2650, sub_self, Int.zero_emod]
  simp only [AuxNs4832.T]
  exact Int.mul_ediv_cancel' hd

theorem aux_eq_lem_5422 (ω ω' : aux_sym_1797) (c : D) (i : ℕ)
    (h : ∀ l < i, aux_sym_102 S.P l (L.aux_sym_7132 l ω c) (L.T l ω c) = aux_sym_102 S.P l (L.aux_sym_7132 l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := aux_eq_lem_11543 L i ω c
    have e2 := aux_eq_lem_11543 L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem aux_iff_lem_792 (k : ℕ) (ω ω' : aux_sym_1797) (c : D) :
    L.aux_sym_81 k ω c = L.aux_sym_81 k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ h_step_19949 : aux_sym_1797, L.aux_sym_81 k h_step_19949 c = ((L.T 0 h_step_19949 c : ℤ) : ZMod (S.P ^ k)) := fun h_step_19949 => by
    simp [AuxNs4832.aux_sym_81, zmodDef_91, AuxNs4832.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem aux_iff_lem_578 (l : ℕ) (ω ω' : aux_sym_1797) (c : D) (ha : L.aux_sym_7132 l ω c = L.aux_sym_7132 l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : aux_sym_6061 l * aux_sym_6061 l = 1 := by
    unfold aux_sym_6061
    rw [← mul_pow]
    norm_num
  simp only [AuxNs4832.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.aux_sym_7132 l ω' c) h).mul_left (aux_sym_6061 l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (aux_sym_6061 l)).add_left (L.aux_sym_7132 l ω' c)

theorem aux_lem_10669 (j : ℕ) (hj : j < S.r) :
    auxDef_10189 (fun ω => (L.aux_sym_81 (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.aux_sym_7132 l ω c = L.aux_sym_7132 l ω' c := fun l => by simp only [AuxNs4832.aux_sym_7132, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (aux_iff_lem_578 L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have h_step_24235 : ∀ l < j + 1,
      aux_sym_102 S.P l (L.aux_sym_7132 l ω' c) (L.T l ω' c) = aux_sym_102 S.P l (L.aux_sym_7132 l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact aux_eq_lem_8402 _ _ _ _ _ (hT l (by omega)).symm
  rw [aux_iff_lem_792 L, aux_eq_lem_5422 L ω' ω c (j + 1) h_step_24235]
  exact dvd_mul_right _ _

theorem aux_lem_6080 (j : ℕ) (hj : j < S.r) :
    auxDef_10189 (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.aux_sym_81 (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.aux_sym_7132 l ω c = L.aux_sym_7132 l ω' c := fun l => by simp only [AuxNs4832.aux_sym_7132, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (aux_iff_lem_792 L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have h_step_24235 : ∀ l' < m,
            aux_sym_102 S.P l' (L.aux_sym_7132 l' ω' c) (L.T l' ω' c) = aux_sym_102 S.P l' (L.aux_sym_7132 l' ω c) (L.T l' ω c) := by
          intro l' h_step_1859
          rw [ha l']
          exact aux_eq_lem_8402 _ _ _ _ _ (ih' l' h_step_1859).symm
        rw [aux_eq_lem_5422 L ω' ω c m h_step_24235] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (aux_iff_lem_578 L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end aux_sym_10207.aux_sym_141.AuxNs5544.AuxNs413
