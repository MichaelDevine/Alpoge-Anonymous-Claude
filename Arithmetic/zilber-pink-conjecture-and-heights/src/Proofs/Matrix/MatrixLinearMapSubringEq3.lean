import Proofs.Matrix.MatrixSubmoduleIdealEq
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe2
import Proofs.Galois.GaloisNumberFieldMatrix2
import Proofs.Matrix.MatrixComplexSum

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
variable {g r M : ℕ}

@[simp] theorem aux_eq_lem_14550 (η : AuxStruct24 g) (i : Fin g) : aux_decl_220 (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [aux_decl_220, aux_sym_7858]
@[simp] theorem aux_eq_lem_6290 (η : AuxStruct24 g) (i : Fin g) : aux_decl_220 (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [aux_decl_220, aux_sym_7858]
@[simp] theorem aux_eq_zero_lem_1244 (η : AuxStruct24 g) (i : Fin r) : aux_decl_220 η (.inl (Fin.natAdd g i)) = 0 := by simp [aux_decl_220, aux_sym_7858]
@[simp] theorem aux_eq_zero_lem_2056 (η : AuxStruct24 g) (i : Fin r) : aux_decl_220 η (.inr (Fin.natAdd g i)) = 0 := by simp [aux_decl_220, aux_sym_7858]
theorem aux_lem_32633 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem aux_eq_lem_3988 {α : Type} {a b : aux_sym_6975 (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def linearMapDef_66 (r : ℕ) : AuxStruct24 g →ₗ[ℤ] AuxStruct24 (g + r) where
  toFun := aux_decl_220
  map_add' a b := aux_eq_lem_3988 (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := aux_eq_lem_3988 (by simp) (by simp) (by simp) (by simp)
theorem aux_eq_lem_14170 (a b : AuxStruct24 g) : aux_decl_220 (r := r) (a + b) = aux_decl_220 a + aux_decl_220 b := (linearMapDef_66 r).map_add a b
theorem aux_eq_lem_2012 (k : ℤ) (a : AuxStruct24 g) : aux_decl_220 (r := r) (k • a) = k • aux_decl_220 a := (linearMapDef_66 r).map_smul k a
def up (m : Fin r → ℤ) : AuxStruct24 (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def aux_sym_297 (a : AuxStruct24 (g + r)) : AuxStruct24 g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem aux_decl_758 (a : AuxStruct24 (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + aux_decl_220 (aux_sym_297 a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  aux_eq_lem_3988 (by simp [up, aux_sym_297, low, Pi.single_apply, aux_lem_32633]) (by simp [up, aux_sym_297, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem sum_eq_lem_739 (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  aux_eq_lem_3988 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def aux_sym_5312 (o : aux_sym_6554 r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem aux_lem_9567 (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (o : aux_sym_6554 r) (c : aux_sym_6119 g M) :
    aux_sym_2578 (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (aux_sym_5312 o) + (4 * L : ℤ) • aux_decl_220 fun i => ((c i : ℕ) : ℤ)) =
      F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [aux_sym_2578, F.aux_sym_138, aux_sym_2832.co.eq_1 M T (o, c)]
  congr 2
  refine aux_eq_lem_3988 (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, aux_sym_5312]
    | some p =>
      simp only [up, aux_sym_5312, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, aux_eq_zero_lem_2056, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem aux_eq_lem_3701 {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (a : AuxStruct24 (g + r)) :
    aux_sym_2578 (q * L) c₀ T ((q : ℤ) • a) = aux_sym_2578 L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [aux_sym_2578, aux_sym_2578]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem aux_lem_12192 {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F} (S : SumStruct3 h ζ u) {c : F} (c0 : c ≠ 0) :
    SumStruct3 h ζ fun a => c * u a :=
  ⟨aux_sym_6397.aux_lem_15725 S.pure c, fun a => by rw [S.even], fun a n => by rw [S.aux_sym_5201, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.aux_sym_4782 a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem aux_lem_6276 (aux_sym_4960 : auxDef_1105) {L : ℕ} (hL : 0 < L) (c₀ : aux_sym_6119 g M) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (n0 : aux_sym_2832.co M T (none, c₀) ≠ 0) : SumStruct3 (2 * (L : ℤ)) (aux_sym_10798 (2 * L)) (aux_sym_2578 L c₀ T) := by
  have S := aux_sym_4960 g r (2 * L) (by omega) T hT
  have e : aux_sym_2578 L c₀ T = fun a => (aux_sym_2832.co M T (none, c₀))⁻¹ * aux_sym_376 T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [aux_sym_2578, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact aux_lem_12192 S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F}
theorem aux_eq_lem_6247 (S : SumStruct3 h ζ u) (j : Fin r) (k : ℤ) (a : AuxStruct24 (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * aux_sym_251 (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * aux_sym_251 (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.aux_sym_7340]
      congr 2; rw [aux_sym_6397.aux_eq_lem_2747, aux_sym_6397.aux_eq_lem_12349, aux_sym_6397.aux_eq_zero_lem_2045]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.aux_sym_7340, aux_sym_6397.aux_eq_lem_2747, aux_sym_6397.aux_eq_lem_12349, aux_sym_6397.aux_eq_zero_lem_2045, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem aux_eq_lem_8350 (S : SumStruct3 h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : AuxStruct24 (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, aux_eq_lem_6247 S, hn, ← mul_assoc, ← S.pure.aux_sym_7340,
      mul_assoc d, ← mul_add]⟩
end

theorem aux_decl_234 (aux_sym_4960 : auxDef_1105) (tr : aux_sym_10769) : ∃ e : ℕ, ∀ g r M (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, aux_sym_2578 (M * L) c₀ T a ∈ A) →
    (∀ k, aux_sym_10798 (2 * (M * L)) k ∈ A ∧ ν (aux_sym_10798 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (aux_sym_6975 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : AuxStruct24 (g + r), ∃ m : AuxStruct24 g, ν (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) ≠ 0) →
    (∀ c, ν (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) ≤ B) →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c)) → ∀ (a : AuxStruct24 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (aux_sym_2578 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : AuxStruct24 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB aux_sym_9707 aux_sym_5491 mul aux_sym_9805 nz aux_sym_10764 ⟨U, ⟨⟨U₀, aux_sym_4540, aux_sym_9513⟩, aux_sym_8256⟩, lo⟩ a n hn
  have aux_sym_7933 : 0 < M * L := Nat.mul_pos hM hL
  have S := aux_lem_6276 aux_sym_4960 aux_sym_7933 c₀ hT n0
  have co := aux_lem_9567 hM hL c₀ T
  generalize aux_sym_2578 (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have h_step_2231 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : AuxStruct24 (g + r) → Γ := fun a => ν (u a)
  have aux_sym_7081 : ∀ {a b k}, u a = aux_sym_10798 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (aux_sym_5491 k).1 _ (aux_sym_9707 b), (aux_sym_5491 k).2, one_mul]
  have red : ∀ (a : AuxStruct24 (g + r)) (m : AuxStruct24 g), ∃ c : aux_sym_6975 g → Fin 4, φ (a + l • aux_decl_220 m) = φ (a + l • aux_decl_220 fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (aux_sym_7081 (S.aux_sym_5201 _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, aux_eq_lem_14170, aux_eq_lem_2012]; module
  choose cm aux_sym_7610 using fun a : AuxStruct24 (g + r) => Finite.exists_max fun c : aux_sym_6975 g → Fin 4 => φ (a + l • aux_decl_220 fun i => ((c i : ℕ) : ℤ))
  let ψ : AuxStruct24 (g + r) → Γ := fun a => φ (a + l • aux_decl_220 fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : AuxStruct24 (g + r)) (m : AuxStruct24 g), φ (a + l • aux_decl_220 m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (aux_sym_7610 a c)
  have aux_sym_7842 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show aux_decl_220 (r := r) (0 : AuxStruct24 g) = 0 from (linearMapDef_66 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (aux_sym_5312 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := aux_sym_10764 (o, fun i => ⟨q * cm ((-(4 * l)) • up (aux_sym_5312 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [h_step_2231, mul_smul, ← aux_eq_lem_2012, ← h_step_2231]
    rfl
  have aux_sym_6643 : (-(4 * l)) • up (g := g) (aux_sym_5312 (none : aux_sym_6554 r)) = 0 :=
    aux_eq_lem_3988 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, aux_sym_5312])
  obtain ⟨-, t2, aux_sym_9222, aux_sym_8421⟩ := tr _ _ Γ (l • linearMapDef_66 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have aux_sym_3185 : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (aux_sym_9707 a) (aux_sym_9707 b)) (aux_sym_9707 c)) (aux_sym_9707 d), by
          rw [mul _ (mul_mem (mul_mem (aux_sym_9707 a) (aux_sym_9707 b)) (aux_sym_9707 c)) _ (aux_sym_9707 d), mul _ (mul_mem (aux_sym_9707 a) (aux_sym_9707 b)) _ (aux_sym_9707 c),
            mul _ (aux_sym_9707 a) _ (aux_sym_9707 b)]⟩
      obtain ⟨i, hi⟩ := aux_sym_9805 _ (aux_sym_3185 a b c d).1 _ (fun i => mul_mem (aux_sym_5491 _).1 (aux_sym_3185 _ _ _ _).1) (S.aux_sym_4782 a b c d y h)
      rw [(aux_sym_3185 _ _ _ _).2, mul _ (aux_sym_5491 _).1 _ (aux_sym_3185 _ _ _ _).1, (aux_sym_5491 _).2, one_mul, (aux_sym_3185 _ _ _ _).2, mul_smul] at hi
      exact ⟨aux_sym_106 i, hi⟩, le, fun a => ⟨_, rfl⟩, aux_sym_6643 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := aux_sym_4540.2 m
      choose k hk using h
      have := lo _ (aux_sym_9513 c hc)
      rw [← co, aux_sym_6643, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • aux_decl_220 _
      rw [← aux_eq_lem_2012, ← aux_eq_lem_2012, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have aux_sym_7014 : 1 ≤ K * B := one_le_mul hK hB
  have aux_sym_1102 : ∀ o, ψ ((-(4 * l)) • up (aux_sym_5312 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (aux_sym_5312 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ aux_sym_7014)), by
      obtain ⟨c, hc⟩ := aux_sym_8256 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((aux_sym_7842 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • aux_decl_220 _ = _
      rw [aux_eq_lem_2012, ← hl']; module⟩
  have e1 : ∀ i : Fin r, aux_sym_5312 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [aux_sym_5312, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (aux_sym_5312 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine aux_eq_lem_3988 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, aux_sym_5312, a1, h.ne]
    · simp [up, aux_sym_5312, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := aux_sym_8421 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ aux_sym_7014)) (fun i => e1 i ▸ aux_sym_1102 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ aux_sym_1102 _
      · rw [add_comm]; exact e2 i' i h ▸ aux_sym_1102 _) (by simpa [hN'] using hn)
  have aux_sym_2418 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [sum_eq_lem_739 fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [aux_sym_2418] at s1 s2
  have sh : ∀ m : AuxStruct24 g, φ (N • a + l • aux_decl_220 m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • aux_decl_220 m) := fun m => by
    obtain ⟨k, hk⟩ := aux_eq_lem_8350 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • aux_decl_220 m + (2 * (2 * l)) • aux_decl_220 (aux_sym_297 a))
    refine Eq.trans (congrArg φ ?_) ((aux_sym_7081 hk).trans (aux_sym_7081 (S.aux_sym_5201 _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', aux_decl_758 a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨aux_sym_7098, aux_sym_9858⟩ := aux_sym_9222 a N
  have aux_sym_3759 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ aux_sym_7014 ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_3759
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(aux_sym_7842 a).trans (le_of_pow_le_pow_left₀ aux_sym_3759 zero_le' (aux_sym_7098.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' aux_sym_3759).1 (s2.trans ((mul_le_mul' le_rfl aux_sym_9858).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl

theorem aux_eq_lem_2448 {l : ℕ} (hl : 0 < l) (k : ℤ) : aux_sym_10798 (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [AuxNs2418.aux_eq_lem_9779, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (AuxNs2418.aux_lem_30912 (by positivity)).pow_eq_one, _root_.one_zpow]

theorem aux_sym_10943 (aux_sym_4960 : auxDef_1105) (tr : aux_sym_10769) : ∃ e : ℕ, ∀ g r M (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) ≤ B) →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c)) → ∀ (a : AuxStruct24 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (aux_sym_2578 (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : AuxStruct24 g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := by
  obtain ⟨e, h⟩ := aux_decl_234 aux_sym_4960 tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have aux_sym_7933 : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, aux_eq_lem_2448 aux_sym_7933, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (aux_lem_6276 aux_sym_4960 aux_sym_7933 c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [aux_eq_lem_2012, ← mul_smul, mul_comm _ (2 : ℤ)])⟩

theorem sum_lem_19 {a : AuxStruct24 (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem aux_lem_27878 (aux_sym_4960 : auxDef_1105) (tr : aux_sym_10769) : complexSumDef_35 := by
  obtain ⟨e, h⟩ := aux_sym_10943 aux_sym_4960 tr
  refine ⟨e, fun g r M c₀ h_step_504 hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ h_step_504) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (sum_lem_19 M ha)).1
  rwa [aux_eq_lem_3701 hM, v2, inv_one, one_pow, mul_one] at this

end aux_sym_2832.aux_sym_7288.K
