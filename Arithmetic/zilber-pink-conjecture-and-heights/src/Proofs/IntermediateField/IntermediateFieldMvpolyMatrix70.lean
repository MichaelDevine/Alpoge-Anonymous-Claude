import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.Norm.NormFinsetSumLe
import Proofs.Matrix.MatrixLinearMapSubringEq3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq87
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq20
set_option autoImplicit false
noncomputable section

section
namespace aux_sym_2832.aux_sym_6397
theorem aux_lem_11592 : aux_sym_7288.sumDef_168 := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have aux_sym_4613 : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have aux_sym_9722 : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have aux_sym_5201 : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact aux_sym_4613 _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact aux_sym_4613 _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact aux_sym_9722 _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have aux_sym_7933 : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 aux_sym_7933
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.aux_sym_4782 (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (aux_sym_4613 Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (aux_sym_9722 Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (aux_sym_9722 P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (aux_sym_9722 P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.aux_sym_4782 (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (aux_sym_4613 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (aux_sym_9722 (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (aux_sym_9722 (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ aux_sym_6360 c := aux_sym_1385 (Γ := Γ) ▸ (aux_sym_5371 one_ne_zero c0).2 c1
  have Q : aux_sym_6353 (fun a => aux_sym_6360 (ψ a)) (aux_sym_6360 c + aux_sym_6360 c) := ⟨add_nonneg cp cp,
    fun a => congrArg aux_sym_6360 (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [aux_lem_10854, h0, c0] using (aux_sym_5371 (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [aux_lem_10854, h0, c0] using (aux_sym_5371 (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have aux_sym_6327 : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' aux_sym_6327 le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' aux_sym_6327 le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n aux_sym_10729 h1 h2 hm => ?_⟩
  · rw [← aux_sym_5371 (h0 _) (by simp [h0, c0]), aux_lem_10854 (by simp [c0]) (h0 _), aux_lem_27474 c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, aux_sym_5201]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← aux_sym_5371 (by simp [h0]) (by simp [h0, c0]), aux_lem_10854 (by simp [c0]) (h0 _), aux_lem_27474 c0, aux_lem_27474 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.aux_sym_191.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← aux_sym_5371 (h0 _) (by simp [h0, c0]), aux_lem_10854 (by simp [c0]) (by simp [h0]), aux_lem_27474 c0, aux_lem_27474 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have aux_sym_9577 : B ≠ 0 := (zero_lt_one.trans_le aux_sym_10729).ne'
    have bp : 0 ≤ aux_sym_6360 B := aux_sym_1385 (Γ := Γ) ▸ (aux_sym_5371 one_ne_zero aux_sym_9577).2 aux_sym_10729
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → aux_sym_6360 (ψ a) ≤ aux_sym_6360 B ∧ -aux_sym_6360 (ψ a) ≤ aux_sym_6360 B := fun a h => by
      have := (aux_sym_5371 one_ne_zero (mul_ne_zero aux_sym_9577 (h0 a))).2 h.2
      rw [aux_sym_1385, aux_lem_10854 aux_sym_9577 (h0 a)] at this
      exact ⟨(aux_sym_5371 (h0 a) aux_sym_9577).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have aux_sym_10091 := mul_ne_zero aux_sym_9577 c0
    constructor
    · rw [← aux_sym_5371 (h0 _) (pow_ne_zero _ aux_sym_10091), aux_lem_27474 aux_sym_10091, aux_lem_10854 aux_sym_9577 c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.aux_sym_39 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← aux_sym_5371 one_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_10091) (h0 _)), aux_sym_1385, aux_lem_10854 (pow_ne_zero _ aux_sym_10091) (h0 _),
        aux_lem_27474 aux_sym_10091, aux_lem_10854 aux_sym_9577 c0]
      have := Q.aux_sym_191.aux_sym_39 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
end aux_sym_2832.aux_sym_6397
end
section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
variable {g r M : ℕ}
theorem subring_complex_ne_zero_lem_2 (aux_sym_4960 : auxDef_1105) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, aux_sym_2578 (M * L) c₀ T a ∈ A) →
    (∀ k, aux_sym_10798 (2 * (M * L)) k ∈ A ∧ ν (aux_sym_10798 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (aux_sym_6975 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : AuxStruct24 (g + r), ∃ m : AuxStruct24 g, ν (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) ≠ 0) →
    (∀ c, ν (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) ≤ B) →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c)) → ∀ (a : AuxStruct24 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (aux_sym_2578 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : AuxStruct24 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := by
  obtain ⟨e, h_step_14631, tr⟩ := aux_sym_6397.aux_lem_11592
  refine ⟨3 * ((e + 2) * e), by rw [h_step_14631], ?_⟩
  clear h_step_14631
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
theorem complex_sum_ne_zero_lem_7 (aux_sym_4960 : auxDef_1105) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) ≤ B) →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c)) → ∀ (a : AuxStruct24 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (aux_sym_2578 (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : AuxStruct24 g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := by
  obtain ⟨e, h_step_14631, h⟩ := subring_complex_ne_zero_lem_2 aux_sym_4960
  refine ⟨e, h_step_14631, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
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
end aux_sym_2832.aux_sym_7288.K
end
section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958 aux_sym_5701 aux_sym_5800 aux_sym_6212)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem ring_hom_complex_ne_zero_lem_5 (aux_sym_4960 : auxDef_1105) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : aux_sym_3063 g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, aux_sym_4240 T (N * ξ i) X (2 ^ X)) → w ≠ 0 → aux_sym_4240 T w 1 1 → 0 < D →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, ∃ f, aux_sym_4958 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : AuxStruct24 (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = aux_sym_2578 L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ aux_decl_700 T ∧ aux_sym_4240 T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, h_step_14631, aux_sym_10943⟩ := complex_sum_ne_zero_lem_7 aux_sym_4960
  obtain ⟨e', h_step_48852, gb⟩ := subring_complex_ne_zero_lem_2 aux_sym_4960
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [h_step_14631, h_step_48852], ?_⟩
  clear h_step_14631 h_step_48852
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx aux_sym_3759 h_step_871 hξ aux_sym_6643 hw aux_sym_1531 ⟨U, hU, inv⟩ hY L a y hL ha hy
  have aux_sym_5827 : j w ≠ 0 := (map_ne_zero j).2 aux_sym_6643
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = aux_sym_1037 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have aux_sym_10678 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have aux_sym_8407 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O aux_sym_10678)).2 (aux_sym_3096.le_of_valuation_lem_427 _ N)
    have aux_sym_6691 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O aux_sym_5827)).2 ((O.valuation_le_one_iff _).2 h2))
    have aux_sym_5404 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O aux_sym_10678), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact aux_sym_10943 g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ aux_sym_8407) aux_sym_6691) (fun c => hx c ▸ (aux_sym_5404 _).trans
        ((le_self_pow₀ aux_sym_8407 aux_sym_1531.ne').trans (le_mul_of_one_le_right' aux_sym_6691))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, aux_sym_2110⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O aux_sym_5827) X), mul_one, ← map_pow,
        ← map_pow j, ← aux_sym_2110, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (aux_sym_3096.le_of_mvpoly_lem_130 aux_sym_8407 aux_sym_5404 (aux_sym_3096.aux_sym_2249.aux_decl_233 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize h_step_42058 : e' * (r ^ 2 + 1) = E' at hY
  have aux_sym_3897 : (2 * N) ^ Y * w ^ Y * y ∈ aux_decl_700 T := aux_sym_3096.aux_iff_lem_131.2 fun O hO => by
    obtain ⟨O, rfl⟩ := aux_sym_6397.comap_eq_of_ring_hom_lem_3 j O
    have h2 : j w ∈ O := aux_sym_3096.aux_iff_lem_131.1 hw.1 _ hO
    have := (vb O (fun i => aux_sym_3096.aux_iff_lem_131.1 (hξ i).1 _ hO) h2 _ r (sum_lem_19 M ha)).1
    rw [aux_eq_lem_3701 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (aux_lem_7641 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (aux_lem_7641 (pos O aux_sym_10678) (aux_sym_3096.le_of_valuation_lem_427 _ N) (show D * E ≤ Y by omega)))
      (aux_lem_7641 (pos O aux_sym_5827) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨aux_sym_3897, mul_mem hw.1 aux_sym_3897, fun φ ρ r1 r2 => ?_⟩
  by_cases aux_sym_1305 : val φ w = 0
  · rw [aux_sym_3096.aux_lem_585 φ hw.aux_sym_6480 (aux_sym_3096.aux_mem_lem_2043 aux_sym_3897), aux_sym_1305, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := ring_hom_subring_eq_lem (j.comp (aux_sym_4464 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.aux_sym_6480⟩ aux_sym_5827
    (by rwa [← aux_sym_3096.aux_lem_9595])
  replace hψ : ∀ b ∈ aux_sym_4464 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (aux_sym_3096.aux_lem_9595 φ hb).symm⟩
  have aux_sym_7933 : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : aux_sym_4464 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : AuxStruct24 (g + r), aux_sym_2578 (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : AuxStruct24 g, 1 ≤ O.valuation (aux_sym_2578 (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => aux_sym_3096.aux_eq_lem_8125 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, aux_sym_3096.aux_mem_lem_207 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).aux_sym_6480⟩) (h1 ⟨w, hw.aux_sym_6480⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N aux_sym_3759.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      aux_sym_3096.aux_eq_lem_8125 aux_sym_5827 (h1 ⟨w, hw.aux_sym_6480⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have aux_sym_9707 : ∀ a, aux_sym_2578 (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have h_step_40291 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_sym_3096.aux_mem_lem_2309 aux_sym_3759 (hξ i).aux_sym_6480
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 aux_sym_1305
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_step_39726 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (aux_sym_6212 X) (one_le_pow₀ r1)
  have h_step_6302 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (aux_sym_3096.aux_lem_351 φ aux_sym_3759 (h_step_40291 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, aux_sym_7273, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have h_step_31205 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_step_39726 aux_sym_1531.ne').trans (le_mul_of_one_le_left (by positivity) (aux_sym_6212 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_7273))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_step_39726.trans h_step_31205)) aux_sym_9707 (fun k => by
      have aux_sym_5491 := mem _ fun O _ _ => mem_of_complex_lem_182 aux_sym_7933 k O
      exact ⟨aux_sym_5491, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← aux_sym_3096.aux_lem_531 ψ aux_sym_5491, aux_eq_lem_2448 aux_sym_7933, aux_sym_3096.aux_lem_319]) (by positivity))⟩)
    (fun p hp q hq => by simp only [aux_sym_3096.aux_lem_585 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, aux_sym_3096.aux_lem_585 ψ (natCast_mem A _) hp, aux_sym_3096.aux_eq_lem_4,
        aux_sym_3096.sum_lem_4 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, aux_sym_9707 _⟩,
        (aux_sym_3096.aux_lem_9595 ψ (aux_sym_9707 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (h_step_40291 _)).2]; exact (h_step_6302 _).trans h_step_31205)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, aux_sym_2110⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) aux_sym_2110
      simp only [aux_sym_3096.aux_lem_585 φ (h_step_40291 _) (aux_sym_3096.aux_sym_8037 _ h_step_40291 f), aux_sym_3096.aux_sym_10227 φ h_step_40291, aux_sym_3096.aux_lem_531 φ hw.aux_sym_6480, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (h_step_40291 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_step_39726 h_step_6302⟩ _ r (sum_lem_19 M ha)).1
  have aux_sym_10926 := aux_sym_9707 ((M : ℤ) • a)
  rw [aux_eq_lem_3701 hM, ← hy] at this aux_sym_10926
  rw [h_step_42058, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have aux_sym_10311 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ aux_sym_4464 T := mul_mem hw.aux_sym_6480 (mul_mem (natCast_mem _ _) (pow_mem hw.aux_sym_6480 Y))
  rw [← (hψ _ (mul_mem hw.aux_sym_6480 (aux_sym_3096.aux_mem_lem_2043 aux_sym_3897))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, aux_sym_3096.aux_lem_585 ψ (hψ _ aux_sym_10311).1 aux_sym_10926, (hψ _ aux_sym_10311).2, aux_sym_3096.aux_lem_585 φ hw.aux_sym_6480 (mul_mem (natCast_mem _ _)
    (pow_mem hw.aux_sym_6480 Y)), aux_sym_3096.aux_lem_585 φ (natCast_mem _ _) (pow_mem hw.aux_sym_6480 Y), aux_sym_3096.aux_lem_531 φ hw.aux_sym_6480, aux_sym_3096.aux_eq_lem_4, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_step_871) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_step_39726
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end aux_sym_2832.aux_sym_7288.K
end
section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958 aux_sym_5701 aux_sym_5800 aux_sym_6212)
open aux_sym_9078.aux_sym_6091.I (prod_mem_lem_28)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem aux_lem_31867 (aux_sym_4960 : auxDef_1105) (aux_sym_6922 : ringHomComplexDef_50) (aut : F.auxDef_11238) : intermediateFieldFinrankCardDef := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ h_step_7816 hm₀ _
  classical
  have M0 := aux_lt_lem_882 lv
  obtain ⟨E, h_step_14631, hE⟩ := ring_hom_complex_ne_zero_lem_5 aux_sym_4960 r
  let aux_sym_4598 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (aux_sym_3063 g r M) + g + X) * E
  let q := Fintype.card (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))
  have aux_sym_4699 : aux_sym_3620.aux_sym_1315 _ aux_sym_4598 := ((((((((aux_sym_3620.aux_sym_1315.const 2).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.mul aux_sym_3620.aux_sym_1315.aux_decl_6)).add ((aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6)).add (aux_sym_3620.aux_sym_1315.const 1)).add
    (aux_sym_3620.aux_sym_1315.const _)).add (aux_sym_3620.aux_sym_1315.const g)).add aux_sym_3620.aux_sym_1315.aux_decl_6).mul (aux_sym_3620.aux_sym_1315.const E))
  have aux_sym_8407 := (aux_sym_3620.aux_sym_1315.const 32).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.pow 2)
  have aux_sym_6691 := (aux_sym_3620.aux_sym_1315.const (8 * M ^ 2)).mul (aux_sym_8407.pow q)
  obtain ⟨c, h_step_26022, hc⟩ := aux_sym_3620.aux_sym_1315.ex <| (((((aux_sym_4699.add (aux_sym_3620.aux_sym_1315.const 1)).add (aux_sym_3620.aux_sym_1315.aux_decl_6.mul aux_sym_4699)).add ((((aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6).add (aux_sym_3620.aux_sym_1315.const 3)).mul
    aux_sym_4699)).add aux_sym_3620.aux_sym_1315.aux_decl_6).add (aux_sym_3620.aux_sym_1315.aux_decl_6.mul (aux_sym_8407.mul (aux_sym_6691.mul aux_sym_6691)))).add ((aux_sym_3620.aux_sym_1315.const (m + 1)).add ((aux_sym_3620.aux_sym_1315.const 2).mul
      ((((aux_sym_3620.aux_sym_1315.const 4).mul aux_sym_3620.aux_sym_1315.aux_decl_6).pow (g + g)).mul ((((aux_sym_3620.aux_sym_1315.const 8).mul aux_sym_3620.aux_sym_1315.aux_decl_6).add (aux_sym_3620.aux_sym_1315.const 1)).pow r))))
  have h_step_50038 := AuxNs893.R.card_le_lem_140 hB₀ hg₀ hr₀ h_step_7816
  have h_step_38352 : q ≤ aux_sym_3620.E 2 R₀ := AuxNs893.R.card_le_lem_379 (hB₀.E 1) (AuxNs893.R.aux_sym_5847 hB₀ hg₀ hr₀)
  refine ⟨c, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hB₀ ?_) (by norm_num); rw [h_step_26022, h_step_14631]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)), ?_⟩
  clear h_step_26022 h_step_14631 h_step_50038 h_step_38352
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨aux_sym_5471, aux_sym_1403, ⟨Q, sQ, aux_sym_1855⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, aux_sym_6544, aux_sym_3994, aux_sym_538⟩, ok⟩
  have c1 := hc X aux_sym_5471
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have aux_sym_7933 := odd.pos
  obtain ⟨aux_sym_638, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have aux_sym_6643 : w ≠ 0 ∧ aux_sym_4240 T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨aux_sym_1403.basis.1.ne_zero 0, aux_sym_4240.aux_sym_353 0⟩, ⟨one_ne_zero, aux_sym_4240.aux_sym_62.mono zero_le_one le_rfl⟩]
  let U : Bool → AuxStruct24 (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have aux_sym_6682 : ∀ b, cond b G.T' G.T ∈ aux_sym_10858 g r ∧ aux_sym_2832.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = aux_sym_2578 l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (aux_sym_538 c).1, fun a => (sU a).1⟩, ⟨s2, aux_sym_6544, fun c => (aux_sym_538 c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : aux_sym_8115 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (aux_sym_6682 b).1 (aux_sym_6682 b).2.1 _ L T ξ G.j
    _ w N X _ (aux_sym_4598 X) (aux_sym_6682 b).2.2.1 aux_sym_1403.pos aux_sym_1403.le aux_sym_1403.hs aux_sym_6643.1 aux_sym_6643.2 (by omega)
    (by simpa only [← aux_sym_1855] using aeval_eq_of_mvpoly_card_lem_4 ty sQ le_rfl b) le_rfl l a _ aux_sym_7933 (sum_le_lem_424 ha) ((aux_sym_6682 b).2.2.2 a)
  generalize aux_sym_4598 X = Y at hU c1
  have aux_sym_1291 : ∀ k, G.ζ l k ∈ aux_decl_700 T := fun k => aux_sym_3096.aux_iff_lem_131.2 fun O _ => by
    obtain ⟨O, rfl⟩ := aux_sym_6397.comap_eq_of_ring_hom_lem_3 G.j O
    exact ValuationSubring.mem_comap.2 (aux_sym_638 k ▸ mem_of_complex_lem_182 aux_sym_7933 k O)
  have int : ∀ b a, aux_sym_8115 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ aux_decl_700 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (aux_sym_3096.aux_mem_lem_689 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (AuxNs187 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | aux_sym_8115 l a} ∪ G.U' l '' {a | aux_sym_8115 l a})
  have aux_sym_1123 : ∀ E : IntermediateField (AuxNs187 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, aux_sym_3096.aux_sym_2301 T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have aux_sym_3759 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1403.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × aux_sym_10649 g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if aux_sym_8115 l (aux_decl_275 p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (aux_decl_275 p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (AuxNs187 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (AuxNs187 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (AuxNs187 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, aux_sym_638, aux_sym_638, AuxNs2418.aux_eq_lem_9779, AuxNs2418.aux_eq_lem_9779, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, aux_sym_8115 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := aux_eq_lem_14324 aux_sym_7933 (aux_lem_6276 aux_sym_4960 aux_sym_7933 c₀ (aux_sym_6682 b).1 (aux_sym_6682 b).2.1) ha
        rw [← aux_sym_638, ← (aux_sym_6682 b).2.2.2, ← (aux_sym_6682 b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero aux_sym_6643.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero aux_sym_3759)))
          (pow_ne_zero _ aux_sym_6643.1)) (mul_assoc w _ _ ▸ aux_sym_1123 E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ aux_sym_3759 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (aux_sym_1123 (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have fd : FiniteDimensional (AuxNs187 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨aux_sym_1291, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨aux_sym_1102.ne'⟩
    have pr := AuxNs2418.aux_lem_30912 aux_sym_1102
    have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have aux_sym_9065 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (AuxNs187 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | aux_sym_8115 l a} ∪ G.U' l '' {a | aux_sym_8115 l a})
    have e : G.K l T ξ = K.restrictScalars (AuxNs187 T) := by
      rw [IntermediateField.adjoin_adjoin_left, aux_sym_9917.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have h_step_28277 : FiniteDimensional (AuxNs187 T) K := fd
    have aux_sym_7216 : FiniteDimensional E K := Module.Finite.right (AuxNs187 T) E K
    have rk := AuxNs2418.aux_lem_550 (D := Fin (32 * l ^ 2) × aux_sym_235 g r M l × aux_sym_235 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = aux_sym_8248 c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = aux_sym_8248 c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := AuxNs2418.ring_hom_complex_eq_lem_23 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := eq_of_ring_hom_complex_lem_52 aux_sym_6922 aux_sym_4960 lv aux_sym_7933 s1 n1 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := eq_of_ring_hom_complex_lem_52      aux_sym_6922 aux_sym_4960 lv aux_sym_7933 s2 aux_sym_6544 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, aux_sym_638, AuxNs2418.aux_eq_lem_9779, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (AuxNs187 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have aux_sym_8407 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have aux_sym_6691 : Fintype.card (aux_sym_235 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_8407 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (aux_sym_1403.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul aux_sym_8407 (Nat.mul_le_mul aux_sym_6691 aux_sym_6691)))
  · intro l' hl'
    obtain ⟨aux_sym_2547, h_step_45813⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right aux_sym_7933
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [aux_sym_638, aux_sym_2547, aux_sym_10798, aux_sym_10798]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, aux_lem_28697 ha p, G.j.injective (by rw [(sU _).1, (h_step_45813 _).1, aux_eq_lem_3701 p0])⟩))
    · exact sub _ (.inr ⟨_, aux_lem_28697 ha p, G.j.injective (by rw [(sU _).2, (h_step_45813 _).2, aux_eq_lem_3701 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (aux_sym_1403.hs i).mono (by omega) ((aux_sym_5701.aux_sym_5862 X).le (by omega))
    · refine aux_sym_4240.mono (D := 0) (B := 1) ⟨aux_sym_1291 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (aux_sym_6212 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← aux_sym_3096.aux_lem_531 φ (aux_sym_3096.aux_mem_lem_2043 (aux_sym_1291 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, aux_sym_638, aux_eq_lem_2448 aux_sym_7933, map_one]), aux_sym_3096.aux_lem_319]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((aux_sym_5701.aux_sym_5862 _).le (by omega))
      · exact aux_sym_4240.aux_sym_256 (by positivity)
end aux_sym_2832.aux_sym_7288.K
end
