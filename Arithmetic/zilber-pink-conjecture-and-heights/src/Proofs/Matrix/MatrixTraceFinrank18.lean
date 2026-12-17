import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.Norm.NormFinsetSumLe
import Proofs.Matrix.MatrixRingHomComplex10
import Proofs.Matrix.MatrixTraceSubmoduleEq23
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe8
import Proofs.NumberField.NumberFieldPolyMatrix41
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_6397
theorem aux_lem_22874 : aux_sym_7288.sumDef_161 := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
theorem subring_complex_ne_zero_lem (aux_sym_4960 : auxDef_1105) (tr : sumDef_161) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, aux_sym_2578 (M * L) c₀ T a ∈ A) →
    (∀ k, aux_sym_10798 (2 * (M * L)) k ∈ A ∧ ν (aux_sym_10798 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (aux_sym_6975 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : AuxStruct24 (g + r), ∃ m : AuxStruct24 g, ν (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) ≠ 0) →
    (∀ c, ν (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) ≤ B) →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c)) → ∀ (a : AuxStruct24 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (aux_sym_2578 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : AuxStruct24 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (aux_sym_2578 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := by
  obtain ⟨e, aux_sym_8197, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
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
end aux_sym_2832.aux_sym_7288.K
end
section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
open aux_sym_2832.aux_sym_2594 (aux_sym_2124 aux_sym_225 AuxNs5604)
open aux_sym_9078.aux_sym_3096 (aux_sym_5800)
variable {g r M : ℕ}
theorem aux_lem_10055 : aux_sym_2594.Ext → aux_sym_6662.auxDef_8880 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, aux_sym_9404, gc⟩, -, aux_sym_8244, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.aux_sym_5190.1
  have B := aux_sym_9404 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.aux_sym_7594 σ (by
    rw [aux_sym_9078.aux_sym_10572.aux_eq_lem_5501, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : aux_sym_5458 (g + r), AuxNs3229 ε ∧ AuxNs1940 (2 * M) (aux_sym_8626 ε.1) 1 ∧ aux_sym_47 γ.1 T₁ = aux_sym_47 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.aux_sym_6874 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, aux_sym_10572.aux_lem_8107 a, (aux_sym_10572.aux_sym_7709 _ _).symm⟩
  have aux_sym_1112 : RingHomComplexStruct2 σ T (aux_sym_47 ε.1 T₁) fun N => ε.1 * u N := ((aux_sym_8244 g r).1 _ _ _ _ m).2.1 _ _ _
    ((aux_sym_8244 g r).2 ε e0 (aux_sym_918.aux_sym_7137 (G.aux_sym_5190.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ aux_sym_1112⟩
theorem aux_lem_19899 : aux_sym_2594.Ext → aux_sym_2594.sumDef_145 := by
  rintro ⟨-, -, -, -, -, ⟨-, aux_sym_8407, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, aux_sym_8197, gb⟩ := subring_complex_ne_zero_lem aux_sym_10572.aux_lem_14703 aux_sym_6397.aux_lem_22874
  replace aux_sym_8197 : e ≤ R₀ := aux_sym_8197.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (aux_sym_6975 g → Fin 2) + (g + 1)) * e, (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((aux_sym_8407 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × aux_sym_3063 g r M × aux_sym_3063 g r M => ν (![1, 1 / 2] p.1 * aux_sym_638 (aux_sym_2832.co M T) p.2)
  obtain ⟨R, aux_sym_3783⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * aux_sym_638 (aux_sym_2832.co M T) p.2) := ⟨_, rfl⟩
  rw [← aux_sym_3783] at hR
  have aux_sym_6612 : ∀ a b, ν (aux_sym_2832.co M T a / aux_sym_2832.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := aux_sym_6612 (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [aux_sym_638, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have aux_sym_7933 : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (aux_sym_6975 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, aux_eq_lem_2448 aux_sym_7933, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (sum_le_lem_137 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (aux_lem_6276 aux_sym_10572.aux_lem_14703 aux_sym_7933 c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [aux_eq_lem_2012, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => aux_sym_6612 _ _)
    ((aux_sym_2787 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.aux_sym_138, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (aux_sym_6612 (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (aux_decl_220 x + up (-(N : ℤ) • m))) n (sum_lem_19 M (by
      simp only [Pi.smul_apply, Pi.add_apply, aux_eq_zero_lem_2056, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [aux_eq_lem_3701 hM, aux_sym_10572.aux_eq_lem_8092, ← aux_eq_lem_4753 four_pos, ← aux_eq_lem_4109 aux_sym_8407 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (aux_sym_6975 g → Fin 2))))).trans ?_))
  rw [aux_sym_3783, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × aux_sym_3063 g r M × aux_sym_3063 g r M => ν ((![1, 1 / 2] p.1 * aux_sym_638 (aux_sym_2832.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem aux_lem_16032 : aux_sym_2594.Ext → aux_sym_2594.numberFieldFinrankFinsetDef_21 := by
  rintro ⟨-, -, -, -, -, ⟨-, aux_sym_8407, -⟩, -⟩ g r M hM R₀ hR hg hr h_step_7053
  classical
  obtain ⟨c, aux_sym_2847, hc⟩ := (((AuxNs518.const 2).mul (AuxNs518.aux_decl_6.pow 2)).mul (((AuxNs518.const 2).mul (((AuxNs518.const M).mul AuxNs518.aux_decl_6).pow 2)).pow
    (Fintype.card (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨c, aux_sym_2847, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have aux_sym_7933 : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := AuxNs2418.aux_lem_30912 p2
  let s : AuxStruct24 (g + r) → ℂ := fun a => aux_sym_376 T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := aux_sym_6119 g M × (aux_sym_6975 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → AuxStruct24 (g + r) := fun p => (M : ℤ) • (aux_decl_220 (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → AuxStruct24 (g + r) := fun p => (N : ℤ) • aux_sym_10572.aux_sym_7281 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067 k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (aux_sym_5955 d.2 (a₁ p)) / s (aux_sym_5955 d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := aux_eq_lem_3741 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (aux_sym_5955 d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (aux_sym_10572.aux_sym_1626 hT.1 aux_sym_7933 (hd a).1 (hd a).2))
    obtain ⟨i, hi, aux_sym_1143⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact aux_sym_1143
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have aux_sym_3389 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : aux_sym_6975 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (aux_sym_3389 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (aux_sym_3389 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((aux_sym_8407 g r).1 T hT).2.2.2 M (none, c₀)).2, aux_eq_lem_4109 aux_sym_8407 hT hN, aux_sym_10572.aux_sym_2649 hM, aux_eq_lem_4753 hN M, mul_comm N,
      aux_sym_10572.aux_sym_1626 hT.1 hN (b := aux_decl_220 (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨aux_decl_220 y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          aux_eq_lem_14170, aux_eq_lem_2012]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), aux_eq_lem_4753 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end aux_sym_2832.aux_sym_7288.K
end
section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_2594 aux_sym_2832.aux_sym_2594.I
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2859 (aux_sym_53 aux_sym_529 aux_sym_1065)
variable {g r : ℕ}
theorem complex_le_lem_50 (h0 : auxDef_6) (h1 : AuxNs474) : complexDef_631 ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := aux_sym_6662.aux_sym_1319 ⊥
  have a := aux_sym_6662.aux_eq_lem_15254 h0 ⊥ (x := 2) (by simp) (-1)
  have b := aux_sym_6662.aux_eq_lem_15254 h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ aux_sym_225 ν ![(1 : ℂ), 1] := le_trans (by simp) (aux_le_lem_4264 ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [aux_sym_6662.aux_decl_106, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def finrankComplexFinsetDef_2 (g r M b : ℕ) : Prop := (∀ T ∈ aux_sym_10858 g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : aux_sym_3628 (g + r)) k, aux_sym_6662.aux_sym_3755 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : AuxStruct297) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ aux_sym_9507 Z ∧
      complexDef_631 Z ≤ C + complexDef_631 (aux_sym_638 (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, AuxNs149 k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (aux_sym_2124 T (aux_sym_53 N x) m / ϑ)
theorem aux_lem_4257 (E : Ext) (h0 : auxDef_6) (h1 : AuxNs474) {g r M R₀ : ℕ} (aux_sym_1573 : aux_sym_6662.AuxStruct77 g M) (hR : aux_sym_3620.aux_sym_6058 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : finrankComplexFinsetDef_2 g r M (aux_sym_3620.E 2 R₀) := by
  have aux_sym_10448 := aux_sym_7288.K.aux_lem_10055 E g M aux_sym_1573
  obtain ⟨c₁, 𝒯, G⟩ := aux_sym_1573
  have M0 := G.aux_sym_5190.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ aux_sym_10858 g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, aux_sym_8407, he⟩ := aux_sym_7288.K.aux_lem_19899 E g R₀ hR hg
  obtain ⟨c, aux_sym_6691, hc⟩ := aux_sym_7288.K.aux_lem_16032 E g r M M0 R₀ hR hg hr hM
  have hC := complex_le_lem_50 h0 h1
  refine ⟨ne, e + c, 1, (aux_sym_3620.aux_sym_302 (k := 1) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), (aux_sym_3620.aux_sym_302 (k := 1) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), fun T k aux_sym_8905 N n 𝓜 aux_sym_3759 hm => ?_⟩
  have := aux_sym_8905.2.1
  have := aux_sym_6662.aux_sym_1319 k
  obtain ⟨c₀, n0⟩ := (off T aux_sym_8905.1).2 none
  have one : aux_sym_638 (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T aux_sym_8905.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, aux_sym_6987, z, aux_sym_6589⟩ := hc T k N 𝓜 aux_sym_3759 fun σ f => aux_sym_10448 r T k σ aux_sym_8905 f
  have a2 : aux_sym_9507 ![(1 : ℂ), 1 / 2] := (of_complex_lem_357 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := h1.2.2 _ _ _ _ a2 (of_complex_lem_357 h0 (ne T aux_sym_8905.1) aux_sym_8905.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    aux_sym_6987.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, aux_sym_7014, by rw [aux_sym_619]; linarith,
    fun x m h => ⟨aux_sym_6589 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × aux_sym_3063 g r M × aux_sym_3063 g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (aux_le_lem_4264 ν _ 0).trans (he r M G.aux_sym_5190.2.1 M0 T aux_sym_8905.1 c₀ n0 N n x m aux_sym_3759 (hm m h) Γ ν t p)
  rw [aux_lem_21317] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (aux_le_lem_4264 ν _ (0, (none, c₀), (none, c₀)))) l))
end aux_sym_2832.aux_sym_6397
end
section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_2594 aux_sym_2832.aux_sym_2594.I
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2859 (aux_sym_53 aux_sym_529 aux_sym_1065)
variable {g r : ℕ}
theorem aux_sym_5980 : Ext → auxDef_6 → AuxNs474 → aux_sym_6067 → aux_sym_6662.finrankDef_35 := by
  intro E h0 h1 aux_sym_10871 g M aux_sym_1573 r R₀ hR hg hr hM
  have M0 : 0 < M := aux_sym_1573.elim fun _ x => x.elim fun _ y => y.aux_sym_5190.1
  obtain ⟨ne, c, C, aux_sym_10091, aux_sym_10347, V⟩ := aux_lem_4257 E h0 h1 aux_sym_1573 hR hg hr hM
  obtain ⟨c₁, aux_sym_2847, b₁⟩ := (((((AuxNs6062.const (2 * M)).mul (AuxNs6062.aux_decl_6.pow 2)).add AuxNs6062.aux_sym_105).pow c).add
    (((AuxNs6062.const (c * (r ^ 2 + 1))).mul (AuxNs6062.const (C + 1 + Fintype.card (aux_sym_3063 g r M)))).add
      ((AuxNs6062.aux_sym_105.mul AuxNs6062.aux_decl_6).pow (Fintype.card (aux_sym_6975 g))))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 2) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨c₁, aux_sym_2847, fun T k α D aux_sym_8905 aux_sym_9366 ⟨aux_sym_1531, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.aux_sym_2765.2.1 g r).1 ℚ).1 α).1 aux_sym_9366
  have hT := aux_sym_8905.1
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hT.2
  obtain ⟨eT, h_step_34083, -⟩ := (E.aux_sym_2765.2.2.1 g r).1 T hT
  have e' := ((E.aux_sym_2765.2.2.1 g r).2.1 _ hτ (aux_sym_4028 T) _ h_step_34083).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_step_7673, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, aux_sym_9222, -⟩ := (E.aux_sym_2765.2.2.1 g r).2.1 _ hτ' (toR γ * aux_sym_4028 T + aux_sym_4062 b)
    (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T))) (h_step_34083.add (IsSymm.map
    ((hs.map _).add ((((E.aux_sym_2765.1 g r).1 ℝ 0 0 0 0 0 (aux_sym_4062 b) (toR γ * aux_sym_4028 T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have aux_sym_8132 : (D : ℚ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
  have h_step_47856 : (D : ℝ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
  have en : ∀ p q, aux_sym_175 γ b s (aux_sym_7858 g r p) (aux_sym_7858 g r q) = A (aux_sym_7858 g r p) (aux_sym_7858 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (aux_sym_7858 g r p)) (aux_sym_7858 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ aux_sym_8132]
  let A₀ : AuxNs196 g ℤ := of fun i j => A (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inl j))
  let B : aux_sym_2832.aux_sym_8656 g r ℤ := of fun i j => A (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j)))
  let S : AuxNs4330 r ℤ := of fun i j => A (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))
  have a0 : aux_sym_345 A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [aux_sym_175, aux_sym_7739, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ aux_sym_8132]; rfl
  have aux_sym_3389 : ∀ i j, aux_sym_4062 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [aux_sym_175, aux_sym_7739, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [aux_sym_4062, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, aux_sym_6386 (aux_sym_267 (aux_sym_4062 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : aux_sym_4062 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((aux_sym_4062 b)ᵀ * J (Fin g) ℝ * aux_sym_4062 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [aux_sym_175, aux_sym_7739, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← aux_eq_lem_1926, aux_sym_4062, map_apply, this]
      simp only [toR, aux_sym_4062, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := aux_eq_lem_15494 (aux_sym_4062 b *ᵥ aux_sym_529 m) (aux_sym_4062 b *ᵥ aux_sym_529 m)
    rw [complex_eq_lem_558, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, aux_eq_lem_811,
      show aux_sym_3597 (aux_sym_4062 b *ᵥ aux_sym_529 m) (aux_sym_4062 b *ᵥ aux_sym_529 m) = 0 by linarith, smul_zero, add_zero]
    simp only [aux_sym_529, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : AuxNs196 g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have aux_sym_2003 : ∀ X : AuxNs196 g ℤ, aux_sym_345 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), aux_eq_lem_1926] at this
  have aux_sym_8244 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (aux_sym_345 A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have aux_sym_10718 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : AuxNs196 g ℤ) i j / D := fun i j => by
    have : toR (aux_sym_345 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [aux_sym_2003, map_neg, map_mul, map_mul, ← aux_sym_2003 (J _ _), aux_eq_lem_8600, tr, map_neg, map_mul, map_mul, ← tr (J _ _), aux_eq_lem_1926,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, aux_sym_345, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_step_47856]
  obtain ⟨σ, n, x, h_step_6593, key⟩ := aux_sym_10871.1 g A₀ D aux_sym_1531 (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change aux_sym_345 _ = aux_sym_345 _
      have : aux_sym_345 A₀ᵀ = (aux_sym_345 A₀)ᵀ := rfl
      rw [aux_sym_2003, aux_sym_2003, map_mul, map_mul, map_zsmul, ← aux_sym_2003, ← aux_sym_2003, ← aux_sym_2003, this, a0, aux_eq_lem_8600, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_step_7673, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ aux_sym_8244))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_step_47856] at key
  have aux_sym_3759 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_2710, fd, le, aux_sym_6987, aux_sym_10749, aux_sym_7132, aux_sym_5944, ok⟩ := V T k aux_sym_8905 (2 * M * D ^ 2) r (Finset.univ.image aux_sym_6534)
    (Nat.pos_of_ne_zero aux_sym_3759) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [aux_sym_6534]
      · simp only [aux_sym_6534, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 aux_sym_9222
  obtain ⟨aux_sym_2547, ht⟩ := le_of_complex_lem_105 (k := k') h1 aux_sym_7132 (div_ne_zero h_step_6593 h_step_2710) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := aux_eq_lem_5807 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := aux_eq_lem_5807 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ aux_sym_6534 p.1)
    rw [← aux_eq_lem_6210 B aux_sym_3389, aux_lem_32901] at e2
    obtain ⟨a₃, aux_sym_7858⟩ := aux_eq_lem_5807 (N := D * (M * D)) ⟨2, by ring⟩ aux_sym_3759 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← aux_eq_lem_6210 _ aux_sym_10718] at aux_sym_7858
    have aux_sym_755 : aux_sym_53 (M * D) a₁ + aux_sym_53 (M * D) a₂ = toR γ *ᵥ aux_sym_53 (2 * M * D ^ 2) a₃ := by
      rw [← aux_sym_7858, mulVec_mulVec, aux_sym_8244, one_mulVec, aux_eq_lem_16499]
    choose x' hx using fun m => aux_eq_lem_5807 (N := 2 * D ^ 2) ⟨M, by ring⟩ aux_sym_3759 (x m)
    have sh := complex_lem_262 (complexDef_601 γ (aux_sym_358 T)) (aux_sym_53 (M * D) a₁) (aux_sym_4062 b) (toR γ * aux_sym_4028 T) (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 s)) (aux_sym_6534 p.1)
    rw [e2, aux_sym_755, aux_eq_lem_67 _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, aux_eq_lem_1836 (aux_sym_9323 T) (aux_sym_267 (aux_sym_4062 s)), add_div, s0,
      aux_sym_9078.aux_sym_6397.aux_lem_32162] at sh
    have fin : σ / ϑ * co M (complexDef_601 (aux_sym_175 γ b s) T) p = ∑ m, ex ((-aux_sym_3597 (aux_sym_53 (M * D) a₁) (aux_sym_53 (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((aux_sym_6534 p.1 ⬝ᵥ S *ᵥ aux_sym_6534 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-aux_sym_3597 (aux_sym_53 (2 * M * D ^ 2) (x' m)) (aux_sym_53 (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (aux_sym_2124 T (aux_sym_53 (2 * M * D ^ 2) (x' m + a₃)) (aux_sym_6534 p.1) / ϑ)))) := by
      have aux_sym_5026 : aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)) =
          aux_sym_267 (aux_sym_4062 s) + aux_sym_267 ((2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [aux_eq_lem_4141 E M m', aux_sym_2124, t1, t2, aux_sym_9222, e1, aux_sym_5026, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have aux_sym_5336 := congrArg (· * (ex ((-aux_sym_3597 (aux_sym_53 (M * D) a₁) (aux_sym_53 (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-aux_sym_3597 (toR γ *ᵥ aux_sym_53 (2 * M * D ^ 2) a₃) (toR γ *ᵥ aux_sym_4028 T *ᵥ aux_sym_529 (aux_sym_6534 p.1)) / 2 : ℝ) : ℂ) *
        (ex (aux_sym_6386 (aux_sym_9323 T) (aux_sym_6534 p.1) / 2) * ex ((aux_sym_6534 p.1 ⬝ᵥ S *ᵥ aux_sym_6534 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (aux_sym_53 (2 * M * D ^ 2) a₃ + aux_sym_4028 T *ᵥ aux_sym_529 (aux_sym_6534 p.1)))
      simp only [Finset.sum_mul] at aux_sym_5336
      refine Eq.trans (by ring) (aux_sym_5336.trans (Finset.sum_congr rfl fun m _ => ?_))
      have aux_sym_2758 : aux_sym_2832.aux_sym_2758 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := aux_lem_25693 (aux_sym_358 T) (aux_sym_53 (2 * M * D ^ 2) (x' m)) (aux_sym_4028 T *ᵥ aux_sym_529 (aux_sym_6534 p.1)) (aux_sym_53 (2 * M * D ^ 2) a₃) g2
      rw [aux_sym_2758, hx, aux_sym_2124, aux_eq_lem_16499, ← aux_sym_6386]
      linear_combination (ex ((-aux_sym_3597 (aux_sym_53 (M * D) a₁) (aux_sym_53 (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (aux_sym_6386 (aux_sym_9323 T) (aux_sym_6534 p.1) / 2) * ex ((aux_sym_6534 p.1 ⬝ᵥ S *ᵥ aux_sym_6534 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact AuxNs149.aux_sym_39 _ fun m => AuxNs149.aux_sym_196 N2 aux_sym_10749 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, complex_eq_lem_447 (by positivity),
        one_pow]) (AuxNs149.aux_sym_196 N2 aux_sym_10749 (aux_eq_lem_7941 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (AuxNs149.aux_sym_196 N2 aux_sym_10749
          (aux_eq_lem_7941 ⟨M ^ 2, by ring⟩ N2 _) (AuxNs149.aux_sym_196 N2 aux_sym_10749 (complex_eq_lem_447 aux_sym_3759 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := aux_sym_8905.2.1
  obtain ⟨al, h_step_41827⟩ := of_complex_lem_357 h0 (ne T hT) aux_sym_8905.2.2.2
  have p0 := le_of_complex_lem_16 h0 al
  have p1 := card_le_of_complex_lem h0 h1 al h_step_41827
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have aux_sym_2926 := (b₁ (D + 2) (by linarith)).2
  have aux_sym_1323 : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have aux_sym_1492 : ((Finset.univ : Finset (aux_sym_6975 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (aux_sym_6975 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht aux_sym_2926
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at aux_sym_2926
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have aux_sym_5270 : (0 : ℝ) ≤ Fintype.card (aux_sym_3063 g r M) := Nat.cast_nonneg _
  have aux_sym_4257 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (aux_sym_6975 g) := by positivity
  have aux_sym_9620 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, aux_sym_6987.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le aux_sym_8905.2.2.1, aux_sym_2547⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := aux_sym_1323.trans (le_trans (le_add_of_nonneg_right (by positivity)) aux_sym_2926)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_2926 (by linarith))
    have := mul_le_mul_of_nonneg_left (aux_sym_5944.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg aux_sym_4257 p0, mul_nonneg aux_sym_9620 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 aux_sym_5270]
end aux_sym_2832.aux_sym_6397
end
section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_2594 aux_sym_2832.aux_sym_2594.I
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2832.aux_sym_6662 (aux_sym_5049)
open aux_sym_2859 (aux_sym_53 aux_sym_529 aux_sym_1065 aux_sym_3395)
variable {g r : ℕ}
theorem aux_lem_29979 (nz : matrixDef_173) : Ext → auxDef_6 → AuxNs474 → aux_sym_6067 → aux_sym_6662.submoduleDef_77 → traceFinrankDef := by
  intro E h0 h1 aux_sym_10871 aux_sym_3763 g M aux_sym_1573 r R₀ hR hg hr hM
  obtain ⟨ne, c, C, aux_sym_10091, aux_sym_10347, V⟩ := aux_lem_4257 E h0 h1 aux_sym_1573 hR hg hr hM
  obtain ⟨e, be, aux_sym_3763⟩ := aux_sym_3763 g r R₀ hR hg hr
  obtain ⟨c₁, aux_sym_2847, b₁⟩ := ((AuxNs6062.aux_sym_105.add (((((AuxNs6062.const 4).mul ((AuxNs6062.aux_decl_6.pow e).pow 2)).mul AuxNs6062.aux_decl_6).add AuxNs6062.aux_sym_105).pow c)).add
    ((((AuxNs6062.const (2 * r * c)).mul ((((AuxNs6062.const r).mul AuxNs6062.aux_decl_6).pow 2).add AuxNs6062.aux_sym_62)).mul (AuxNs6062.const (C + 2))).add
      ((AuxNs6062.aux_sym_105.mul (AuxNs6062.aux_decl_6.pow e)).pow (Fintype.card (aux_sym_6975 g × Fin r))))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 2) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨c₁, aux_sym_2847, fun T k X Y q v₀ U pt q0 aux_sym_1177 sp st mem => ?_⟩
  have hT := pt.1
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hT.2
  have aux_sym_3415 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have aux_sym_6964 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at aux_sym_6964
  obtain ⟨D, P, hD, pj, hU⟩ := aux_sym_3763 _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have aux_sym_1531 := pj.1
  have h_step_47856 : (D : ℝ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
  have aux_sym_4257 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (aux_sym_6975 g × Fin r) := by positivity
  have aux_sym_9620 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have aux_sym_4065 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_step_45629 => ?_⟩
  have a1 : aux_sym_2859.aux_sym_4062 (aux_sym_3395 ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) - (D : ℝ) • 1 := by
    ext i j
    simp only [aux_sym_2859.aux_sym_4062, aux_sym_3395, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have aux_sym_8874 : ∀ {R : Type} [CommRing R] (A : AuxNs196 g R), aux_sym_2926 (Fin r) (-A) = -aux_sym_2926 (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_step_6593, key⟩ := aux_sym_10871.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨aux_sym_1531, by
    have aux_sym_838 : Pᵀ * aux_sym_2926 (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (aux_sym_2926 (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [aux_sym_8874, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, aux_sym_838]
    rw [pj.2.2.1]; module, by
    have : aux_sym_2926 (Fin r) (aux_sym_822 (aux_sym_358 T)) * aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) = aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) * aux_sym_2926 (Fin r) (aux_sym_822 (aux_sym_358 T)) := pj.2.2.2
    change _ * aux_sym_2859.aux_sym_4062 _ = aux_sym_2859.aux_sym_4062 _ * _
    rw [a1, aux_sym_8874]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show aux_sym_2832.aux_sym_4062 (aux_sym_3395 ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have aux_sym_3759 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_2710, fd, le, aux_sym_6987, aux_sym_10749, aux_sym_7132, aux_sym_5944, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero aux_sym_3759)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have aux_sym_3389 : ∀ i j, aux_sym_4062 (aux_sym_8277 q v₀) i j = v₀ i j / q := fun i j => by simp [aux_sym_4062, aux_sym_8277, div_eq_inv_mul]
  have aux_sym_10405 : ∀ (A : AuxNs4330 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : aux_sym_6975 g × Fin r → ℤ,
      AuxNs149 k' Z (r * a) (r * a) ((∏ j, aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_53 N' fun i => x (i, j)) (aux_sym_7320.auxDef_4665 (aux_sym_358 T))
        fun i => aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := AuxNs149.aux_decl_100 (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => aux_sym_117 (aux_sym_358 T) (aux_sym_53 N' fun i => x (i, j)) ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) *ᵥ aux_sym_529 fun i => A i j) *
        ex (aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := aux_eq_lem_5807 d aux_sym_3759 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := aux_eq_lem_5807 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ aux_sym_3759 (v₀ *ᵥ fun i => A i j)
      rw [← aux_eq_lem_6210 v₀ aux_sym_3389, aux_lem_32901] at e2
      rw [aux_decl_399, complex_lem_262, e1, e2, ← aux_eq_lem_16499, mul_div_assoc]
      exact AuxNs149.aux_sym_196 N2 aux_sym_10749 (complex_eq_lem_447 aux_sym_3759 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← aux_lem_12981, ← Finset.sum_div] at this
    simp only [aux_lem_29558]
    exact this
  have aux_sym_5344 := ((aux_sym_7320.aux_sym_3693 E.fr.aux_sym_9303 E.fr.aux_sym_6730 (aux_sym_7320.aux_decl_247 E.fr.aux_sym_9303) g).2 _ hτ).1
  have h_step_30478 := nz _ _ _ _ g aux_sym_5344 (aux_sym_7320.aux_decl_328 g _ hτ)
  have two : ∀ A B : AuxNs4330 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • aux_sym_2859.aux_sym_4062 (aux_sym_3395 P) - (D : ℝ) • 1) *ᵥ aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ AuxNs149 k' Z (r * a) (r * a) F ∧
      AuxNs149 k' Z (r * a + (Finset.univ : Finset (aux_sym_6975 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_step_30478 fun i => aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, aux_sym_5336⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have aux_sym_5555 := aux_sym_5336 (aux_sym_5049 ((aux_sym_4028 T + aux_sym_4062 (aux_sym_8277 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at aux_sym_5555
    refine ⟨_, _, ?_, aux_sym_10405 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      AuxNs149.aux_sym_39 _ fun m => AuxNs149.aux_sym_196 N2 aux_sym_10749 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (aux_sym_10405 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (ne_zero_of_complex_lem_34 _)) (pow_ne_zero _ h_step_2710)
      have : aux_sym_53 2 (fun i => ((η j i : ℕ) : ℤ)) = aux_sym_2859.aux_sym_8482 (η j) := by ext i; simp [aux_sym_53, aux_sym_2859.aux_sym_8482]
      rw [this]; exact mul_ne_zero (aux_ne_zero_lem_412 _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← aux_sym_5555]
      ring
  obtain ⟨r1, r2⟩ := eq_zero_of_matrix_submodule_lem_3 pj hU hχ mem
  have va : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℝ, aux_sym_5049 (a + b) = aux_sym_5049 a + aux_sym_5049 b := fun _ _ => rfl
  have aux_sym_4233 : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℝ, aux_sym_5049 (a - b) = aux_sym_5049 a - aux_sym_5049 b := fun _ _ => rfl
  have aux_sym_7755 : ∀ (R : Type) [CommRing R] (A : AuxNs4330 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have aux_sym_9003 : ∀ i j, |(1 : AuxNs4330 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, aux_sym_849, aux_sym_3172, h_step_15509, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [aux_sym_9003 i j, h_step_45629 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [aux_sym_9003 i j, h_step_45629 i j])) (by
      rw [aux_sym_7755, aux_sym_7755, map_add, map_sub, map_one, ← aux_sym_7755, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), aux_sym_4233,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_step_47856]
      module)
  obtain ⟨F', G', aux_sym_5369, h_step_56187, h_step_918, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [aux_sym_7755, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (ne_zero_of_complex_lem_34 _)] at e2
  have aux_sym_4960 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * aux_decl_399 T (aux_sym_8277 q v₀)).trace +
      (∑ j, aux_sym_6386 (aux_decl_399 T (aux_sym_8277 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [trace_complex_lem_2, trace_complex_lem_2, aux_sym_7755, aux_sym_7755 ℂ (1 - χ), map_add, map_sub, map_one, ← aux_sym_7755]
    simp only [transpose_add, transpose_sub, transpose_one, aux_sym_4960, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (aux_decl_399 T (aux_sym_8277 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, aux_sym_9078.aux_sym_6397.aux_lem_32162, ← mul_assoc, mul_left_inj' (ne_zero_of_complex_lem_34 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨aux_sym_2547, ht⟩ := le_of_complex_lem_105 (k := k') (x := ![1, β]) h1 aux_sym_7132 (mul_ne_zero (mul_ne_zero h_step_6593 aux_sym_5369) aux_sym_849)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact h_step_918.mul aux_sym_3172, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_step_15509.mul h_step_56187⟩)
  have := pt.2.1
  have p0 := le_of_complex_lem_16 h0 (of_complex_lem_357 h0 (ne T hT) pt.2.2.2.1).2
  have h_step_22078 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast aux_sym_1177.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, aux_sym_6987.trans (Nat.mul_le_mul_left _ ?_), by simpa using aux_sym_2547 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have aux_sym_1492 : ((Finset.univ : Finset (aux_sym_6975 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (aux_sym_6975 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have aux_sym_10896 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [aux_sym_10896, Nat.cast_add C] at aux_sym_6964
    generalize r * a = b at ht aux_sym_6964
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_6964 (by linarith))
    have := mul_le_mul_of_nonneg_left aux_sym_5944 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg aux_sym_4257 p0, mul_nonneg aux_sym_9620 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end aux_sym_2832.aux_sym_6397
end
section
namespace aux_sym_2832.AuxNs4500
open Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_6662
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 AuxNs474 Le aux_sym_8277 aux_decl_399)
open aux_sym_2832.B (aux_sym_10135 aux_sym_1403 aux_sym_6534 aux_decl_24 aux_sym_3459)
variable {g r M : ℕ}
theorem aux_lem_7936 : aux_sym_2594.Ext → auxDef_6 → AuxNs474 → traceDef_5 → aux_sym_6401 → aux_sym_2594.traceFinrankDef → finrankComplexDef_3 := by
  intro X h0 h1 aux_sym_4253 hds beta g₁
  intro M aux_sym_1573 g₀ r R₀ hR hg₀ hg₁ hr h_step_7053
  obtain ⟨c₂, h_step_9344, hb⟩ := beta g₁ M aux_sym_1573 r R₀ hR hg₁ hr h_step_7053
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := aux_sym_1573.elim fun _ x => x.elim fun _ y => ⟨y.aux_sym_5190.1, y.aux_sym_5190.2.1⟩
  obtain ⟨c₁, h_step_38429, ho⟩ := aux_sym_4253 r R₀ hR hr
  have aux_sym_9946 := X.aux_sym_2765.2.2.1
  have aux_sym_8036 : ∀ {g : ℕ}, ∀ T ∈ aux_sym_10858 g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (aux_sym_358 T) hT.2).1 (aux_sym_4028 T *ᵥ aux_sym_1403 o))
    exact ⟨i, by rw [B.aux_eq_lem_12489 hT]; exact mul_ne_zero hi (B.aux_ne_zero_lem_866 _)⟩
  have aux_sym_1930 : ∀ {g : ℕ}, ∀ T ∈ aux_sym_10858 g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := aux_sym_8036 T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, aux_sym_10896⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (aux_sym_3063 g₁ r M) * Fintype.card (aux_sym_3063 (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [aux_sym_10896, eA]; exact (aux_sym_3620.aux_sym_302 (k := 4) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ ⟨⟨_, h_step_53533, h_step_23122, tb⟩, _, sU, aux_sym_829⟩ ad aux_sym_6589 => ?_⟩
  choose c hc using aux_sym_8036 T₁ t₁
  obtain ⟨S₁, h_step_49459, q₁⟩ := eq_of_complex_lem_217 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) aux_sym_9946 t₀ h_step_49459.neg
  obtain ⟨u₁, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := shift (M := M) aux_sym_9946 t₁ h_step_49459
  have aux_sym_3994 := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ h_step_49459.neg
  rw [neg_neg] at aux_sym_3994
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [aux_sym_3994] at hz
  have hη : ∀ o, co M (T₁ + aux_sym_161 g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_step_45198, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← aux_sym_8753] at ad
  rw [← aux_sym_10939] at aux_sym_6589
  have aux_sym_5940 := hc none
  clear aux_sym_8753 aux_sym_10939 h_step_45198 q₁ aux_sym_3994 hc
  generalize co M T₁ (none, c none) = η at hη aux_sym_5940
  generalize T₁ + aux_sym_161 g₁ S₁ = T at u₁ u4 hz hη ad aux_sym_6589
  have hj : ∀ o x y, ∃ j, co M (T₀ + aux_sym_161 g₀ (-S₁)) (o, x) * co M T (o, y) = co M (aux_sym_4711 T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + aux_sym_161 g₀ (-S₁)) i = co M (aux_sym_4711 T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = aux_sym_638 (co M (aux_sym_4711 T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := aux_sym_8036 _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [aux_sym_638, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := aux_lem_11204 h0 aux_sym_9236 (aux_sym_1930 _ aux_sym_5336)
  have z0 := le_of_complex_lem_21 h0 az
  obtain ⟨aux_sym_3354, aux_sym_3843⟩ := aux_lem_490 h1 az (aux_sym_1930 _ u₀) aux_sym_5940 hx
  obtain ⟨ar, pr⟩ := aux_sym_2832.aux_sym_2594.I.aux_lem_13630 h1 az z0
  obtain ⟨ay, aux_sym_10818⟩ := aux_lem_490 h1 ar (aux_sym_1930 _ u₁) (inv_ne_zero aux_sym_5940) hy
  obtain ⟨h_step_21207, aux_sym_7211⟩ := aux_sym_2832.aux_sym_2594.I.aux_lem_13630 h1 ay (le_of_complex_lem_21 h0 ay)
  have aux_sym_10513 : aux_sym_9152 k (co M (T₀ + aux_sym_161 g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ aux_sym_5940, e, e']; exact aux_sym_9236 j j'
  have ry : aux_sym_9152 k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero aux_sym_5940), e, e']; exact div_mem (aux_sym_9236 _ _) (aux_sym_9236 _ _)
  obtain ⟨D, χ, aux_sym_1531, D1, hχ, hL⟩ := ho L Y h_step_53533 aux_sym_829
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1531.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : aux_sym_3628 r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * aux_sym_9323 T).trace := ⟨_, rfl⟩
  have h_step_48035 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have aux_sym_4170 : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [aux_sym_10896, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) aux_sym_4170
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have aux_sym_1305 : aux_sym_4062 (aux_sym_8277 1 (0 : aux_sym_2832.aux_sym_8656 g₁ r ℤ)) = 0 := by ext i j; simp [aux_sym_4062, aux_sym_8277]
  have step : ∀ (p : Fin r × Fin r) (K : AuxStruct297), FiniteDimensional ℚ K → k ≤ K → ∃ K' : AuxStruct297, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      aux_sym_9507 ![1, ex (S₂ p.1 p.2 / 2)] ∧ complexDef_631 ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (complexDef_631 (aux_sym_638 (co M T)) + 1) := by
    intro p K aux_sym_4889 h_step_55577
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, aux_sym_4889, h_step_55577 aux_sym_3657, fun i j => h_step_55577 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos aux_sym_4170))
      (sU.trans (Submodule.span_mono fun w ⟨aux_sym_3055, Z, aux_sym_2416, aux_sym_9490⟩ => ⟨aux_sym_3055, Z, fun i j => (aux_sym_2416 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), aux_sym_9490⟩))
      (fun w hw => by
        have := ad.2.2
        generalize aux_sym_822 (aux_sym_358 T) = aux_sym_5531 at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, h_step_23122 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [aux_sym_1305, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have aux_sym_4847 : aux_decl_399 T (aux_sym_8277 1 0) = aux_sym_9323 T := by
      rw [aux_decl_399, aux_sym_1305]; ext i j; simp [aux_sym_6869, aux_sym_267]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * aux_decl_399 T (aux_sym_8277 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.aux_lem_4512, aux_sym_4847, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have aux_sym_3759 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := finrank_le_of_complex_lem K₁ aux_sym_3759 m₁
    have h_step_35934 : aux_sym_9507 ![1, ex (S₂ p.1 p.2 / 2)] := aux_lem_11204 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_step_35934, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_step_35934).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (le_of_complex_lem_21 h0 h_step_35934) (Nat.one_le_cast.2 aux_sym_3759)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [le_of_complex_lem_21 h0 h_step_21207]))))
  obtain ⟨K, aux_sym_4889, h_step_55577, aux_sym_7216, aux_sym_2718⟩ := aux_decl_49 k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → aux_sym_3063 g₀ r M → ℂ := fun p i => ex (aux_decl_24 (aux_sym_1403 i.1) p.1 * (S₂ p.1 p.2 * aux_decl_24 (aux_sym_1403 i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, aux_decl_24 (aux_sym_1403 i.1) j = 0 ∨ aux_decl_24 (aux_sym_1403 i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534]
      · simp only [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.aux_eq_lem_5043]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.aux_eq_lem_5043]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, aux_sym_3314⟩ := shift (M := M) aux_sym_9946 t₀ (h_step_49459.neg.add h_step_48035)
  have aux_sym_8790 : co M (T₀ + aux_sym_161 g₀ (-S₁ + S₂)) = fun i => co M (T₀ + aux_sym_161 g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [aux_sym_3314, (shift aux_sym_9946 t₀ h_step_49459.neg).2.2.2.2, B.aux_eq_lem_11177, add_div, B.aux_lem_32162, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, aux_sym_10135, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have h_step_46605 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, h_step_49459.neg.add h_step_48035, ?_, h_step_55577, aux_sym_7216.trans ?_, ⟨v₀, aux_sym_4889, h_step_55577 aux_sym_3657, fun i j => ?_⟩, ?_⟩
  · have := (aux_sym_9204 ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (aux_sym_9323 T) ((aux_sym_9946 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [h_step_46605, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right aux_sym_4170 (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, aux_sym_2718 p hp]
    rw [aux_sym_8790, mul_div_mul_comm]
    exact mul_mem (h_step_55577 (aux_sym_10513 i j)) (div_mem (m i) (m j))
  · rw [aux_sym_8790]
    refine (aux_decl_96 h1 aux_sym_3354 (aux_sym_1930 _ u₀) (fun p => (step p k aux_sym_5555 le_rfl).elim fun _ h => h.2) (fun _ _ => B.aux_ne_zero_lem_866 _) he
      Finset.univ).2.trans ?_
    have aux_sym_3055 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have aux_sym_2416 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have aux_sym_9490 := one_le_pow₀ (n := a) aux_sym_3055
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right aux_sym_2416 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ aux_sym_3055 (Nat.le_add_left _ _)))) (by linarith))
    have aux_sym_4648 := aux_sym_7211.trans (mul_le_mul_of_nonneg_left (aux_sym_10818.trans pr) (Nat.cast_nonneg _))
    rw [h_step_46605, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at aux_sym_4648
    generalize Fintype.card (aux_sym_3063 g₁ r M) * Fintype.card (aux_sym_3063 (g₀ + g₁) r M) = q at aux_sym_4648 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at aux_sym_9490 ⊢
    have h_step_39768 : complexDef_631 (aux_sym_638 (co M T)) + 1 ≤ ((q : ℝ) + 1) * (complexDef_631 (co M (aux_sym_4711 T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_step_39768 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans aux_sym_9490)),
      mul_le_mul_of_nonneg_right aux_sym_9490 z0]
end aux_sym_2832.AuxNs4500
end
