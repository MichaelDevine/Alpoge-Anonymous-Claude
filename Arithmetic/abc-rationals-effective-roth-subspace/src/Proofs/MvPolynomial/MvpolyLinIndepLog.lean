import Proofs.MvPolynomial.MvpolyMatrixLinIndep5
import Proofs.NumberField.NumberFieldMvpolyMatrixEq32

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs5931
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037

def auxDef_6041 (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j + 1 => auxDef_6723 A (auxDef_6041 A j) + 2

def auxDef_6713 (m c : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | r + 1 => (2 * auxDef_6713 m c r + 2) ^ c

theorem aux_le_lem_3143 (A L : ℕ) : L + 3 ≤ auxDef_6723 A L := by
  unfold auxDef_6723 aux_sym_9190.AuxNs4048.auxDef_4408
  have h : 0 < 10 ^ 12 * (2 ^ (4 * A + 4) + 1) ^ 3 * 1 := by positivity
  calc L + 3 = 1 * (L + 2 + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem aux_le_lem_6057 (A L : ℕ) : auxDef_6723 A L + 5 ≤ 2 ^ (12 * A + 56) * (L + 3) := by
  unfold auxDef_6723 aux_sym_9190.AuxNs4048.auxDef_4408
  have e : 2 ^ (12 * A + 56) = 17592186044416 * (2 ^ (4 * A + 4)) ^ 3 := by
    rw [← pow_mul, show (17592186044416 : ℕ) = 2 ^ 44 by norm_num, ← pow_add]
    congr 1
    ring
  rw [e]
  have hP : 1 ≤ 2 ^ (4 * A + 4) := Nat.one_le_two_pow
  generalize 2 ^ (4 * A + 4) = P at hP ⊢
  have h1 : (P + 1) ^ 3 ≤ 8 * P ^ 3 :=
    calc (P + 1) ^ 3 ≤ (2 * P) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * P ^ 3 := by ring
  have h2 : 0 < P ^ 3 * (L + 3) := Nat.mul_pos (pow_pos hP 3) (Nat.succ_pos _)
  have h3 : 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) ≤ 8000000000000 * (P ^ 3 * (L + 3)) := by
    have h := Nat.mul_le_mul_right (L + 3) (Nat.mul_le_mul_left (10 ^ 12) h1)
    calc _ = 10 ^ 12 * (P + 1) ^ 3 * (L + 3) := by ring
      _ ≤ 10 ^ 12 * (8 * P ^ 3) * (L + 3) := h
      _ = _ := by ring
  have h4 : 17592186044416 * P ^ 3 * (L + 3) = 17592186044416 * (P ^ 3 * (L + 3)) := by ring
  rw [h4]
  generalize 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) = U at h3 ⊢
  generalize P ^ 3 * (L + 3) = Q at h2 h3 ⊢
  omega

theorem aux_le_lem_8129 (A j : ℕ) : auxDef_6041 A j + 3 ≤ auxDef_6041 A (j + 1) := by
  have h := aux_le_lem_3143 A (auxDef_6041 A j)
  simp only [auxDef_6041]
  omega

theorem aux_mono_lem_24 (A : ℕ) : Monotone (auxDef_6041 A) :=
  monotone_nat_of_le_succ fun j => by have := aux_le_lem_8129 A j; omega

theorem aux_le_lem_9188 (A j : ℕ) : A ≤ auxDef_6041 A j := aux_mono_lem_24 A (Nat.zero_le j)

theorem aux_le_lem_6415 (A j : ℕ) : auxDef_6041 A j + 3 ≤ 2 ^ ((12 * A + 56) * j) * (A + 3) := by
  induction j with
  | zero => simp [auxDef_6041]
  | succ j ih =>
    calc auxDef_6041 A (j + 1) + 3 = auxDef_6723 A (auxDef_6041 A j) + 5 := by simp only [auxDef_6041]
      _ ≤ 2 ^ (12 * A + 56) * (auxDef_6041 A j + 3) := aux_le_lem_6057 A        _
      _ ≤ 2 ^ (12 * A + 56) * (2 ^ ((12 * A + 56) * j) * (A + 3)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem aux_le_lem_8261 (A : ℕ) : auxDef_6041 A A + A + 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
  have h1 := aux_le_lem_6415 A A
  have h2 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
  have h3 : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : 2 ^ A ≤ 2 ^ ((12 * A + 56) * A + A + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : 2 ^ ((12 * A + 56) * A) * (A + 3) ≤ 2 ^ ((12 * A + 56) * A + A + 2) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ h2
  have aux_sym_10106 : 2 ^ ((12 * A + 56) * A + A + 2) * 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h7 := h1.trans h5
  clear h1 h5
  generalize 2 ^ ((12 * A + 56) * A + A + 2) = P at h4 aux_sym_10106 h7
  generalize 2 ^ (100 * (A + 1) ^ 2) = Q at aux_sym_10106
  generalize 2 ^ A = R at h3 h4
  omega

theorem aux_le_lem_9959 (m c : ℕ) (hc : c ≠ 0) : ∀ r, m < auxDef_6713 m c r
  | 0 => Nat.lt_succ_self m
  | r + 1 => (aux_le_lem_9959 m c hc r).trans_le
      ((by omega : auxDef_6713 m c r ≤ 2 * auxDef_6713 m c r + 2).trans (Nat.le_self_pow hc _))

theorem aux_le_lem_1416 (q c : ℕ) (hc : 2 ≤ c) : 4 * q ≤ (2 * q + 2) ^ c :=
  calc 4 * q ≤ (2 * q + 2) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem aux_le_lem_2986 (m c : ℕ) (hc : 1 ≤ c) : ∀ r, auxDef_6713 m c r + 1 ≤
    (m + 2) ^ (3 * c) ^ r
  | 0 => by
    show m + 1 + 1 ≤ (m + 2) ^ (3 * c) ^ 0
    rw [pow_zero, pow_one]
  | r + 1 => by
    have ih := aux_le_lem_2986 m c hc r
    have e1 : 1 ≤ (3 * c) ^ r := Nat.one_le_pow _ _ (by omega)
    have hY : 2 ≤ m + 2 := by omega
    show (2 * auxDef_6713 m c r + 2) ^ c + 1 ≤ _
    rw [pow_succ (3 * c) r]
    generalize auxDef_6713 m c r = q at ih
    generalize (3 * c) ^ r = e at ih e1
    generalize m + 2 = Y at hY ih
    have a : 2 * q + 2 ≤ Y ^ (e + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (Y ^ e) hY
      omega
    have b : (2 * q + 2) ^ c ≤ Y ^ ((e + 1) * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left a c
    have p : 1 ≤ (2 * q + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have d : 2 * Y ^ ((e + 1) * c) ≤ Y ^ ((e + 1) * c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hY
    have f : Y ^ ((e + 1) * c + 1) ≤ Y ^ (e * (3 * c)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

theorem aux_le_lem_343 (A : ℕ) : (3 * 2 ^ 2 ^ auxDef_6041 A A) ^ A ≤ aux_sym_9341 A := by
  have hL := aux_le_lem_8261 A
  have e : aux_sym_9341 A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize auxDef_6041 A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  have h1 : 3 * 2 ^ 2 ^ L ≤ 2 ^ (2 ^ L + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h2 : (2 ^ L + 2) * A ≤ 2 ^ (L + 2 + A) := by
    rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h := Nat.one_le_two_pow (n := L)
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    generalize 2 ^ L = P at h
    generalize 2 ^ A = Q at hA
    nlinarith [Nat.mul_le_mul (show P + 2 ≤ 4 * P by omega) hA]
  have h3 : L + 2 + A ≤ 2 ^ N := by omega
  calc (3 * 2 ^ 2 ^ L) ^ A ≤ (2 ^ (2 ^ L + 2)) ^ A := Nat.pow_le_pow_left h1 A
    _ = 2 ^ ((2 ^ L + 2) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 2 + A) := Nat.pow_le_pow_right two_pos h2
    _ ≤ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h3)

theorem aux_le_lem_10268 (A : ℕ) : 2 ^ 2 ^ auxDef_6041 A A ≤ aux_sym_9341 A := by
  have hL := aux_le_lem_8261 A
  have e : aux_sym_9341 A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize auxDef_6041 A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem aux_le_lem_6184 {F s : ℕ} (hs : s ≤ F) : (2 ^ 2 ^ F * s + 1 + 1) ^ 2 ≤ 2 ^ 2 ^ (F + 2) := by
  have h1 : s + 2 ≤ 2 ^ 2 ^ F := by
    have a : F < 2 ^ F := Nat.lt_two_pow_self
    have b : 2 ^ F < 2 ^ 2 ^ F := Nat.lt_two_pow_self
    omega
  have e : (2 ^ 2 ^ F * 2 ^ 2 ^ F) ^ 2 = 2 ^ 2 ^ (F + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    rw [pow_add 2 F 2]
    ring
  rw [← e]
  have hK : 1 ≤ 2 ^ 2 ^ F := Nat.one_le_two_pow
  generalize 2 ^ 2 ^ F = K at h1 hK
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left K h1]) 2

theorem aux_lem_30828 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_8528.aux_sym_270 X b P)
    (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X') (hb : b ≤ b') : aux_sym_8528.aux_sym_270 X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_26865 b'))⟩

theorem of_mvpoly_lem_327 {X b : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ}
    (h : aux_sym_8528.aux_sym_270 X b P) : aux_sym_8528.aux_sym_270 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have e : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h =>
        Finsupp.mapDomain_injective hf h]
    exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
  exact (show aux_sym_8528.mvpolyCoeffSumDef_18 (rename f P) = aux_sym_8528.mvpolyCoeffSumDef_18 P from e) ▸ h.2

theorem aux_lem_22205 {X b b' s : ℕ} {u : Fin s → ℚ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : aux_sym_8528.mvpolyDef_257 X b u) : aux_sym_8528.mvpolyDef_257 X b' u := by
  obtain ⟨H, H0, hH, he⟩ := h
  exact ⟨H, H0, aux_lem_30828 hH hX le_rfl hb, he⟩

def aux_sym_329 {ι : Type} (T : Finset ι) : Fin T.card ↪ ι :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem mem_of_finset_card_lem_3 {ι : Type} (T : Finset ι) (a : Fin T.card) : aux_sym_329 T a ∈ T := (T.equivFin.symm a).2

theorem finset_eq_lem_31 {ι : Type} (T : Finset ι) : Finset.univ.map (aux_sym_329 T) = T := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_map.2 ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact mem_of_finset_card_lem_3 T a
  · simp [aux_sym_329]

end aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs5931

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037
open AuxNs5931 (auxDef_6041 auxDef_6713)

theorem aux_lem_25931 : AuxNs5931 := by
  classical
  intro hC hS A m k ι Φ _ _ y ξ t J hA hk hξ hy aux_sym_5952
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ 2 ^ AuxNs5931.auxDef_6041 A A := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by
    rw [hc]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos
        (Nat.one_le_two_pow (n := AuxNs5931.auxDef_6041 A A)))
  have hP1 : c ≤ aux_sym_9341 A := by rw [hc]; exact AuxNs5931.aux_le_lem_10268 A
  have hP2 : (3 * c) ^ A ≤ aux_sym_9341 A := by rw [hc]; exact AuxNs5931.aux_le_lem_343 A
  have aux_sym_10160 : ∀ n ≤ AuxNs5931.auxDef_6041 A A, 2 ^ 2 ^ n ≤ c := fun n hn => by
    rw [hc]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hn)
  clear hc
  generalize aux_sym_9341 A = E at aux_sym_5952 hP1 hP2 ⊢
  have aux_sym_10209 : ∀ r j (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (X : ℕ), j + r = A → T.card ≤ r →
      (∀ a, t a ∈ T) → 2 ≤ X → (∀ i, aux_sym_8528.aux_sym_270 X (2 ^ 2 ^ AuxNs5931.auxDef_6041 A j) (ρ i)) →
          mvpolyFinsetAevalDef_14 T ρ y →
      (AuxNs5931.auxDef_6713 m c r : ℝ) * Real.log X ≤ J → logDef_88 m E J (y ∘ t) ∨
        ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧ LinearIndependent ℚ v ∧ mvpolyAevalDef_53 ξ y v (2 * J) := by
    intro r
    induction r with
    | zero =>
      intro j T ρ X _ hT ht
      exact absurd (Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩) (by omega)
    | succ r ih =>
      intro j T ρ X h_step_39101 hT ht hX hρ hE h_step_7003
      have hs : 0 < T.card := Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩
      have L1 : AuxNs5931.auxDef_6041 A (j + 1) ≤ AuxNs5931.auxDef_6041 A A :=
          AuxNs5931.aux_mono_lem_24 A (by omega)
      have aux_sym_867 := AuxNs5931.aux_le_lem_9188 A j
      have aux_sym_10335 := AuxNs5931.aux_le_lem_3143 A (AuxNs5931.auxDef_6041 A j)
      have hF : auxDef_6723 A (AuxNs5931.auxDef_6041 A j) + 2 ≤ AuxNs5931.auxDef_6041 A A := L1
      have q0 := AuxNs5931.aux_le_lem_9959 m c (by omega) r
      have aux_sym_7933 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have aux_sym_8921 : 2 ^ 2 ^ auxDef_6723 A (AuxNs5931.auxDef_6041 A j) ≤ c := aux_sym_10160 _ (by omega)
      have h_step_23302 : 2 ^ 2 ^ (auxDef_6723 A (AuxNs5931.auxDef_6041 A j) + 2) ≤ c := aux_sym_10160 _ hF
      have aux_sym_10764 : (2 * AuxNs5931.auxDef_6713 m c r + 2) ^ 2 ^ 2 ^ auxDef_6723 A
          (AuxNs5931.auxDef_6041 A j) ≤
          AuxNs5931.auxDef_6713 m c (r + 1) :=
        Nat.pow_le_pow_right (by omega) aux_sym_8921
      have h4 : 4 * AuxNs5931.auxDef_6713 m c r ≤ AuxNs5931.auxDef_6713 m c (r + 1) :=
          AuxNs5931.aux_le_lem_1416 _ c c2
      have h_step_6129 : ((4 * AuxNs5931.auxDef_6713 m c r : ℕ) : ℝ) ≤ AuxNs5931.auxDef_6713 m c
          (r + 1) := Nat.cast_le.2 h4
      push_cast at h_step_6129
      have step := hS A (AuxNs5931.auxDef_6041 A j) (2 * AuxNs5931.auxDef_6713 m c r) X T.card
          ι Φ
          (AuxNs5931.aux_sym_329 T) ρ y ξ J hA aux_sym_867 hs
        hX hρ (by rw [AuxNs5931.finset_eq_lem_31]; exact hE) hξ hy
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_10764) aux_sym_7933) h_step_7003)
      rcases step with ⟨v, aux_sym_6589, hfr⟩ | hrel
      · right
        refine ⟨T.card, v, ?_, aux_sym_6589, hfr⟩
        have h := Finset.card_le_card (s := Finset.univ.map t) (t := T) fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact ht a
        simpa using h
      · obtain ⟨X', h_step_26865, hX1, hX2⟩ := aux_sym_8528.AuxNs1150.aux_lem_29971 (J := J)
            (Q := AuxNs5931.auxDef_6713 m c r)
          ((Nat.zero_le m).trans_lt q0) hX (le_trans (mul_le_mul_of_nonneg_right h_step_6129 aux_sym_7933) h_step_7003)
        have hX' : 2 ≤ X' := hX.trans h_step_26865
        obtain ⟨H, H0, hH, aux_sym_9913⟩ := aux_sym_8528.AuxNs1150.of_log_lem_5 hs
            (by omega) hX' hX2 hrel
        have hinj := (AuxNs5931.aux_sym_329 T).injective
        have hb : T.card ≤ auxDef_6723 A (AuxNs5931.auxDef_6041 A j) := by omega
        have hb2 := AuxNs5931.aux_le_lem_6184 hb
        have cut := hC X' (2 ^ 2 ^ auxDef_6723 A (AuxNs5931.auxDef_6041 A j) * T.card + 1) k ι T ρ y t
            (rename (AuxNs5931.aux_sym_329 T) H)
          hX' hE (fun h => H0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
          ((vars_rename _ H).trans fun x hx => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            exact AuxNs5931.mem_of_finset_card_lem_3 T a)
          (AuxNs5931.of_mvpoly_lem_327 hinj hH) (by rw [aeval_rename]; exact aux_sym_9913)
        rcases cut with aux_sym_1417 | ⟨j', h_step_17723, h_step_27053, R, hR, h_step_42058⟩
        · left
          refine ⟨X', hX', le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q0.le)
            (Real.log_natCast_nonneg _)) hX1, AuxNs5931.aux_lem_22205 (by omega) ?_ aux_sym_1417⟩
          exact ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans
              (hb2.trans (h_step_23302.trans hP1))
        · refine ih (j + 1) (T.erase j') (Function.update ρ j' R) X' (by omega) ?_ ?_ hX' ?_ h_step_42058 hX1
          · rw [Finset.card_erase_of_mem h_step_17723]
            omega
          · exact fun a => Finset.mem_erase.2 ⟨fun h => h_step_27053 ⟨a, h⟩, ht a⟩
          · intro i
            rw [Function.update_apply]
            split_ifs with hi
            · exact AuxNs5931.aux_lem_30828 hR (by omega) le_rfl hb2
            · exact AuxNs5931.aux_lem_30828 (hρ i) (by omega) h_step_26865
                (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
                  (AuxNs5931.aux_mono_lem_24 A (Nat.le_succ j))))
  have hQ : AuxNs5931.auxDef_6713 m c A + 1 ≤ (m + 2) ^ E :=
    (AuxNs5931.aux_le_lem_2986 m c (by omega) A).trans
      (Nat.pow_le_pow_right (by omega) hP2)
  refine aux_sym_10209 A 0 Finset.univ (fun _ => 0) 2 (by omega) (by rw [Finset.card_univ]; omega)
    (fun a => Finset.mem_univ _) le_rfl (fun _ => ⟨by simp, by simp [aux_sym_8528.mvpolyCoeffSumDef_18]⟩)
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v aux_sym_6589 _ => funext fun l =>
        aux_sym_6589 l (Finset.mem_univ l)⟩ ?_
  have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    rw [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc (AuxNs5931.auxDef_6713 m c A : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
      AuxNs5931.auxDef_6713 m c A * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((m + 2) ^ E : ℕ) := by rw [mul_one]; exact Nat.cast_le.2 (by omega)
    _ ≤ J := aux_sym_5952

end aux_sym_4781.aux_sym_2335.AuxStruct14
