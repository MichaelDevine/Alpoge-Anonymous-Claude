import Proofs.WittVector.WittMvpolySubmoduleDefs

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs377

theorem aux_le_lem_7956 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_step_269 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have h_step_23650 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_step_6837 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_step_39230 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_step_39230 (Nat.le_mul_of_pos_right _ h_step_23650)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_step_6837) h_step_269
    _ = (s * h) ^ 10 := by ring

end AuxNs377

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

theorem aux_le_lem_4077 : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.aux_sym_7896]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem aux_le_lem_3655 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.aux_le_lem_4077
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.fld_2196

theorem aux_le_lem_9225 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.aux_sym_7896]
  exact AuxNs377.aux_le_lem_7956 D.N D.n D.k D.t D.H D.len

theorem aux_le_lem_3246 {a : ℕ} (ha : a < D.len) :
    D.aux_sym_9082 (a + 1) + D.aux_decl_97 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.aux_sym_9082 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold aux_sym_9082
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.aux_decl_97 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem aux_le_lem_8944 {a : ℕ} (ha : a ≤ D.len) :
    D.aux_sym_9082 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.auxDef_2926 := by
  have hk : (D.N + 1) * D.k ≤ D.aux_decl_97 := by unfold aux_decl_97; nlinarith
  unfold aux_sym_9082 auxDef_2926
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.aux_decl_97 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.aux_decl_97 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.aux_decl_97 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.aux_decl_97 * (D.H + 2) ^ D.len +
          D.aux_decl_97 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.aux_decl_97 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.aux_decl_97 * (D.H + 2) ^ (D.len + 1) + D.aux_decl_97 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) + D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := by ring

theorem aux_le_lem_7114 : (D.H + 2) ^ D.len * D.k ≤ D.aux_sym_9082 D.len := by
  have hk : D.k ≤ D.aux_decl_97 := by unfold aux_decl_97; nlinarith
  unfold aux_sym_9082
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.aux_decl_97]
  exact Nat.mul_le_mul_left _ hk

theorem aux_le_lem_8800 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.aux_decl_97 ≤ D.auxDef_2926 := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold auxDef_2926
  calc (D.H + 2) ^ (a + 1) * D.aux_decl_97 ≤ (D.H + 2) ^ (2 * D.len) * D.aux_decl_97 := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.aux_decl_97) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := by ring

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
