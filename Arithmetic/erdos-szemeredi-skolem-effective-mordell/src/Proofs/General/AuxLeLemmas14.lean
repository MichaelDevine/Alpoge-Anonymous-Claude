module
public import Proofs.General.AuxLemmas635

@[expose] public section

namespace aux_sym_5167.V.AuxNs391

private lemma aux_le_lem_7571 (a b : ℕ) : a + b + 2 ≤ aux_sym_6031 a b := by
  unfold aux_sym_6031
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

private lemma aux_mono_lem_152 (a : ℕ) : Monotone (aux_sym_6031 a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma aux_le_lem_733 (a b : ℕ) :
    ∀ i, a + 2 + (aux_sym_6031 a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := aux_le_lem_733 a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (aux_sym_6031 a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have aux_sym_4200 : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (aux_sym_6031 a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) aux_sym_4200

namespace AuxNs6762

variable {a : ℕ} {G : ℕ → ℕ}

private lemma aux_le_lem_12 (hG : AuxNs6762 a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((aux_le_lem_7571 a b).trans (hG.2 b))

private lemma aux_le_lem_5421 (hG : AuxNs6762 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.aux_le_lem_12 hij b')

private lemma aux_sym_32 (hG : AuxNs6762 a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _

private lemma aux_sym_351 (hG : AuxNs6762 a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.aux_sym_32 (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private lemma aux_lem_22447 (hG : AuxNs6762 a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : AuxNs57 a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.aux_le_lem_12 (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b

end AuxNs6762

theorem aux_lem_28970 : auxDef_8382 := fun a =>
  ⟨⟨aux_mono_lem_152 a, fun _ => le_rfl⟩,
    fun i b => (by omega : (aux_sym_6031 a)^[i] b ≤ a + 2 + (aux_sym_6031 a)^[i] b).trans
      (aux_le_lem_733 a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.aux_le_lem_5421 hij hb,
      fun _ _ _ _ hx he => hG.aux_sym_32 hx he,
      fun _ _ _ _ hx hy => ⟨hG.aux_sym_351 hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.aux_lem_22447 h⟩⟩

end aux_sym_5167.V.AuxNs391
