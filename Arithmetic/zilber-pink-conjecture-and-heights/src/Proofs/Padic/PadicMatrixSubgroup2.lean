import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicEq
import Proofs.Matrix.MatrixDetSubmoduleEq29

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_3631
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Finset
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 AuxNs34)
open E (aux_sym_274)
open aux_sym_2639 (aux_sym_8252 aux_sym_5717 aux_sym_9275 aux_sym_251)
open aux_sym_6929 (aux_sym_7730 aux_sym_5566 aux_sym_9710 aux_sym_8265 aux_sym_9587)
open aux_sym_6929.Ab (aux_sym_4730)
open A (aux_sym_8874 norm_le_lem_24 aux_sym_6326 aux_sym_3742 aux_decl_65 norm_iff_lem_30)
open aux_sym_2249 (aux_sym_5690 norm_le_lem_229 norm_le_lem_183 aux_sym_6996)
section
variable {n l : ℕ} [Fact l.Prime] {u x : aux_sym_9710 n l} {α β : aux_sym_5566 n} {q M : ℕ}
variable (n l) in
def aux_sym_2706 : Subgroup (aux_sym_9710 n l) := (aux_decl_65 n l).toSubmonoid.units
theorem aux_sym_2730 : x ∈ aux_sym_2706 n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def aux_sym_5777 (u : aux_sym_9710 n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem aux_sym_3679 (h : ‖x.1 - 1‖ < 1) : x ∈ aux_sym_2706 n l := let ⟨_, a, b, c⟩ := aux_lem_8628 h; aux_sym_2730.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem norm_le_lem_325 (h : aux_sym_5777 u) {X : aux_sym_5046 n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem mem_of_norm_lem_3 (h : aux_sym_5777 u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ aux_sym_2706 n l := aux_sym_3679 (by
  have := (norm_le_lem_325 h ((e.trans (norm_le_lem_229 d)).trans_eq (pow_succ _ _))).trans_lt aux_decl_167
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem aux_sym_130 {y : aux_sym_9710 n l} (h : x ∈ aux_sym_2706 n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (aux_sym_1545 (aux_sym_2730.1 h).2 _).trans e
theorem aux_sym_2468 {y : aux_sym_9710 n l} (h : x ∈ aux_sym_2706 n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (aux_sym_10648 (aux_sym_2730.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem norm_eq_lem_75 (c : ℕ) (X : aux_sym_5046 n ℚ) : ‖(aux_sym_274 ((c : ℚ) • X) : aux_sym_5046 n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(aux_sym_274 X : aux_sym_5046 n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (aux_decl_38 ℚ_[l]) _ _)
theorem aux_eq_lem_6871 (α : aux_sym_5566 n) (X : aux_sym_5046 n ℚ) : aux_sym_274 (α⁻¹.1 * X * α.1) = (aux_sym_8265 l α)⁻¹.1 * aux_sym_274 X * (aux_sym_8265 l α).1 :=
  (map_mul (aux_decl_38 ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (aux_sym_8265 l α).1) (map_mul (aux_decl_38 ℚ_[l]) α⁻¹.1 X))
theorem aux_sym_8639 {A : aux_sym_5046 n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • aux_sym_3395 A) (d : ¬ l ∣ q) : ‖(aux_sym_8265 l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := norm_eq_lem_75 (l := l) q (α.1 - 1)
  rw [e, norm_eq_lem_75, aux_sym_2249.aux_sym_9727 d, one_mul] at this
  rw [show (aux_sym_8265 l α).1 - 1 = aux_sym_274 (α.1 - 1) from ((map_sub (aux_decl_38 ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (aux_sym_5690 A)
theorem aux_mem_lem_1321 (h : aux_sym_10647 q α.1) (d : ¬ l ∣ q) : aux_sym_8265 l α ∈ aux_sym_2706 n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := aux_sym_5690 (l := l) A
  have b' := aux_sym_5690 (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, norm_eq_lem_75, aux_sym_2249.aux_sym_9727 d, one_mul] at a' b'
  exact aux_sym_2730.2 ⟨a', b'⟩
theorem aux_lem_16410 (h : aux_sym_10647 q α.1) (h' : aux_sym_10647 M β.1) : aux_sym_10647 (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : aux_sym_5046 n ℤ, aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := map_mul (aux_sym_364 ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem eq_of_norm_lem_10 {X : aux_sym_5046 n ℚ} (h : ∀ l : aux_sym_7730, ‖(aux_sym_274 X : aux_sym_5046 n ℚ_[l])‖ ≤ 1) : ∃ A, aux_sym_3395 A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (aux_sym_6929.AuxNs1318.coprime_lem_18 ((aux_sym_10707 zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem aux_eq_lem_3732 {p : ℕ} {w : ℕ → aux_sym_5527 n} {W W' : aux_sym_5046 n ℚ_[l]} (h : aux_sym_1633 p w W) (h' : aux_sym_1633 p w W') (pp : p.Prime) (aux_sym_838 : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (aux_decl_442 (l := l) 1 e).exists
    have lv := aux_sym_2249.aux_sym_862 pp aux_sym_838 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (aux_sym_274 (aux_sym_3395 (w (3 * l ^ j)).1))]
    exact ((aux_sym_3742 ((aux_sym_8874 (norm_nonneg _)).1 (h _ lv)) ((aux_sym_8874 (norm_nonneg _)).1 (h' _ lv))).trans (norm_le_lem_229 (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem aux_sym_1175 {l : aux_sym_7730} {T : Finset aux_sym_7730} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (aux_sym_5566 n)) (u : ∀ l : aux_sym_7730, aux_sym_9710 n l) (T : Finset aux_sym_7730)
theorem aux_sym_229 (h : ∀ l ∈ T, aux_sym_5777 (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * aux_sym_8265 l α ∈ aux_sym_2706 n l ∧
      ∀ l' : aux_sym_7730, l' ≠ l → aux_sym_8265 l' α ∈ aux_sym_2706 n l' ∧ ‖(aux_sym_8265 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * aux_sym_8265 l g ∈ aux_sym_2706 n l) ∧ (l ∉ T → aux_sym_8265 l g ∈ aux_sym_2706 n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (aux_sym_1175 m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (mem_of_norm_lem_3 (h a b).1 (dvd_prod_of_mem (fun a : aux_sym_7730 => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem aux_decl_413 (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * aux_sym_8265 l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * aux_sym_8265 a s * u a ∈ aux_sym_2706 n a) (J : Finset aux_sym_7730) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * aux_sym_8265 l t * u l ∈ aux_sym_2706 n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * aux_sym_8265 l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, aux_sym_7098⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * aux_sym_8265 a (s * t) * u a = (u a)⁻¹ * aux_sym_8265 a s * u a * ((u a)⁻¹ * aux_sym_8265 a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (aux_sym_7098 a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (aux_sym_2468 ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (aux_sym_130 (aux_sym_7098 a b fun e => m (e ▸ c)) k)
end aux_sym_6671.aux_sym_3065.aux_sym_3631
