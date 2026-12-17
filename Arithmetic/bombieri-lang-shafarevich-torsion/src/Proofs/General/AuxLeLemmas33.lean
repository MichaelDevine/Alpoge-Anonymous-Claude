import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.MvPolynomial.MvpolyMatrixLogLe
set_option autoImplicit false

namespace AuxNs6005.Z
open AuxNs3482 AuxNs3482.C Function
attribute [local irreducible] aux_sym_8248
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem AuxNs915 (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  aux_le_lem_2495 ((show c + x + 4 ≤ y + 65536 by omega).trans (aux_le_lem_8309 9 _))
theorem aux_le_lem_6157 (x : ℕ) : x ≤ W x := (aux_le_lem_4708 0 x).trans (AuxNs915 0)
theorem aux_lem_19003 : Monotone W := fun _ _ h => aux_le_lem_2757 (aux_le_lem_5015 le_rfl h) 1
theorem aux_le_lem_3138 {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (aux_lem_19003.iterate a h').trans (aux_lem_19003.monotone_iterate_of_le_map (aux_le_lem_6157 y) h)
theorem aux_lem_28344 (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem aux_sym_8482 {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (aux_sym_6643 : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg aux_sym_6643 (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have aux_sym_7338 : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 aux_sym_7338, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg aux_sym_7338 (show 0 ≤ m by linarith)]
theorem aux_lem_10234 : auxDef_11600 := fun aux_sym_2804 aux_sym_7737 aux_sym_4440 aux_sym_8571 aux_sym_838 cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, aux_sym_5952⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ aux_le_lem_4708 _ _
  have a2 : k₁ ≤ J := aux_sym_5952 ▸ aux_le_lem_3138 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ aux_le_lem_3138 (a := 0) (b := 4) (by omega) le_rfl
  have aux_sym_6438 := aux_le_lem_6157 u
  obtain ⟨M', D₁, o₁, x₁⟩ := aux_sym_2804 M κ δ D k _ ok (W u) (((aux_sym_2321 62 (aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 (x := W u) 0)).add (Le.aux_decl_256 (aux_le_lem_4708 0 _)))
    le_rfl)).trans (AuxNs915 62 le_rfl)).trans (by
      rw [hu, aux_sym_5952]
      refine (iterate_add_apply W 6 _ _).ge.trans ((aux_le_lem_3138 le_rfl (h₁.trans_le (AuxNs915 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (aux_le_lem_3138 (aux_decl_769 3 103 ((Le.add Le.aux_sym_373 (Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_sym_2321 103 h₁.le)))).add (Le.aux_lem_283 (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (aux_lem_30024 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : aux_sym_9860 M' κ δ), D.AuxNs149 k₁ (W u) → D.aux_sym_9930 → ¬ D.AuxNs1402 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (aux_sym_4440 _ _ _ D _ _ o).2 u ((aux_sym_2321 8 (aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 (x := u) 0)).add (Le.aux_decl_256 (aux_le_lem_4708 0 _))) le_rfl)).trans (AuxNs915 8 le_rfl))
    | succ n ih =>
      intro D o aux_sym_4537 lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have aux_sym_7338 : 0 ≤ U := by linarith
      obtain ⟨j, aux_sym_7167, aux_sym_4350, ⟨aux_sym_2765⟩⟩ := aux_sym_8571 _ _ _ D _ _ o (AuxNs915 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => aux_lem_19003 (aux_lem_19003 (aux_le_lem_5015 le_rfl h))) fun x => (aux_le_lem_5015 (by omega) le_rfl).trans ((aux_le_lem_6157 _).trans (aux_le_lem_6157 _))
      replace aux_sym_4350 := (aux_sym_4350.trans (aux_lem_28344 (c := 3) aux_lem_19003 (fun x => aux_lem_19003 (aux_lem_19003 (AuxNs915 95 le_rfl))) _ _)).trans aux_sym_5952.ge
      have aux_sym_8407 : W (W (W (T 95 j))) ≤ u := hu ▸ aux_lem_19003 (aux_lem_19003 (aux_lem_19003 (AuxNs915 95 aux_sym_4350)))
      have aux_sym_6691 := (aux_le_lem_6157 _).trans (aux_le_lem_6157 (W (T 95 j)))
      have aux_sym_5404 := aux_le_lem_6157 (W (W (T 95 j)))
      have aux_sym_9087 : T 50 j ≤ T 95 j := aux_le_lem_5015 (by omega) le_rfl
      have aux_sym_7089 := aux_le_lem_4708 40 k₁
      have aux_sym_4226 := aux_le_lem_4708 50 j
      have aux_sym_3940 : 65536 ≤ T 95 j := aux_lem_30024 _ _
      obtain ⟨aux_sym_8905⟩ := aux_sym_838 _ _ _ D _ _ o _ j _ _ _ aux_sym_7089 aux_sym_7167 aux_sym_9087 le_rfl (by omega) (by linarith) lo aux_sym_2765
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := aux_decl_769 4 91 (Le.mul Le.aux_sym_373
        (((Le.aux_decl_256 (aux_le_lem_5015 (by omega) (by omega))).mul ((Le.aux_decl_256 (aux_sym_2321 91 le_rfl)).mul (Le.aux_decl_256 (aux_sym_2321 91 le_rfl)))).mul
          (Le.aux_decl_256 (aux_le_lem_5015 (by omega) aux_sym_7167))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((aux_decl_769 2 0 ((Le.aux_decl_256 (aux_sym_8093 0 aux_sym_6691)).mul ((Le.aux_decl_256 (aux_le_lem_4708 0 _)).add Le.aux_sym_373)) le_rfl).trans (AuxNs915 _ le_rfl)).trans aux_sym_8407
      have aux_sym_10146 := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((aux_sym_2321 33 (aux_decl_769 2 0 (((Le.aux_decl_256 (aux_sym_8093 (x := u) 0)).add (Le.aux_decl_256 (aux_sym_8093 0))).add
        (Le.aux_decl_256 (aux_sym_8093 0 aux_sym_8407))) le_rfl)).trans (AuxNs915 33 le_rfl)) (by positivity) aux_sym_8905
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (aux_lem_30024 a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have aux_sym_838 := p 20 (T 50 j)
      have aux_sym_2364 := p 4 (T 40 k₁)
      have aux_sym_7726 := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace aux_sym_7737 := fun g U => aux_sym_7737 _ _ _ D _ _ o g U aux_sym_4537 (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have aux_sym_8279 := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 aux_sym_10146 p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 aux_sym_8279 en aux_sym_7737
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le aux_sym_838 (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 aux_sym_4537 aux_sym_10146
      obtain ⟨D', o', h_step_22784, lo'⟩ := aux_sym_7737 g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' h_step_22784 fun z hz => (lo' z hz).trans (aux_sym_8482 (by positivity) aux_sym_2364 aux_sym_7726 aux_sym_8279 c1 c2)
  obtain ⟨U, hU⟩ := (aux_sym_4440 _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end AuxNs6005.Z
