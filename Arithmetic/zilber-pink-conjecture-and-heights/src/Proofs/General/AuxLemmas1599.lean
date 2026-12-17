import Proofs.Matrix.MatrixPrimeNormLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open aux_sym_4729 aux_sym_4729.aux_sym_10314
variable [Sc]
section
variable {S : AuxStruct232} {u v : ℕ → ℕ} {a i j : ℕ}
theorem AuxNs1005.aux_sym_8905 (x : aux_sym_5701 S (aux_sym_10453 a) i) : aux_sym_5701 S (aux_sym_4373 (↑) fun _ : ℕ => a) i := aux_sym_5701.alg_hom_eq_lem_367
theorem AuxNs1005.aux_decl_77 (x : aux_sym_5701 S (aux_sym_4373 (↑) u) i) (y : aux_sym_5701 S (aux_sym_4373 (↑) v) j) : aux_sym_5701 S (aux_sym_4373 (↑) fun X => u X + v X) (Nat.add 1 (Nat.add i j)) := aux_sym_5701.h_step_52188
theorem AuxNs1005.pm (x : aux_sym_5701 S (aux_sym_4373 (↑) u) i) (y : aux_sym_5701 S (aux_sym_4373 (↑) v) j) : aux_sym_5701 S (aux_sym_4373 (↑) fun X => u X * v X) (Nat.add 1 (Nat.add i j)) := aux_sym_5701.h_step_13450
theorem AuxNs1005.pp (x : aux_sym_5701 S (aux_sym_4373 (↑) u) i) (y : aux_sym_5701 S (aux_sym_10453 a) j) : aux_sym_5701 S (aux_sym_4373 (↑) fun X => u X ^ a) (Nat.add 1 (Nat.add i j)) := aux_sym_5701.h_step_28386
theorem AuxNs1005.aux_sym_6979 (x : aux_sym_5701 S (aux_sym_4373 (↑) u) i) : aux_sym_5701 S (auxDef_4254 fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i := aux_sym_5701.h_step_8016
theorem AuxNs1005.aux_sym_68 (a : ℕ) (h : a ≤ 16 := by decide) : aux_sym_5701 S (aux_sym_10453 a) 2 := .aux_sym_9211 (T := aux_sym_10453 (16 : ℕ)) (fun _ e => h.trans e) (x := aux_sym_5701.aux_lem_283)
end
theorem aux_le_lem_1135 (n r d c1 c2 aux_sym_10146 aux_sym_10046 : ℕ) : aux_sym_10314.aux_sym_2678 ((aux_sym_10453 n).aux_decl_400 ((aux_sym_10453 r).aux_decl_400 ((aux_sym_10453 d).aux_decl_400 ((aux_sym_10453 c1).aux_decl_400 ((aux_sym_10453 c2).aux_decl_400 ((aux_sym_10453 aux_sym_10146).aux_decl_400 (aux_sym_10453 aux_sym_10046))))))) 999 aux_sym_10453
    fun c : ℕ => ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + aux_sym_10046) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + aux_sym_10046) ^ c1) + 1) ^ n) ^ n * W ^ aux_sym_10046)) ^ (aux_sym_10146 * 4) *
      W ^ aux_sym_10146 + 1) * r ≤ W ^ c := by
  suffices h : ∀ R, n ≤ R → r ≤ R → d ≤ R → c1 ≤ R → c2 ≤ R → aux_sym_10146 ≤ R → aux_sym_10046 ≤ R → ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + aux_sym_10046) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + aux_sym_10046) ^ c1) + 1) ^ n) ^ n * W ^ aux_sym_10046)) ^ (aux_sym_10146 * 4) *
      W ^ aux_sym_10146 + 1) * r ≤ W ^ aux_sym_8743 999 R from
    .aux_decl_157 ⟨_, h (n + r + d + c1 + c2 + aux_sym_10146 + aux_sym_10046) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩ fun R s =>
      ⟨_, le_refl (aux_sym_8743 999 R), h R s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2⟩
  intro R hn hr hd h1 h2 h3 h4
  have i : aux_sym_5701 (aux_sym_10453 R) (aux_sym_4373 (↑) fun X : ℕ => X) 2 := aux_sym_5701.h_step_37871
  have x : ∀ {m}, m ≤ R → aux_sym_5701 (aux_sym_10453 R) (aux_sym_10453 m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have E := AuxNs1005.aux_decl_77 (AuxNs1005.aux_decl_77 (AuxNs1005.pm (AuxNs1005.pm (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 16)) (AuxNs1005.aux_sym_8905 (x h1))) (AuxNs1005.pp (AuxNs1005.aux_decl_77 i (AuxNs1005.pp i (x hd))) (x h2))) (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 2))) (AuxNs1005.pm (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 16)) i)
  have q := AuxNs1005.pp (AuxNs1005.aux_decl_77 (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 1)) (AuxNs1005.aux_sym_8905 (x h4))) (x h1)
  have Y := AuxNs1005.pm (AuxNs1005.pm (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 2)) (AuxNs1005.pp (AuxNs1005.pp (AuxNs1005.aux_decl_77 (AuxNs1005.pm (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 2)) (AuxNs1005.pm (AuxNs1005.aux_decl_77 (AuxNs1005.pm (AuxNs1005.pm (AuxNs1005.pm (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 2)) (AuxNs1005.pp (AuxNs1005.aux_sym_8905 (x hn)) (AuxNs1005.aux_sym_68 4))) q) E) (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 1))) q))
    (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 1))) (x hn)) (x hn))) (AuxNs1005.pp i (x h4))
  exact (AuxNs1005.aux_sym_6979 (AuxNs1005.pm (AuxNs1005.aux_decl_77 (AuxNs1005.pm (AuxNs1005.pp (AuxNs1005.pm (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 4)) Y) (@aux_sym_5701.mul _ _ _ _ _ _ (x h3) (AuxNs1005.aux_sym_68 4))) (AuxNs1005.pp i (x h3))) (AuxNs1005.aux_sym_8905 (AuxNs1005.aux_sym_68 1))) (AuxNs1005.aux_sym_8905 (x hr)))).le R le_rfl _
    (aux_lem_29977 (by decide) le_rfl)
end aux_sym_6671.aux_sym_10278.M
