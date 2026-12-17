import Proofs.Padic.PadicMatrixAlgHom

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.X
open Matrix Filter Topology
theorem aux_decl_379 {A : Type} [NormedCommRing A] {κ κ' : Type} [Finite κ] [Finite κ'] (M : Matrix κ' κ A) : ∃ c : ℝ, 1 ≤ c ∧ AuxStruct196 c M := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun i : κ' × κ => ‖M i.1 i.2‖).bddAbove
  exact ⟨max 1 c, le_max_left _ _, fun i j => (hc ⟨(i, j), rfl⟩).trans (le_max_right _ _)⟩
variable {p : ℕ} [hp : Fact p.Prime] {S : AuxNs2746 p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem deep (T : S.aux_sym_6951 ζ A) {N : Subgroup S.G} (hN : N ∈ S.𝒪) {ε : ℝ} (e : 0 < ε) : ∃ g ∈ N, S.χ g ≠ 1 ∧ 0 < ‖S.z g‖ ∧ ‖S.z g‖ ≤ ε := by
  obtain ⟨η, h0, h⟩ := (T.aux_sym_9307 N hN).2.2.2
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (lt_min (lt_min e h0) one_pos) (aux_lt_lem_1132 (p := p))
  have n : ‖(p : ℤ_[p]) ^ i‖ = (p : ℝ)⁻¹ ^ i := by rw [norm_pow, PadicInt.norm_p]
  let u : ℤ_[p]ˣ := Units.oneSub ((p : ℤ_[p]) ^ i) (n ▸ hi.trans_le (min_le_right _ _))
  have nu : ‖u.1 - 1‖ = (p : ℝ)⁻¹ ^ i := by rw [← n]; simp [u]
  obtain ⟨g, hg, a⟩ := h u (nu ▸ (hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le)
  have nz : ‖S.z g‖ = (p : ℝ)⁻¹ ^ i := by rw [← nu, AuxNs2746.z, a, PadicInt.norm_def]; simp
  have := pow_pos (aux_lt_lem_13 (p := p)) i
  refine ⟨g, hg, fun b => ?_, nz ▸ this, nz ▸ (hi.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le⟩
  rw [← nz, AuxNs2746.z, b] at this; simp at this
theorem matrix_norm_le_lem_5 {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} {Θ : Matrix κ κ S.Λ} (h : S.AuxNs3605 ρ Θ) :
    ∃ (B B' : Matrix κ κ S.Λ) (U : S.G → Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, 1 ≤ C ∧ B * B' = 1 ∧ B' * B = 1 ∧ ∀ g ∈ N,
      S.up (ρ g) * B.map (S.a g) = B * U g ∧ (∀ k ∈ N, (U g).map (S.a k) = U g) ∧ AuxStruct196 (C * ‖S.z g‖) (U g - 1) ∧
      AuxStruct196 (C * ‖S.z g‖ ^ 2) (B * U g * B' - 1 - S.z g • Θ) := by
  obtain ⟨B, B', C, N, hN, e, hB⟩ := h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨a, a1, ha⟩ := aux_decl_379 B
  obtain ⟨b, aux_sym_8407, hb⟩ := aux_decl_379 B'
  obtain ⟨c, c1, hc⟩ := aux_decl_379 Θ
  have m1 : 1 ≤ max C c := c1.trans (le_max_right _ _)
  have aux_sym_1112 : max C c ≤ b * max C c * a := by
    calc _ = 1 * max C c * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨B, B', fun g => B' * S.up (ρ g) * B.map (S.a g), b * max C c * a, N, hN, m1.trans aux_sym_1112, e, e', fun g hg => ?_⟩
  have x : S.up (ρ g) * B.map (S.a g) = B * (B' * S.up (ρ g) * B.map (S.a g)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.one_mul]
  have z0 := norm_nonneg (S.z g)
  have aux_sym_7014 := (norm_le_of_prime_lem_15 S g).2
  have y := mono (hB g hg).2 (mul_le_mul_of_nonneg_right (le_max_left C c) (by positivity))
  refine ⟨x, fun k hk => by ext i j; exact (hB g hg).1 i j k hk, ?_, ?_⟩
  · have := add (mono y (s := max C c * ‖S.z g‖) (by gcongr; nlinarith))
      (mono (aux_lem_420 (le_refl ‖S.z g‖) hc) (by rw [mul_comm]; gcongr; exact le_max_right _ _))
    have := mul (by positivity) (by positivity) (mul (by positivity) (by positivity) hb this) ha
    rw [sub_add_cancel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e', Matrix.mul_assoc, Matrix.mul_assoc, e',
      Matrix.mul_one, ← Matrix.mul_assoc] at this
    exact mono this (le_of_eq (by ring))
  · rw [← x]; exact mono y (by gcongr)
theorem aux_sym_121 : auxDef_1716 := by
  rintro H p _ S ζ A c T κ _ _ ρ κ' _ _ ρ' L Θ aux_sym_2771 h h' ⟨N₀, h₀, hL⟩
  obtain ⟨B, B', U, C, N₁, h₁, C1, e, e', hB⟩ := matrix_norm_le_lem_5 h
  obtain ⟨D, D', V, E, N₂, h₂, aux_sym_10280, f, f', hD⟩ := matrix_norm_le_lem_5 h'
  obtain ⟨N₃, h₃, l₃⟩ := (T.aux_sym_9307 N₁ h₁).2.2.1 N₂ h₂
  obtain ⟨N, hN, l⟩ := (T.aux_sym_9307 N₃ h₃).2.2.1 N₀ h₀
  have n1 : N ≤ N₁ := (l.trans inf_le_left).trans (l₃.trans inf_le_left)
  have aux_sym_6544 : N ≤ N₂ := (l.trans inf_le_left).trans (l₃.trans inf_le_right)
  obtain ⟨N', hN', l', t⟩ := H p S ζ A c T N hN
  set M := D' * S.up L * B with hM
  have aux_sym_5336 : ∀ g ∈ N, V g * M.map (S.a g) = M * U g := fun g hg => by
    have a : V g = D' * (S.up (ρ' g) * D.map (S.a g)) := by
      rw [(hD g (aux_sym_6544 hg)).1, ← Matrix.mul_assoc, f', Matrix.one_mul]
    have b : D.map (S.a g) * D'.map (S.a g) = 1 := by rw [← aux_lem_16729, f, matrix_eq_lem_238]
    have d : S.up (ρ' g) * S.up L = S.up L * S.up (ρ g) := by rw [← aux_sym_4102, ← aux_sym_4102, hL g (l hg).2]
    calc _ = D' * (S.up (ρ' g) * (D.map (S.a g) * D'.map (S.a g)) * S.up L) * B.map (S.a g) := by
          simp only [a, hM, aux_lem_16729, aux_eq_lem_6579, Matrix.mul_assoc]
      _ = _ := by rw [b, Matrix.mul_one, d]; simp only [hM, Matrix.mul_assoc, (hB g (n1 hg)).1]
  have aux_sym_5555 : ∀ g ∈ N ⊓ S.χ.ker, U g = 1 ∧ V g = 1 := fun g hg => by
    have z : ‖S.z g‖ = 0 := by have : S.χ g = 1 := hg.2; simp [AuxNs2746.z, this]
    exact ⟨sub_eq_zero.1 (aux_sym_11028 fun ε e => mono (hB g (n1 hg.1)).2.2.1 (by rw [z, mul_zero]; exact e.le)),
      sub_eq_zero.1 (aux_sym_11028 fun ε e => mono (hD g (aux_sym_6544 hg.1)).2.2.1 (by rw [z, mul_zero]; exact e.le))⟩
  have p1 : (1 : ℝ) ≤ p ^ 5 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)
  have nN := (T.aux_sym_9307 N hN).1
  obtain ⟨a, a1, ha⟩ := aux_decl_379 (S.up L)
  have main : ∀ γ ∈ N', S.χ γ ≠ 1 → ‖S.z γ‖ ≤ 1 / (2 * p ^ 5 * (C + E)) → M.map (S.a γ) = M := fun γ hγ c1 aux_sym_10448 => by
    have h_step_8605 := l' hγ
    choose! x0 y hy hx hxy _ ny using fun x hx => (t γ hγ c1 x hx).1
    let aux_sym_4831 : Matrix κ' κ S.Λ → Prop := fun X => ∀ g ∈ N ⊓ S.χ.ker, X.map (S.a g) = X
    have fx : ∀ X, aux_sym_4831 X → ∀ i j, S.aux_sym_4831 (N ⊓ S.χ.ker) (X i j) := fun X h i j g hg => congrFun (congrFun (h g hg) i) j
    have fγ : ∀ X, aux_sym_4831 X → aux_sym_4831 (X.map (S.a γ)) := fun X h g hg => by
      have : γ⁻¹ * g * γ ∈ N ⊓ S.χ.ker := by simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem g hg γ⁻¹
      conv_rhs => rw [← h _ this]
      rw [eq_of_matrix_lem_932, eq_of_matrix_lem_932]; congr 3; group
    have aux_sym_6060 : aux_sym_4831 M := fun g hg => by simpa [aux_sym_5555 g hg] using aux_sym_5336 g hg.1
    obtain ⟨u1, aux_sym_8753, aux_sym_10939, -⟩ := hB γ (n1 h_step_8605)
    obtain ⟨v1, v2, v3, -⟩ := hD γ (aux_sym_6544 h_step_8605)
    have z0 := norm_nonneg (S.z γ)
    have hq : p ^ 5 * ((C + E) * ‖S.z γ‖) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at aux_sym_10448; nlinarith
    obtain ⟨d, d1, hd⟩ := aux_decl_379 M
    have key : ∀ n : ℕ, ∃ Y, aux_sym_4831 Y ∧ (M - Y).map (S.a γ) = M - Y ∧ AuxStruct196 (d * (1 / 2) ^ n) Y := fun n => by
      induction n with
      | zero => exact ⟨M, aux_sym_6060, by ext i j; simp, by simpa using hd⟩
      | succ n ih =>
        obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ := ih
        set R := Y * (U γ - 1) - (V γ - 1) * Y.map (S.a γ) with hR
        have aux_sym_10732 : aux_sym_4831 R := fun g hg => by
          simp only [hR, aux_lem_15436, aux_lem_16729, matrix_eq_lem_238, aux_sym_8753 g (n1 hg.1), v2 g (aux_sym_6544 hg.1), aux_sym_2778 g hg, fγ Y aux_sym_2778 g hg]
        have nR : AuxStruct196 (d * (1 / 2) ^ n * ((C + E) * ‖S.z γ‖)) R :=
          aux_sym_60 (mul (by positivity) (by positivity) h_step_28263 (mono aux_sym_10939 (by gcongr; linarith)))
            (by rw [mul_comm]; exact mul (by positivity) (by positivity) (mono v3 (by gcongr; linarith)) (of_matrix_lem_331 T γ h_step_28263))
        have aux_sym_4598 : aux_sym_4831 (R.map y) := fun g hg => by ext i j; exact hy _ (fx R aux_sym_10732 i j) g hg
        have aux_sym_2682 : R = R.map x0 + ((R.map y).map (S.a γ) - R.map y) := by ext i j; exact hxy _ (fx R aux_sym_10732 i j)
        have xR : (R.map x0).map (S.a γ) = R.map x0 := by ext i j; exact hx _ (fx R aux_sym_10732 i j)
        refine ⟨R.map y, aux_sym_4598, ?_, fun i j => (ny _ (fx R aux_sym_10732 i j)).trans ?_⟩
        · have w : (M - R.map y).map (S.a γ) - (M - R.map y) = (M - Y) * U γ - V γ * (M - Y) + R.map x0 := by
            have g1 : M.map (S.a γ) = M - Y + Y.map (S.a γ) := by rw [← y2, aux_lem_15436, sub_add_cancel]
            have g2 := aux_sym_5336 γ h_step_8605
            have aux_sym_8244 : R.map x0 = R - ((R.map y).map (S.a γ) - R.map y) := eq_sub_of_add_eq aux_sym_2682.symm
            rw [g1, Matrix.mul_add] at g2
            rw [aux_lem_15436, g1, aux_sym_8244, Matrix.sub_mul M, ← g2]
            generalize (R.map y).map (S.a γ) = Z
            generalize R.map y = Z'
            rw [hR, Matrix.mul_sub Y, Matrix.sub_mul (V γ), Matrix.mul_one, Matrix.one_mul]
            abel
          have w' : ((M - R.map y).map (S.a γ) - (M - R.map y)).map (S.a γ) = (M - R.map y).map (S.a γ) - (M - R.map y) := by
            rw [w, Matrix.map_add _ (map_add _), xR, aux_lem_15436, aux_lem_16729, aux_lem_16729, y2, aux_sym_8753 γ (n1 h_step_8605), v2 γ (aux_sym_6544 h_step_8605)]
          ext i j
          refine (t γ hγ c1 _ (fx (M - R.map y) (fun g hg => by rw [aux_lem_15436, aux_sym_6060 g hg, aux_sym_4598 g hg]) i j)).2.1 ?_
          exact congrFun (congrFun w' i) j
        · refine (mul_le_mul_of_nonneg_left (nR i j) (by positivity)).trans ?_
          rw [mul_left_comm, pow_succ (1 / 2 : ℝ), ← mul_assoc d]; gcongr
    refine sub_eq_zero.1 (aux_sym_11028 fun ε e => ?_)
    obtain ⟨n, hn⟩ := ((aux_sym_3431 (C := d) (q := 1 / 2) (by norm_num) (by norm_num)).eventually (ge_mem_nhds e)).exists
    obtain ⟨Y, -, y2, h_step_28263⟩ := key n
    have : M.map (S.a γ) - M = Y.map (S.a γ) - Y := by rw [aux_lem_15436] at y2; rw [sub_eq_iff_eq_add.1 y2]; abel
    rw [this]; exact mono (aux_sym_60 (of_matrix_lem_331 T γ h_step_28263) h_step_28263) hn
  refine sub_eq_zero.1 (aux_sym_11028 fun ε e0 => ?_)
  obtain ⟨γ, hγ, c1, z0, aux_sym_10448⟩ := deep T hN' (ε := min (1 / (2 * p ^ 5 * (C + E))) (ε / (a * (C + E)))) (by positivity)
  have g := aux_sym_5336 γ (l' hγ)
  rw [main γ hγ c1 (aux_sym_10448.trans (min_le_left _ _))] at g
  have g' : D * V γ * D' * S.up L = S.up L * (B * U γ * B') := by
    calc _ = D * (V γ * M) * B' := by simp only [hM, Matrix.mul_assoc, e, Matrix.mul_one]
      _ = D * D' * S.up L * (B * U γ * B') := by rw [g]; simp only [hM, Matrix.mul_assoc]
      _ = _ := by rw [f, Matrix.one_mul]
  have aux_sym_5690 : S.z γ ≠ 0 := norm_pos_iff.1 z0
  have w : S.up L * Θ - aux_sym_2771 * S.up L = (S.z γ)⁻¹ • ((D * V γ * D' - 1 - S.z γ • aux_sym_2771) * S.up L -
      S.up L * (B * U γ * B' - 1 - S.z γ • Θ)) := by
    rw [eq_inv_smul_iff₀ aux_sym_5690]
    simp only [Matrix.sub_mul, Matrix.mul_sub, g', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  rw [w]
  refine mono (aux_lem_420 (norm_inv _).le (r := a * ((C + E) * ‖S.z γ‖ ^ 2)) (aux_sym_60 ?_ ?_)) ?_
  · rw [mul_comm]
    exact mul (by positivity) (by positivity) (mono (hD γ (aux_sym_6544 (l' hγ))).2.2.2 (by gcongr; linarith)) ha
  · exact mul (by positivity) (by positivity) ha (mono (hB γ (n1 (l' hγ))).2.2.2 (by gcongr; linarith))
  · have := (le_div_iff₀ (by positivity)).1 (aux_sym_10448.trans (min_le_right _ _))
    calc _ = ‖S.z γ‖ * (a * (C + E)) := by field_simp
      _ ≤ ε := this
end aux_sym_6671.AuxNs3605.X
