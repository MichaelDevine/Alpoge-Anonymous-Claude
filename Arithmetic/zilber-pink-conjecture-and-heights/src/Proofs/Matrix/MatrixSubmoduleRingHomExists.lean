import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15
import Proofs.Matrix.MatrixSubmoduleRingHomLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.B.AuxNs4604
open Matrix Finset aux_sym_2281 aux_sym_2281.B aux_sym_2281.MatrixSubmoduleNs
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_decl_822 aux_sym_108 aux_sym_5808 toR aux_sym_345 aux_sym_7570 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_3740 AuxNs5361 aux_sym_11004 aux_sym_5787 AuxNs1940 AuxNs313 aux_sym_387 AuxNs143)
open AuxNs383 (AuxStruct196 aux_sym_833)
open AuxNs383.AuxNs2791 (aux_lem_12031 aux_lem_33209 aux_lem_7557 aux_lem_17349)
open aux_sym_3620 (aux_sym_6058 E Le aux_sym_302 up aux_sym_8093)
open aux_sym_6671 (MatrixSumStruct aux_sym_8060 aux_sym_2711)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}
theorem matrix_exists_lem_4 (aux_sym_2187 : aux_sym_6390) (lin : aux_sym_556) {L : MatrixSumStruct n} {J₀ : Fin n → ℝ} {c : aux_sym_280 L J₀ g m} (h₀ : J₀ ∈ aux_sym_8060 L) {R : ℕ} (b : aux_sym_6058 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, aux_sym_4554 R (c.ρ i a b)) (h2 : ∀ i a b, aux_sym_4554 R (c.z i a b)) {a : aux_sym_5458 g}
    (z : a ∈ aux_sym_1148 c.aux_sym_260) (h : AuxNs1940 (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, aux_sym_2711 M X 1 ∧ aux_sym_3505 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (aux_sym_6975 g × aux_sym_6975 g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have aux_sym_7835 : ∀ u p, (A *ᵥ u) p = (aux_sym_3178 ℚ c (u ∘ .inl) + aux_sym_10856 ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := aux_eq_lem_14169 c h₀ (aux_lem_13279 c _) (aux_lem_13279 c _) (Matrix.ext fun i j => (aux_sym_7835 (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (aux_sym_7835 _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (aux_sym_7835 (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := aux_sym_713 (f := fun p : Fin n × aux_sym_6975 g × aux_sym_6975 g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := aux_sym_713 (f := fun p : Fin n × aux_sym_6975 g × aux_sym_6975 g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4059.1 h
  have r : ∀ j, c.ρ j = aux_sym_3178 ℚ c (Pi.single j 1) + aux_sym_10856 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, aux_sym_3178, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), aux_sym_4629 ℝ a (toR (c.ρ j)) =
      aux_sym_3178 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + aux_sym_10856 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (aux_iff_lem_1141 c _).1 ((((aux_sym_2187 g).2.2 c.aux_sym_260).2.1 (aux_sym_4629 ℚ a (c.ρ j))).1 (by
      rw [aux_eq_lem_2889]
      exact nz z _ (Submodule.subset_span ⟨_, (aux_iff_lem_1141 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : AuxNs196 g ℤ →+* AuxNs196 g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, aux_sym_4629 ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : aux_sym_7081 ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have aux_sym_7858 : aux_sym_4629 ℚ a (c.ρ j) = c.ρ j + (aux_sym_7081 ℚ a * c.ρ j - c.ρ j * aux_sym_7081 ℚ a) * aux_sym_7081 ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), aux_eq_lem_2787, mul_one, add_sub_cancel, aux_eq_lem_3197]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [aux_sym_7858, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = aux_sym_7081 ℚ a⁻¹ from rfl]
      generalize aux_sym_7081 ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← aux_eq_lem_2889, e, aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_15426]
    refine congrArg (aux_sym_3178 ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := aux_eq_lem_9725 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show aux_sym_3178 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem aux_lem_10039 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (p : auxDef_2992) (o : auxDef_3747) :
    aux_sym_556 → auxDef_4243 → aux_sym_3620.auxDef_8300 → aux_sym_4729.AuxNs4685.auxDef_5091 := by
  rintro lin aux_sym_9054 aux_sym_2767 D g m c R aux_sym_10648 sz ⟨t, t0, t1, red⟩ τ aux_sym_4565
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_9054 D g m c R aux_sym_10648 sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := aux_sym_10648
  obtain ⟨aux_sym_533, aux_sym_6506, h1, h2⟩ := sz
  have aux_sym_1403 : ∀ {q}, aux_sym_4554 R q → aux_sym_4554 (E 1 R) q := fun h => ⟨aux_sym_8093 1 h.1, aux_sym_8093 1 h.2⟩
  have aux_sym_1252 := fun M a => matrix_exists_lem_4 (M := M) aux_sym_2187 lin D.mem (b.E 1) (aux_sym_3620.aux_sym_10407 b ((((Le.aux_decl_256 aux_sym_533).add (.aux_decl_256 aux_sym_533)).mul ((Le.aux_decl_256 aux_sym_533).add (.aux_decl_256 aux_sym_533)) :
    Le 2 R _).mono)) (aux_sym_3620.aux_sym_10407 b (((Le.aux_decl_256 nR).add (.aux_decl_256 aux_sym_6506) : Le 1 R _).mono)) (fun _ _ _ => aux_sym_1403 (h1 _ _ _))
    (fun _ _ _ => aux_sym_1403 (h2 _ _ _)) (a := a)
  have dl := fun δ τ => aux_lem_14929 aux_sym_1247 aux_sym_10256 aux_sym_9088 aux_sym_6849 (aux_sym_2767 g t R b aux_sym_533 t0 t1) red (aux_decl_282 aux_sym_3490 (aux_lem_16505 c l1)) aux_sym_6544 (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have aux_sym_8753 : E 1 (E 1 R) ≤ E 16 R := up (aux_sym_3620.aux_eq_lem_9873 1 1 R).le
  have aux_sym_10939 : E 12 R ≤ E 16 R := up le_rfl
  have u4 := aux_sym_8093 16 aux_sym_533
  generalize E 1 (E 1 R) = x at aux_sym_1252 aux_sym_8753
  generalize E 1 R = y, E 12 R = w at aux_sym_1252 dl u1 aux_sym_10939
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (aux_sym_302 (k := 16) b (aux_sym_2926 u1 aux_sym_8753 aux_sym_10939 u4 n1)), fun M _ aux_sym_7414 δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ aux_sym_1148 c.aux_sym_260 := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (aux_sym_4565 x₀ hx).1 (e ▸ (aux_sym_4565 x' hx').1))
  replace h : AuxNs1940 (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := aux_sym_1252 M δ z h
  obtain ⟨X', -, hX'⟩ := aux_sym_1252 M δ⁻¹ (inv_mem z) (aux_lem_17349 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((aux_eq_lem_11082 D.mem (aux_lem_6207 hX hX') (by rw [mul_inv_cancel]; exact aux_lem_19186)).trans aux_eq_lem_9070.symm))
  have aux_sym_1524 := aux_lem_2494 D.mem l1 aux_sym_1247 p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨aux_sym_1524, cg⟩, Subgroup.subset_closure ⟨aux_sym_1524, fun i j => (Int.natCast_dvd_natCast.2 aux_sym_7414).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := aux_sym_4565 _ (aux_sym_1524.2.subset ⟨y, hy, rfl⟩)
  have v2 := aux_lem_25202 D.mem l1 aux_sym_1247 p hX (aux_sym_4565 y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end aux_sym_4729.B.AuxNs4604
