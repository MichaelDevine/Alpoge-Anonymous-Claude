import Proofs.MatrixLinear.TMatrixEq766

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev zmodZmodDef (N : ℕ) : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrix_eq_lem_1104 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} : TensorLiouvilleNs68 N A B ↔ zmodZmodDef N A = zmodZmodDef N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem artin_galois_ne_zero_lem_280 {D : ℤ} {Z : AbelianHeightsNs14 g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem core_arithmetic_eq_zero_lem_196 {N : ℕ} {A : AbelianHeightsNs14 g ℤ} : zmodZmodDef N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => artin_galois_ne_zero_lem_280 fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def polynomial_rings_ne_zero_of_matrix_abs_lem (𝔩 : Lie g) : Submodule ℤ (AbelianHeightsNs14 g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem IsAbsExistsPred10 {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : AbelianHeightsNs14 g ℤ} (h : combinatoricsGraphDef_32 (c • A) ∈ 𝔩) : combinatoricsGraphDef_32 A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (matrix_eq_lem_1510 c A ▸ h)

theorem finrank_eq_lem_128 (𝔩 : Lie g) : Module.finrank ℤ (polynomial_rings_ne_zero_of_matrix_abs_lem 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (polynomial_rings_ne_zero_of_matrix_abs_lem 𝔩)
  let f : polynomial_rings_ne_zero_of_matrix_abs_lem 𝔩 →ₗ[ℤ] AbelianHeightsNs14 g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (polynomial_rings_ne_zero_of_matrix_abs_lem 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (core_arithmetic_exists_lem_626 h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := tensorLiouvilleDef_6 A
      have hB : combinatoricsGraphDef_32 B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (AbelianHeightsNs14 g (ZMod N)) :=
  ((zmodZmodDef N).toAddMonoidHom.comp (polynomial_rings_ne_zero_of_matrix_abs_lem 𝔩).subtype.toAddMonoidHom).range

theorem finrank_card_eq_lem_28 {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← finrank_eq_lem_128, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => core_arithmetic_eq_zero_lem_196.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, IsAbsExistsPred10 (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem abs_le_of_sum_lem {u u' : ℕ → AbelianHeightsNs14 g ℤ} {𝔩 h_step_hyp_27536 : Lie g} (h : ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1)
    (hc : CombinatoricsGraphNs26 u (matrix_linear_le_lem_32 𝔩) (matrix_linear_le_lem_32 h_step_hyp_27536)) (hr : Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩) :
    CombinatoricsGraphNs26 u' (matrix_linear_le_lem_32 h_step_hyp_27536) (matrix_linear_le_lem_32 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := matrix_eq_lem_1104.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨zmodZmodDef N (u N) * x * zmodZmodDef N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show zmodZmodDef N B = zmodZmodDef N (u N) * zmodZmodDef N A * zmodZmodDef N (u' N) from ?_⟩
      rw [← map_mul, matrix_eq_lem_1104.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N h_step_hyp_27536))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => zmodZmodDef N (u' N) * z.1 * zmodZmodDef N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (zmodZmodDef N (u' N)) (zmodZmodDef N (u N)), mul_one] using this),
      by rw [finrank_card_eq_lem_28 hN, finrank_card_eq_lem_28 hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, matrix_eq_lem_1104.2 ?_⟩
  rw [map_mul, map_mul, ← show zmodZmodDef N (u N) * zmodZmodDef N A * zmodZmodDef N (u' N) = zmodZmodDef N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem matrix_linear_eq_lem_3218 {N : ℕ} {A B Y : AbelianHeightsNs14 g ℤ} (h : (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B) * combinatoricsGraphDef_32 Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← matrix_eq_lem_772, ← matrix_eq_lem_772, matrix_linear_eq_lem_4956, matrix_linear_eq_lem_4956,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem matrix_linear_dvd_lem_14 {N : ℕ} {a a' x x' y y' : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N (a' * a) 1) (hx : TensorLiouvilleNs68 N (a * x) (x' * a))
    (hy : TensorLiouvilleNs68 N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [matrix_eq_lem_1104, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (zmodZmodDef N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (zmodZmodDef N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem linear_recurrence_eq_lem_486 : CoreArithmeticNs124 := fun g u u' 𝔩 h_step_hyp_27536 h hc hr => by
  refine ⟨abs_le_of_sum_lem h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, core_arithmetic_lt_lem_528⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨SchemesCurvesNs650, log_sum_prod_exists_lem, polynomial_rings_le_lem_1078⟩ := core_arithmetic_lt_lem_528 A'
  obtain ⟨constantZero, m0, artin_galois_eq_lem_252⟩ := dX (u' D * A' * u D)
  obtain ⟨WittSubspaceNs1172, m1, c1⟩ := hc D hD constantZero m0
  have CoreArithmeticNs646 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have abelian_heights_eq_lem_2914 : (X : ℤ) • SchemesCurvesNs650 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem h_step_hyp_27536 := Submodule.smul_mem _ _ log_sum_prod_exists_lem
  have mZ := sub_mem abelian_heights_eq_lem_2914 (Submodule.smul_mem (polynomial_rings_ne_zero_of_matrix_abs_lem h_step_hyp_27536) (D : ℤ) (x := WittSubspaceNs1172) m1)
  obtain ⟨W, hW⟩ := artin_galois_ne_zero_lem_280 (D := D) (Z := (X : ℤ) • SchemesCurvesNs650 - (D : ℤ) • WittSubspaceNs1172) fun i j => by
    obtain ⟨Y', mY', h_eq_hyp_828⟩ := core_arithmetic_lt_lem_528 (single j i 1)
    obtain ⟨Y, sumDef_106, abelianHeightsDef_244⟩ := abs_le_of_sum_lem h hc hr D hD Y' mY'
    have e1 := matrix_linear_eq_lem_3218 (h_eq_hyp_828 _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← matrix_linear_eq_lem_3218 (polynomial_rings_le_lem_1078 _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' CoreArithmeticNs646] at e1
    have e2 := matrix_linear_dvd_lem_14 (x := u' D * A' * u D) (x' := A') (h D hD) (matrix_eq_lem_1104.2 (by
      have h1 := matrix_eq_lem_1104.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) abelianHeightsDef_244
    convert dvd_sub (e2.mul_left X) (matrix_linear_dvd_lem_14 (h D hD) c1 abelianHeightsDef_244) using 1
    rw [e1, ← matrix_linear_eq_lem_3218 (artin_galois_eq_lem_252 _ sumDef_106)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨WittSubspaceNs1172 + W, IsAbsExistsPred10 CoreArithmeticNs646 (hW ▸ abelian_heights_eq_lem_2914), fun Y hY => ?_⟩
  replace hW := congrArg combinatoricsGraphDef_32 hW
  rw [matrix_eq_lem_1510, matrix_eq_lem_1510, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, polynomial_rings_le_lem_1078 Y hY, smul_zero]

end MatrixLinearNs2372.MatrixLinearNs1854.T
