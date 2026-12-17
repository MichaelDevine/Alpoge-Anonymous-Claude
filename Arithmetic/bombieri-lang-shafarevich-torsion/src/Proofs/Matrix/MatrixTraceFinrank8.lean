import Proofs.Matrix.MatrixTraceSubmoduleEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev aux_sym_27 (N : ℕ) : AuxNs196 g ℤ →+* AuxNs196 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem aux_sym_4059 {N : ℕ} {A B : AuxNs196 g ℤ} : AuxNs1940 N A B ↔ aux_sym_27 N A = aux_sym_27 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem aux_lem_11091 {D : ℤ} {Z : AuxNs196 g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem aux_sym_2057 {N : ℕ} {A : AuxNs196 g ℤ} : aux_sym_27 N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => aux_lem_11091 fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def aux_sym_5846 (𝔩 : Lie g) : Submodule ℤ (AuxNs196 g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem aux_decl_279 {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : AuxNs196 g ℤ} (h : aux_sym_345 (c • A) ∈ 𝔩) : aux_sym_345 A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (aux_eq_lem_8133 c A ▸ h)

theorem finrank_eq_lem_36 (𝔩 : Lie g) : Module.finrank ℤ (aux_sym_5846 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (aux_sym_5846 𝔩)
  let f : aux_sym_5846 𝔩 →ₗ[ℤ] AuxNs196 g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (aux_sym_5846 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (aux_sym_5009 h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := aux_sym_226 A
      have hB : aux_sym_345 B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (AuxNs196 g (ZMod N)) :=
  ((aux_sym_27 N).toAddMonoidHom.comp (aux_sym_5846 𝔩).subtype.toAddMonoidHom).range

theorem finrank_card_eq_lem_8 {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← finrank_eq_lem_36, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => aux_sym_2057.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, aux_decl_279 (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem aux_decl_16 {u u' : ℕ → AuxNs196 g ℤ} {𝔩 h_step_24355 : Lie g} (h : ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1)
    (hc : AuxNs339 u (aux_sym_212 𝔩) (aux_sym_212 h_step_24355)) (hr : Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩) :
    AuxNs339 u' (aux_sym_212 h_step_24355) (aux_sym_212 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := aux_sym_4059.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨aux_sym_27 N (u N) * x * aux_sym_27 N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show aux_sym_27 N B = aux_sym_27 N (u N) * aux_sym_27 N A * aux_sym_27 N (u' N) from ?_⟩
      rw [← map_mul, aux_sym_4059.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N h_step_24355))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => aux_sym_27 N (u' N) * z.1 * aux_sym_27 N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (aux_sym_27 N (u' N)) (aux_sym_27 N (u N)), mul_one] using this),
      by rw [finrank_card_eq_lem_8 hN, finrank_card_eq_lem_8 hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, aux_sym_4059.2 ?_⟩
  rw [map_mul, map_mul, ← show aux_sym_27 N (u N) * aux_sym_27 N A * aux_sym_27 N (u' N) = aux_sym_27 N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem aux_lem_7705 {N : ℕ} {A B Y : AuxNs196 g ℤ} (h : (((N : ℚ) • aux_sym_345 A - aux_sym_345 B) * aux_sym_345 Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← aux_sym_2869, ← aux_sym_2869, trace_eq_lem_29, trace_eq_lem_29,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem aux_lem_4573 {N : ℕ} {a a' x x' y y' : AuxNs196 g ℤ} (h : AuxNs1940 N (a' * a) 1) (hx : AuxNs1940 N (a * x) (x' * a))
    (hy : AuxNs1940 N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [aux_sym_4059, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (aux_sym_27 N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (aux_sym_27 N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem aux_sym_5336 : AuxNs249 := fun g u u' 𝔩 h_step_24355 h hc hr => by
  refine ⟨aux_decl_16 h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, aux_sym_6630⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨aux_sym_7296, aux_sym_1112, aux_sym_6212⟩ := aux_sym_6630 A'
  obtain ⟨aux_sym_9577, m0, aux_sym_543⟩ := dX (u' D * A' * u D)
  obtain ⟨aux_sym_10729, m1, c1⟩ := hc D hD aux_sym_9577 m0
  have aux_sym_1531 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have aux_sym_9946 : (X : ℤ) • aux_sym_7296 ∈ aux_sym_5846 h_step_24355 := Submodule.smul_mem _ _ aux_sym_1112
  have mZ := sub_mem aux_sym_9946 (Submodule.smul_mem (aux_sym_5846 h_step_24355) (D : ℤ) (x := aux_sym_10729) m1)
  obtain ⟨W, hW⟩ := aux_lem_11091 (D := D) (Z := (X : ℤ) • aux_sym_7296 - (D : ℤ) • aux_sym_10729) fun i j => by
    obtain ⟨Y', mY', h_step_4920⟩ := aux_sym_6630 (single j i 1)
    obtain ⟨Y, aux_sym_1612, aux_sym_2906⟩ := aux_decl_16 h hc hr D hD Y' mY'
    have e1 := aux_lem_7705 (h_step_4920 _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← aux_lem_7705 (aux_sym_6212 _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' aux_sym_1531] at e1
    have e2 := aux_lem_4573 (x := u' D * A' * u D) (x' := A') (h D hD) (aux_sym_4059.2 (by
      have h1 := aux_sym_4059.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) aux_sym_2906
    convert dvd_sub (e2.mul_left X) (aux_lem_4573 (h D hD) c1 aux_sym_2906) using 1
    rw [e1, ← aux_lem_7705 (aux_sym_543 _ aux_sym_1612)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨aux_sym_10729 + W, aux_decl_279 aux_sym_1531 (hW ▸ aux_sym_9946), fun Y hY => ?_⟩
  replace hW := congrArg aux_sym_345 hW
  rw [aux_eq_lem_8133, aux_eq_lem_8133, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, aux_sym_6212 Y hY, smul_zero]

end aux_sym_9078.aux_sym_7320.T
