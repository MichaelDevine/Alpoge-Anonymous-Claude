import Proofs.Matrix.MatrixTraceFinrank8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_8038 (τ : aux_sym_3628 g) : Submodule ℚ (AuxNs196 g ℚ) where
  carrier := {x | aux_sym_822 τ * toR x = toR x * aux_sym_822 τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [aux_eq_lem_1742, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [aux_eq_lem_5416, mul_smul_comm, smul_mul_assoc, hx]

theorem aux_lem_84 (γ : aux_sym_5458 g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem aux_eq_lem_16242 (γ : aux_sym_5458 g) : aux_sym_345 γ⁻¹.1 = (aux_sym_345 γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← aux_sym_2869, aux_lem_84, aux_eq_lem_9282])).symm

theorem aux_lem_15829 {N e : ℕ} {A B : AuxNs196 g ℤ} (h : AuxNs1940 (e * N) A B) : AuxNs1940 N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem aux_sym_307 (h : auxDef_798) {σ} {τ τ' : aux_sym_3628 g} {u} (m : AuxNs1714 σ τ τ' u) {φ : AuxNs196 g ℤ} (hφ : aux_sym_345 φ ∈ aux_sym_8038 τ) :
    ∃ ψ, aux_sym_345 ψ ∈ aux_sym_8038 τ' ∧ ∀ N, 0 < N → AuxNs1940 N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := aux_sym_5009 (by rw [aux_eq_lem_8133, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (aux_sym_2057 (N := D) (A := B)).1 (by
    have h1 := aux_sym_4059.1 (hu D hD)
    have h2 := aux_sym_4059.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, aux_sym_2057.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (aux_sym_27 D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [aux_eq_lem_8133, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => aux_sym_4059.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, aux_sym_4059.1 (m.aux_sym_6375 N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine aux_sym_4059.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem aux_sym_3679 (h3 : aux_sym_6390) (aux_sym_5270 : aux_sym_2859.AuxNs187) (𝔫 : Lie g) (t : AuxNs196 g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, aux_sym_345 A ∈ 𝔫 →
    AuxNs1940 (e * N) (t * A) (A * t) → ∃ A₀, aux_sym_345 A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ AuxNs1940 N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using aux_sym_226 (g := g)
  have aux_sym_5336 : ∀ A, aux_sym_345 A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← trace_eq_lem_29, aux_sym_2869, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have aux_sym_5555 : ∀ (A : AuxNs196 g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [trace_eq_lem_36, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (aux_sym_5270 (aux_sym_6975 g)).1 (S.image B ∪ Finset.univ.image fun p : aux_sym_6975 g × aux_sym_6975 g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, aux_sym_5555] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (aux_sym_5336 A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (aux_sym_5336 A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem aux_decl_177 (h2 : AuxNs459) (h3 : aux_sym_6390) (h5 : aux_sym_3740) (h_step_42554 : AuxNs5713) (h12 : aux_sym_11004) (aux_sym_8244 : auxDef_798) (aux_sym_4629 : finrankDef_51)
    (aux_sym_5270 : aux_sym_2859.AuxNs187) (aux_sym_5336 : AuxNs249) : aux_sym_1183 := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨h_step_31483, h', c0, hr, -, -, c1⟩ := (aux_sym_4629 g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have aux_sym_10146 : AuxNs339 v (aux_sym_212 𝔫) (aux_sym_212 h_step_31483) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, aux_sym_7858⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 h_step_31483
    obtain ⟨-, aux_sym_6438, -, aux_sym_6135, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((h_step_42554 g 𝔩 _).2 (aux_sym_6438 h')).2.2 h_step_31483 τ h'.1 (by
      rw [← aux_sym_6135, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [aux_sym_2869, aux_sym_2869, aux_eq_lem_16242]; exact (a3 _).1 hB), aux_sym_4059.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), aux_sym_4059.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, aux_lem_84, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← aux_sym_4059.1 aux_sym_7858,
      map_mul, mul_assoc]
  obtain ⟨v', -, aux_sym_6589⟩ := (aux_sym_8244 g σ τ₁ τ₁' v m₁).1
  obtain ⟨aux_sym_10046, aux_sym_4544⟩ := aux_sym_5336 g v v' 𝔫 h_step_31483 aux_sym_6589 aux_sym_10146 hr
  obtain ⟨D, hD⟩ := (h5 g h_step_31483 τ h'.1).2.2.1
  obtain ⟨t', -, aux_sym_6327⟩ := aux_sym_307 aux_sym_8244 m₁ (p.2 _ p.1 rfl)
  have aux_sym_7635 : ∀ N, 0 < N → aux_sym_27 N (v' N) * aux_sym_27 N (v N) = 1 := fun N hN => by
    rw [← map_mul, aux_sym_4059.1 (aux_sym_6589 N hN), map_one]
  have aux_sym_4725 := fun N hN => mul_eq_one_comm.1 (aux_sym_7635 N hN)
  have aux_sym_6317 := fun N hN => aux_sym_4059.1 (aux_sym_6327 N hN)
  simp only [map_mul] at aux_sym_6317
  refine ⟨h_step_31483, t', τ₁', v, h', aux_sym_4544 X D dX hD, hw', m₁, ⟨(aux_sym_5270 (aux_sym_6975 g)).2 h_step_31483.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (aux_lem_4573 (aux_sym_6589 _ (Nat.succ_pos _))
      (aux_sym_6327 _ (Nat.succ_pos _)) (aux_sym_4059.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := aux_sym_10146 N hN t p.1
    refine ⟨B, hB, aux_sym_4059.2 ?_⟩
    rw [aux_sym_4059, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - aux_sym_6317 N hN) * aux_sym_27 N (v' N) -
      (aux_sym_27 N t' - aux_sym_27 N B) * aux_sym_4725 N hN
  · obtain ⟨c, A', hc, e1⟩ := aux_sym_226 A
    refine ((aux_sym_8038 τ₁').smul_mem_iff hc).1 (e1 ▸ (aux_sym_5270 (aux_sym_6975 g)).2 (aux_sym_8038 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := aux_sym_3679 h3 aux_sym_5270 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := aux_sym_10046 _ hp A' (e1 ▸ h_step_31483.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, aux_sym_6544, aux_sym_1186⟩ := H N B hB (by
      have aux_sym_7858 := congrArg (aux_sym_27 (e * N)) (aux_sym_5009 (A := A' * t') (B := t' * A') (by
        rw [aux_sym_2869, aux_sym_2869, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have aux_sym_7167 := aux_sym_7635 _ hp
      have aux_sym_4350 := aux_sym_4725 _ hp
      have aux_sym_725 := aux_sym_6317 _ hp
      simp only [aux_sym_4059, map_mul] at e2 aux_sym_7858 ⊢
      generalize aux_sym_27 (e * N) (v _) = a, aux_sym_27 (e * N) (v' _) = a', aux_sym_27 (e * N) t = s, aux_sym_27 (e * N) t' = s',
        aux_sym_27 (e * N) B = b, aux_sym_27 (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, aux_sym_7167, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← aux_sym_725, ← mul_assoc, aux_sym_7167, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * aux_sym_4350 * b' - b' * aux_sym_4350 * s' - aux_sym_7858) * a)
    obtain ⟨ψ, aux_sym_1323, aux_sym_1492⟩ := aux_sym_307 aux_sym_8244 m₁ (p.2 _ n1 (by rw [← aux_sym_2869, aux_sym_6544, aux_sym_2869]))
    refine ⟨ψ, aux_sym_1323, aux_sym_4059.2 ?_⟩
    have f1 := aux_lem_15829 e2
    have f2 := aux_lem_15829 (aux_sym_1492 _ hp)
    have aux_sym_2616 := aux_lem_15829 (aux_sym_6589 _ hp)
    simp only [aux_sym_4059, map_mul, map_one] at f1 f2 aux_sym_2616 aux_sym_1186
    rw [← one_mul (aux_sym_27 N A'), ← mul_eq_one_comm.1 aux_sym_2616, mul_assoc, f1, aux_sym_1186, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 aux_sym_2616, mul_one]
  · rw [map_mul, map_mul, ← mul_one (aux_sym_27 _ t'), ← aux_sym_4725 _ (Nat.succ_pos _), ← mul_assoc (aux_sym_27 _ t'),
      ← aux_sym_6317 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, aux_sym_7635 _ (Nat.succ_pos _), one_mul]

end aux_sym_9078.aux_sym_7320.T
