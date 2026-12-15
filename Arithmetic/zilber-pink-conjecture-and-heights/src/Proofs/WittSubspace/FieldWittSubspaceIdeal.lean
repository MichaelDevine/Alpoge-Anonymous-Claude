module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart7
public import Proofs.WittSubspace.FieldWittSubspaceExists
public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1110MatrixDetCard
public import Proofs.WittSubspace.MatrixLinearNs1110PadicEqIdeal

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem witt_subspace_prop_of_ideal_prime_lem_4 [IsDedekindDomain O] {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (diff_det_eq_of_matrix_lem_6 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.artinGaloisDef_56 (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : IsIdealMemPred8 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := witt_subspace_exists_of_prime_lem_2 T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (zmodDef_48 _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (zmodDef_48 _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with h_step_hyp_7092
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (prop_fld_734 2)
  have polynomial_rings_lt_lem_106 : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [h_step_hyp_7092]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have matrix_linear_eq_lem_2406 : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [h_step_hyp_7092]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (prop_fld_734 2)))
  have ha' : ∀ h_ideal_hyp_140 : Ideal O, h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → a ∉ h_ideal_hyp_140 := by
    intro h_ideal_hyp_140 h_step_hyp_6608 hP' coeff_ne_zero_of_val_lem h
    have h2 : ε 2 ∈ h_ideal_hyp_140 := Ideal.pow_le_self two_ne_zero (hε0 2 h_ideal_hyp_140 h_step_hyp_6608 hP' coeff_ne_zero_of_val_lem)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [h_step_hyp_7092]; ring
    exact h_step_hyp_6608.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ h_ideal_hyp_140.sub_mem h (h_ideal_hyp_140.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => matrix_linear_eq_lem_2406 (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (zmodDef_48 a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => matrix_linear_eq_lem_2406 ((zmodDef_48 a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have h_mem_hyp_2002 : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := witt_subspace_prop_of_prime_lem_80 T ω hT hε hu (κ := κ)
  have h_eq_hyp_8492 := witt_subspace_prop_of_prime_lem_80 T ω hT hε' hu' (κ := κ)
  have hA : matrixDef_708 T ω a (u κ) = T.tensorPower 1 (u κ) := by
    have h := witt_subspace_prop_of_ideal_prime_lem T ω hT hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, Closed2.convex_measure_mem_lem_46 hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : matrixDef_708 T ω a (u' κ) = u' κ :=
    witt_subspace_prop_of_ideal_prime_lem_6 T ω hT hε 𝔓 prop_fld_734 hε0 hu' (u' κ) h_mem_hyp_2002 h_eq_hyp_8492.2 0
      (le_of_eq (by rw [neg_zero, Closed2.convex_measure_mem_lem_46 h_mem_hyp_2002])) a ha'
  obtain ⟨hsup, hinf⟩ := witt_subspace_eq_of_prime_lem_26 T ω hT hε hu hu' (κ := κ)
  have h_val_hyp_138 : T.tensorPower 1 (u κ) ≤ u κ := T.polynomial_rings_le_lem_388 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (matrixDef_8 ω (a • (1 : Matrix κ κ O))) = T.tensorPower 1 (u κ) ⊔ u' κ := by
    rw [← hsup, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
    exact congrArg₂ (· ⊔ ·) hA hB
  have h_eq_hyp_4572 : u κ ⊓ (T.tensorPower 1 (u κ) ⊔ u' κ) = T.tensorPower 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h_val_hyp_138, inf_comm, hinf, sup_bot_eq]
  have h_prime_hyp_2 : T.rel (u κ) (T.tensorPower 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.tensorPower 1 (u κ) ⊔ u' κ) :=
    MatrixLinearNs938.matrix_linear_le_lem_34 _ ((hpu.1.2.2 1 zero_le_one).trans h_eq_hyp_4572.symm)
  have h_finrank_hyp_56 : T.rel (T.o.pow (κ × D)) (T.tensorPower 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.tensorPower 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.tensorPower 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 h_val_hyp_138, hsup]
    rw [e, MatrixLinearNs938.matrix_linear_eq_lem_12718]
  have core_arithmetic_eq_lem_15176 := MatrixLinearNs1110.padic_val_eq_of_ideal_prime_lem_2 ω P 𝔓 f hcard a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at core_arithmetic_eq_lem_15176; omega
  have hd := MatrixLinearNs1110.matrix_det_card_eq_lem_6 ω (κ := κ) a
  have core_arithmetic_exists_lem_828 : (matrixDef_8 ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have h_eq_hyp_6104 : padicValInt P (matrixDef_8 ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at core_arithmetic_eq_lem_15176
    rw [core_arithmetic_eq_lem_15176]
  have key := diff_det_eq_of_matrix_lem_6 (matrixDef_8 ω (a • (1 : Matrix κ κ O))) core_arithmetic_exists_lem_828
  rw [hao, h_finrank_hyp_56, h_eq_hyp_6104] at key
  unfold Closed2.artinGaloisDef_56
  rw [h_prime_hyp_2, key, ENNReal.toReal_natCast]
  push_cast
  ring

end AnalyticZeroFree.Field
