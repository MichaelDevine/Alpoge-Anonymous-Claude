module
public import Proofs.Topology.FilterEnnrealEq
public import Proofs.Matrix.MatrixIdealPrimeExists
public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
public import Proofs.Matrix.MatrixDetNormEq
public import Proofs.Submodule.SubmoduleIdealPrimeEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem card_eq_of_matrix_det_lem [IsDedekindDomain O] {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (aux_sym_6395 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.aux_sym_332 (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : idealDef_36 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := aux_exists_lem_66 T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (aux_sym_1515 _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (aux_sym_1515 _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with h_step_6211
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (aux_sym_3785 2)
  have aux_sym_4153 : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [h_step_6211]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have aux_sym_2090 : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [h_step_6211]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (aux_sym_3785 2)))
  have ha' : ∀ h_step_53303 : Ideal O, h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → a ∉ h_step_53303 := by
    intro h_step_53303 h_step_5767 hP' aux_sym_8036 h
    have h2 : ε 2 ∈ h_step_53303 := Ideal.pow_le_self two_ne_zero (hε0 2 h_step_53303 h_step_5767 hP' aux_sym_8036)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [h_step_6211]; ring
    exact h_step_5767.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ h_step_53303.sub_mem h (h_step_53303.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => aux_sym_2090 (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (aux_sym_1515 a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => aux_sym_2090 ((aux_sym_1515 a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have h_step_25680 : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := aux_lem_30762 T ω hT hε hu (κ := κ)
  have h_step_48556 := aux_lem_30762 T ω hT hε' hu' (κ := κ)
  have hA : matrixDef_268 T ω a (u κ) = T.aux_sym_9569 1 (u κ) := by
    have h := eq_of_ideal_lem_45 T ω hT hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, aux_sym_223.aux_eq_lem_845 hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : matrixDef_268 T ω a (u' κ) = u' κ :=
    eq_of_ideal_lem_55 T ω hT hε 𝔓 aux_sym_3785 hε0 hu' (u' κ) h_step_25680 h_step_48556.2 0
      (le_of_eq (by rw [neg_zero, aux_sym_223.aux_eq_lem_845 h_step_25680])) a ha'
  obtain ⟨hsup, hinf⟩ := aux_eq_lem_4007 T ω hT hε hu hu' (κ := κ)
  have h_step_22516 : T.aux_sym_9569 1 (u κ) ≤ u κ := T.aux_sym_2354 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (aux_decl_305 ω (a • (1 : Matrix κ κ O))) = T.aux_sym_9569 1 (u κ) ⊔ u' κ := by
    rw [← hsup, AuxStruct26.Sub.of_matrix_lem_4]
    exact congrArg₂ (· ⊔ ·) hA hB
  have h_step_26491 : u κ ⊓ (T.aux_sym_9569 1 (u κ) ⊔ u' κ) = T.aux_sym_9569 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h_step_22516, inf_comm, hinf, sup_bot_eq]
  have h_step_3600 : T.rel (u κ) (T.aux_sym_9569 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.aux_sym_9569 1 (u κ) ⊔ u' κ) :=
    AuxNs2399.aux_eq_lem_146 _ ((hpu.1.2.2 1 zero_le_one).trans h_step_26491.symm)
  have h_step_45836 : T.rel (T.o.pow (κ × D)) (T.aux_sym_9569 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.aux_sym_9569 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.aux_sym_9569 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 h_step_22516, hsup]
    rw [e, AuxNs2399.aux_eq_lem_15046]
  have aux_sym_6589 := AuxNs2852.norm_eq_of_ideal_card_lem_2 ω P 𝔓 f hcard a aux_sym_4153 aux_sym_2090 ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at aux_sym_6589; omega
  have hd := AuxNs2852.matrix_det_eq_lem_97 ω (κ := κ) a
  have aux_sym_6653 : (aux_decl_305 ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have h_step_35170 : padicValInt P (aux_decl_305 ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at aux_sym_6589
    rw [aux_sym_6589]
  have key := aux_sym_6395 (aux_decl_305 ω (a • (1 : Matrix κ κ O))) aux_sym_6653
  rw [hao, h_step_45836, h_step_35170] at key
  unfold aux_sym_223.aux_sym_332
  rw [h_step_3600, key, ENNReal.toReal_natCast]
  push_cast
  ring

end aux_sym_9833.Field
