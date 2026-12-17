import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace LaurentSubmoduleNs2
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem exp_eq_lem_41 {P : aux_sym_360 K L} {u : L} (h : P.aux_sym_61 u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at h
  rw [P.aux_eq_lem_12141 u0, h]

theorem aux_lem_507 {P x : aux_sym_360 K L} {k : ℕ} {z : L} (hz : z ∈ aux_sym_2217 (k • aux_sym_283 x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using exp_iff_lem_10.1 hz P

theorem exp_le_lem_216 {x : aux_sym_360 K L} {k : ℕ} {z : L} (hz : z ∈ aux_sym_2217 (k • aux_sym_283 x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using exp_iff_lem_10.1 hz x

theorem coeff_eq_of_laurent_alg_hom_lem (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [aux_sym_6047 K L]

theorem aux_eq_zero_lem_13 {y : L} (h : ∀ P : aux_sym_360 K L, P.1 y ≤ 1) {P : aux_sym_360 K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ aux_sym_2217 (-aux_sym_283 P) := exp_iff_lem_10.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using IntermediateFieldValuationNs10.aux_lem_166.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [aux_eq_lem_15831 (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L} {ν : AuxNs6813 W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : AuxStruct69) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem aux_mem_lem_2629 (ht : ν.AuxNs627) (hz : z ∈ aux_sym_2217 (k • aux_sym_283 (Q i))) (hV : z ∈ (ν.aux_sym_6215 i).1.V) :
    z * aux_sym_2999 (Q i) f ^ k ∈ subringDef_44 ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.fld_699 K L W hW f m Q ν ht i
  obtain ⟨u1, aux_sym_8753⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [exp_eq_lem_41 o]
    refine (mul_le_mul_left (exp_le_lem_216 hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (aux_lem_507 hz c) (pow_le_one' (aux_sym_8753 P hP) k)

theorem aux_lem_30767 (hz : z ∈ aux_sym_2217 (k • aux_sym_283 (Q i))) (hV : ∀ V ∈ aux_decl_481 W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : AuxNs4698 W U) (hf : ¬ AuxNs3684 K U f) (c : aux_decl_367 W f U ≠ subringDef_44 ν i) : z ∈ aux_decl_367 W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => aux_lem_507 hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem aux_lem_5454 (ht : ν.AuxNs627) {J : L →ₐ[K] K⸨X⸩} (aux_sym_5952 : AuxNs562 (Q i) (aux_sym_2999 (Q i) f) J)
    (hz : z ∈ aux_sym_2217 (k • aux_sym_283 (Q i))) (hV : ∀ V ∈ aux_decl_481 W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.fld_699 K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, aux_sym_1749, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.fld_797 i)
  have a0 : (ν.aux_sym_6215 i).2.1 ((ν.aux_sym_6215 i).1.aux_sym_27 z) < 1 := by
    have := ((h.fld_2747 K L W hW f m Q ν ht i J aux_sym_5952 _ (aux_mem_lem_2629 h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.fld_1796 K L _ _).2 J aux_sym_5952 z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [AuxNs5.aux_sym_6601 _ z0 (pow_mem u1 k), AuxNs5.aux_eq_lem_5221 _ u1, map_mul, map_pow, exp_eq_lem_41 o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine IntermediateFieldValuationNs10.aux_lem_166.2 (this.trans_eq ?_)
    congr 1; simp
  have aux_sym_1801 : ∀ b : AuxNs364 L W, b.aux_decl_367 f ≠ subringDef_44 ν i → z ∈ b.aux_decl_367 f := fun b c =>
    aux_lem_30767 h hW hz hV (aux_sym_1749 b).1 ((aux_sym_1749 b).2 f).1 c
  have reg : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.2.1 (b.1.aux_sym_27 z) ≤ 1 := fun b hb => by
    by_cases c : b.aux_decl_367 f = subringDef_44 ν i
    · rw [one b hb c]; exact a0.le
    · exact (((aux_sym_1749 b).2 z).2.1.1 ((h.fld_2605 K L W hW f ν.tr _ (aux_sym_1749 b).1).2.2.1 (aux_sym_1801 b c))).2
  have zero : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.2.1 (b.1.aux_sym_27 z) < 1 → b.1.aux_sym_27 z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact aux_eq_zero_lem_13 (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ aux_decl_481 W f | V.aux_sym_27 z = 0} (fun _ a => a.1)
    ⟨_, ν.fld_797 i, zero _ (ν.fld_797 i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.aux_decl_367 f = subringDef_44 ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.fld_2605 K L W hW f ν.tr _ (aux_sym_1749 b).1).2.2.2.2.2.2.2.1 _ (aux_sym_1749 b').1).1 e z (aux_sym_1801 b c)
        exact ⟨hb', zero b' hb' (((aux_sym_1749 b').2 z).2.2.1 (this.2 (((aux_sym_1749 b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem mem_of_laurent_alg_hom_lem_6 (ht : ν.AuxNs627) {J : L →ₐ[K] K⸨X⸩} (aux_sym_5952 : AuxNs562 (Q i) (aux_sym_2999 (Q i) f) J)
    (hz : z ∈ aux_sym_2217 (k • aux_sym_283 (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ aux_decl_481 W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, aux_sym_4537⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (aux_sym_4537 V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (aux_lem_5454 h hW ht aux_sym_5952 (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.aux_iff_lem_786.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact aux_sym_4537 V hV
  · rw [coeff_eq_of_laurent_alg_hom_lem, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end LaurentSubmoduleNs2
open LaurentSubmoduleNs2

theorem aux_lem_25713 (h : AuxStruct69) : AuxNs4949.AuxNs2684 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J aux_sym_5952 k z hz hc
  have hV := mem_of_laurent_alg_hom_lem_6 h hW ht aux_sym_5952 hz hc
  refine ⟨aux_mem_lem_2629 h hW ht hz (hV _ (ν.fld_797 i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.fld_1796 K L _ _).2 J aux_sym_5952 z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [aux_sym_360.aux_eq_zero_lem_1553 _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.fld_2605 K L W hW f ν.tr _ a).2.2.1 (aux_lem_30767 (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.fld_699 K L W hW f m Q ν ht i).2.1 _ (ν.fld_797 j) ((ν.centre j).trans e)

end aux_sym_5167.AuxNs99.AuxNs4949
