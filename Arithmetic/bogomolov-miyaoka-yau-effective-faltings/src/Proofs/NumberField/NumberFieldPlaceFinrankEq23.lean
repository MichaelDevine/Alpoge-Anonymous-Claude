import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq24

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V NumberField Module AuxNs2369 AuxNs2369.AuxNs409.AuxNs3347 AuxNs3772 WithZero aux_sym_7962
namespace NumberFieldPlaceNs14

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [aux_sym_6047 K L] {x : aux_sym_360 K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem aux_eq_lem_5070 (hρ : ρ ≠ 0) (ou : x.aux_sym_61 u = 1) : x.aux_sym_61 (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, aux_sym_360.aux_sym_61] at ou
  rw [Algebra.smul_def, x.aux_lem_136 ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.alg_hom_eq_zero_lem_20, ou, zero_add]

theorem aux_eq_lem_10476 (h_step_41061 : x.aux_sym_61 τ = 1) (ou : x.aux_sym_61 u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, aux_sym_360.aux_sym_61] at ou
  have h_step_23458 : τ ≠ 0 := fun h => by simp [h, aux_sym_360.aux_sym_61] at h_step_41061
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.aux_sym_3137 _ (alg_hom_le_lem_19 x ρ),
    x.aux_sym_4299 (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.aux_eq_lem_12141 u0, x.aux_eq_lem_12141 h_step_23458, h_step_41061, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem sum_lem_195 (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem aux_lem_2109 {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := place_log_eq_zero_lem_5 n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (place_log_lem_4 fin h') (place_log_lem_4 Set.finite_range_const fun _ => n')]
  rw [sum_lem_195] at this ⊢
  linarith

theorem place_ne_lem_2 {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (place_log_lem_4 fin h).subset fun v aux_sym_6589 => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) aux_sym_6589

end NumberFieldPlaceNs14
open NumberFieldPlaceNs14

theorem aux_lem_5772 (h : AuxStruct233) : AuxNs4949.subalgebra_aux := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have aux_sym_1090 : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.fld_116 K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : AuxNs444 K L) (aux_sym_4469 : Δ ∈ T) => h.fld_2809 K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (aux_eq_lem_5070 hρ (hT Δ aux_sym_4469).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := aux_lem_23551 F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := aux_lem_204 (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, IsDivisorDisc2 g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, aux_sym_4469, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ aux_sym_4469 E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ aux_sym_4469) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.fld_2036 K L g _ N x y Δ _ hg hN ap (hT Δ aux_sym_4469).1).2 φ (by push_cast; rfl) (hT Δ aux_sym_4469).2 w)
    rw [aux_eq_lem_10476 hA.param (hT Δ aux_sym_4469).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, IsDivisorDisc2 g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, aux_sym_4469, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 aux_sym_1090) Δ aux_sym_4469 E σ χ _ _ W.toSubring (sub.2.2 Δ aux_sym_4469) hχ ?_ (fun a m => (hW a).1 m)
      ((h.fld_2036 K L g _ N x y Δ _ hg hN ap (hT Δ aux_sym_4469).1).1 W.toSubring (by push_cast; rfl) w)
    rw [aux_eq_lem_10476 hA.param (hT Δ aux_sym_4469).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', place_ne_lem_2
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).aux_iff_lem_914 (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [aux_lem_2109 M0 aux_sym_1090 (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end aux_sym_5167.AuxNs99.AuxNs4949
