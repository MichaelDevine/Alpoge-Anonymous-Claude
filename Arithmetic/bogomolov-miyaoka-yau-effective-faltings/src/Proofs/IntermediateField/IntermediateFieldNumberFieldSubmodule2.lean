import Proofs.Scheme.SchemeMvpolyPolyLe2
import Proofs.Galois.GaloisIntermediateFieldNumberField26

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open NumberField IntermediateField

def aux_decl_507 (b : ℕ) (δ : aux_sym_7787) {K : intermediateFieldDef_13} (A : SchemeStruct7 K) : Prop :=
  auxDef_10826 A ≤ b ∧ ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), ‖E.e δ‖ = 1 →
    auxDef_2373 A w

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92
namespace AuxNs4304

open NumberField

theorem eq_of_number_field_ring_hom_lem_17 {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι τ : K →+* PadicAlgCl p}
    (hu : ∀ z, ∃ w, ‖ι z‖ = ‖ι w‖ ∧ τ w = ι w) (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ < 1) : ι = τ := by
  obtain ⟨i, hi⟩ :=
    Finite.exists_max fun i => ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖
  let j := algebraMap (𝓞 K) K
  have h0 : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤ _ :=
    aux_sym_9762.norm_le_of_number_field_lem_2 ((ι.comp j).toAddMonoidHom -
      (τ.comp j).toAddMonoidHom) (norm_nonneg _) hi
  have h1 := h (RingOfIntegers.basis K i)
  have h2 := fun z (hz : ‖ι z‖ ≤ 1) => aux_sym_9762.norm_le_of_ring_hom_lem_2 h1 h0 hz
  have hx := aux_sym_9762.norm_le_lem_302 ι (RingOfIntegers.basis K i)
  generalize (RingOfIntegers.basis K i : K) = x at h0 h1 h2 hx
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext fun y =>
    sub_eq_zero.1 (norm_le_zero_iff.1 ((h0 y).trans ?_)))
  obtain ⟨N, -, -, hN, h3⟩ := aux_sym_9762.norm_ne_zero_lem_2 ι
  have aux_sym_5406 : ∀ i : ℕ, ‖ι x ^ i‖ ≤ 1 :=
    fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h4 : ‖ι (x ^ (N + 1) - x)‖ < 1 := by
    rw [map_sub, map_pow, show ι x ^ (N + 1) - ι x = ι x * (ι x ^ N - 1) by ring, norm_mul]
    rcases hx.eq_or_lt with h5 | h5
    · rw [h5, one_mul]; exact h3 x h5
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 (aux_sym_9762.norm_le_lem_50
        (aux_sym_5406 N) norm_one.le)
  have aux_sym_10106 : ‖ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x)‖ ≤ ‖ι (x ^ (N + 1) - x)‖ * ‖ι x - τ x‖ := by
    obtain ⟨w, e, e'⟩ := hu (x ^ (N + 1) - x)
    rcases eq_or_ne (x ^ (N + 1) - x) 0 with h5 | h5
    · simp [h5]
    have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h5)
    have := h2 ((x ^ (N + 1) - x) / w) (by rw [map_div₀, norm_div, ← e, div_self pos.ne'])
    rwa [map_div₀, map_div₀, e', ← sub_div, norm_div, ← e, div_le_iff₀ pos, mul_comm] at this
  generalize ‖ι (x ^ (N + 1) - x)‖ = c at h4 aux_sym_10106
  suffices ‖ι x - τ x‖ ≤ c * ‖ι x - τ x‖ by nlinarith [norm_nonneg (ι x - τ x)]
  set S := ∑ i ∈ Finset.range (N + 1), ι x ^ i * τ x ^ (N + 1 - 1 - i) with hS
  have h7 : ‖S‖ < 1 := by
    have e : S = ((N + 1 : ℕ) : PadicAlgCl p) * ι x ^ N - ∑ i ∈ Finset.range (N + 1),
        ι x ^ i * (ι (x ^ (N + 1 - 1 - i)) - τ (x ^ (N + 1 - 1 - i))) := by
      have := geom_sum₂_self (ι x) (N + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_pow, Nat.add_sub_cancel]; ring
    rw [e]
    refine aux_sym_9762.norm_lt_lem_10 ?_ (aux_sym_9762.norm_sum_lt_of_finset_lem_2 _ one_pos fun i _ => ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (AuxNs43.norm_iff_lem_4.2 hN) (aux_sym_5406 N)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (aux_sym_5406 i) (norm_nonneg _)
        ((h2 _ (by rw [map_pow]; exact aux_sym_5406 _)).trans_lt h1)
  have h_step_21241 : ‖1 - S‖ = 1 := by
    simpa using aux_sym_9762.norm_eq_lem_107 (a := 1) (b := 1 - S) (by simpa using h7)
  have h_step_256 : ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x) = -((1 - S) * (ι x - τ x)) := by
    rw [sub_mul, hS, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]; ring
  rwa [h_step_256, norm_neg, norm_mul, h_step_21241, one_mul] at aux_sym_10106

variable {K L : intermediateFieldDef_13} [NumberField K] [NumberField L] {p : ℕ} [Fact p.Prime]
    {ι : aux_sym_7787 →+* PadicAlgCl p}

theorem norm_le_lem_323 (le : K ≤ L) (h : ∀ γ : auxDef_1946 K, ringHomPrimeNormDef_6 ι 1 γ.1 →
    ∀ z ∈ L, γ.1 z = z) {κ : Type}
    (b : Module.Basis κ ℤ (𝓞 L)) {γ : auxDef_1946 K} {z : aux_sym_7787} (hz : z ∈ L) (ne : γ.1 z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ.1 (b i : L) - (b i : L))‖ := by
  by_contra! c
  refine ne (ι.injective (RingHom.congr_fun (eq_of_number_field_ring_hom_lem_17 (ι := ι.comp (algebraMap L aux_sym_7787))
    (τ := ι.comp ((γ.1 : aux_sym_7787 →+* aux_sym_7787).comp (algebraMap L aux_sym_7787))) (fun x => ?_) fun x =>
      ?_) ⟨z, hz⟩).symm)
  · obtain ⟨w, e⟩ := aux_sym_9762.aux_lem_33393 K p ι x fun s f => h s f x x.2
    exact ⟨⟨w, le w.2⟩, e, congrArg ι (γ.2 w w.2)⟩
  induction b.mem_span x using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    exact ((norm_sub_rev _ _).trans (congrArg norm (map_sub ι _ _)).symm).trans_lt (c i)
  | zero => simp
  | add _ _ _ _ u v =>
    push_cast
    rw [map_add, map_add, add_sub_add_comm]
    exact aux_sym_9762.norm_lt_lem_24 u v
  | smul n y _ u =>
    rw [show ((n • y : 𝓞 L) : L) = n • (y : L) from map_zsmul (algebraMap (𝓞 L) L) n y, map_zsmul,
      map_zsmul,
      ← smul_sub, zsmul_eq_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ _)
      (norm_nonneg _) u

end AuxNs4304

end
