import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.DerivationAlgHomNs6

open AuxNs6291
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

theorem sum_eq_zero_of_finset_lem_4 (hC : AuxNs2638) (X : Frame k K) (f : K) (U : Finset (aux_sym_9762 k K))
    (hU : ∀ P ∉ U, X.aux_sym_81 P f = 0) : ∑ P ∈ U, X.aux_sym_81 P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.fld_1305 k K X f
  have h1 : ∑ P ∈ U, X.aux_sym_81 P f = ∑ P ∈ U ∪ S, X.aux_sym_81 P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ h_step_36880 => hU P h_step_36880
  have h2 : ∑ P ∈ S, X.aux_sym_81 P f = ∑ P ∈ U ∪ S, X.aux_sym_81 P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ h_step_32314 => hS0 P h_step_32314
  rw [h1, ← h2, hS]

theorem aux_lem_816 (hC : AuxNs2638) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : aux_sym_9762 k K) :
    P.aux_decl_218 (-(2 * X.K P)) η := by
  have h := (hC.aux_sym_3971 k K _ η).mp hη P
  simpa using h

omit [AuxNs699 k K] in
theorem alg_hom_ne_zero_lem_14 {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def aux_sym_124 (c : k) : Set (aux_sym_9762 k K) := {y | y.aux_decl_218 1 (X.x - algebraMap k K c)}

theorem aux_eq_zero_lem_88 (hC : AuxNs2638) (hO : AuxNs6470) (hb : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : aux_sym_9762 k K) (hP : ∀ i, P ∉ aux_sym_124 X (b i)) : X.aux_sym_81 P η = 0 := by
  obtain ⟨-, -, -, -, h_step_26621⟩ := hO k K X s b hb
  apply hC.fld_2770 k K X P η
  have hg := aux_lem_816 hC X hη P
  by_cases h0 : P.aux_decl_218 0 X.x
  · have h1 := P.alg_hom_lem_99 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((h_step_26621 P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((h_step_26621 P).1 h0).1
    rw [hK] at hg ⊢
    exact P.aux_lem_27824 (by norm_num) hg

theorem alg_hom_eq_zero_lem_16 (hC : AuxNs2638) (hO : AuxNs6470) (hb : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : aux_sym_9762 k K) (hPc : P ∉ aux_sym_124 X c) (hP : ∀ i, P ∉ aux_sym_124 X (b i)) :
    X.aux_sym_81 P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨aux_sym_6778, -, -, -, h_step_26621⟩ := hO k K X s b hb
  have hx := alg_hom_ne_zero_lem_14 aux_sym_6778 c
  apply hC.fld_2770 k K X P
  have hg := aux_lem_816 hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.aux_decl_218 0 X.x
  · have h1 := P.alg_hom_lem_99 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have aux_sym_8036 : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((h_step_26621 P).2 _ h1).2.2.2.1 hc
    have hz := ((h_step_26621 P).2 _ h1).2.2.2.2 c aux_sym_8036
    have hi := P.aux_lem_32867 hC hx hz
    rw [hK] at hg ⊢
    have := P.aux_sym_1014 hC.aux_sym_7194 hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (h_step_26621 P).1 h0
    have hi : P.aux_decl_218 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.aux_eq_lem_15486 hC.aux_sym_7194 hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.aux_lem_27824 (by norm_num) (P.aux_sym_1014 hC.aux_sym_7194 hg hi)

theorem alg_hom_eq_lem_312 (hC : AuxNs2638) (hO : AuxNs6470) (hb : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : aux_sym_9762 k K) (hP : P ∈ aux_sym_124 X (b i)) :
    X.aux_sym_81 P (η / (X.x - algebraMap k K c)) = X.aux_sym_81 P η / (b i - c) := by
  obtain ⟨aux_sym_6778, -, -, -, h_step_26621⟩ := hO k K X s b hb
  have hx := alg_hom_ne_zero_lem_14 aux_sym_6778 c
  have hxd := alg_hom_ne_zero_lem_14 aux_sym_6778 (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with h_step_45057
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have h_step_5824 : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have h_step_13589 : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [h_step_45057, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.aux_decl_218 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (h_step_26621 P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.aux_decl_218 0 g := by
    have := P.aux_sym_1014 hC.aux_sym_7194 (P.aux_lem_32867 hC hx hz) (P.aux_sym_1816 hC.fld_124 (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.aux_decl_218 (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.aux_sym_81 P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.fld_2770 k K X P
    have := P.aux_sym_1014 hC.aux_sym_7194 (P.aux_sym_1014 hC.aux_sym_7194 (aux_lem_816 hC X hη P) hd) hg0
    exact P.aux_lem_27824 (by omega) this
  have aux_sym_1264 := (hC.fld_2548 k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have aux_sym_2955 := (hC.fld_2548 k K X P η 0 (b i - c)⁻¹).2
  rw [heq, aux_sym_1264, hreg, aux_sym_2955, add_zero, div_eq_inv_mul]

theorem alg_hom_eq_lem_349 (hC : AuxNs2638) (hO : AuxNs6470) (hb : AuxNs364 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : aux_sym_9762 k K) (hP : P ∈ aux_sym_124 X c) :
    X.aux_sym_81 P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨aux_sym_6778, -, -, -, h_step_26621⟩ := hO k K X s b hb
  have hx := alg_hom_ne_zero_lem_14 aux_sym_6778 c
  have hP' : P.aux_decl_218 1 (X.x - algebraMap k K c) := hP
  have hspec := (h_step_26621 P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.aux_sym_61 (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have aux_sym_1561 : P.aux_decl_218 (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := aux_lem_816 hC X hη P
    have hi : P.aux_decl_218 (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.aux_eq_lem_15486 hC.aux_sym_7194 hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.aux_sym_1014 hC.aux_sym_7194 hg hi
    simpa using this
  rw [hC.fld_1124 k K X P _ _ hz aux_sym_1561, hD, div_one, div_mul_cancel₀ _ hx]

end aux_sym_5167.AuxNs6225.Val.DerivationAlgHomNs6
