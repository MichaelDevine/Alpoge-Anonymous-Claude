import Proofs.Calculus.DetComplexDeriv

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32

open Set Filter Topology Metric
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)

namespace AuxNs1890

open AuxNs3968 (AuxStruct209 laurentAlgHomDef_4 AuxNs4260)
open AuxNs5282 (AuxNs2638)
open aux_sym_3661 (aux_decl_748 aux_sym_36)
open scoped LaurentSeries Matrix

def aux_decl_379 (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def aux_sym_6188 {g : ℕ} (C : AuxStruct209 ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem coeff_eq_of_complex_lem_11 {g : ℕ} (C : AuxStruct209 ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (aux_sym_36 C a).coeff ((l : ℤ) - 1) = aux_sym_6188 C (aux_sym_233 C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, aux_sym_36, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem aux_decl_412 (aux_sym_7773 : AuxNs2638) {g : ℕ} (C : AuxStruct209 ℂ g) (hC : C.AuxNs91) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * aux_sym_6188 C q l = 0 := by
  have h := (aux_sym_7773 g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [aux_sym_6188, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem of_laurent_alg_hom_lem (h_step_24630 : AuxNs3968.auxDef_12298) {g : ℕ} {C C' C'' : AuxStruct209 ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.AuxNs199 C' μ Φ) (h2 : C'.AuxNs199 C'' ν Ψ) :
    C.AuxNs199 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((h_step_24630 ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem aux_lem_16657 (h_step_24630 : AuxNs3968.auxDef_12298) {g : ℕ} {C C' : AuxStruct209 ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.AuxNs199 C' μ Φ) : C'.AuxNs199 C μ⁻¹ Φ.symm := by
  refine ⟨(((h_step_24630 ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem coeff_eq_zero_of_laurent_complex_lem (aux_sym_7773 : AuxNs2638) {g : ℕ} (C : AuxStruct209 ℂ g) (hC : C.AuxNs91) (hE : C.AuxNs124)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (h_step_515 : k ∈ C.aux_sym_7455) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (aux_sym_7773 g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j h_step_515]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [AuxStruct209.c]
    rw [this, hE j _ (by omega)]; simp


theorem finset_eq_of_complex_lem_2 (aux_sym_2575 : aux_decl_748) {g : ℕ} (C : AuxStruct209 ℂ g) (hC : C.AuxNs91) :
    C.aux_sym_7455 = Finset.univ.image (aux_sym_233 C) ∧ Function.Injective (aux_sym_233 C) := by
  obtain ⟨-, hmono, hrange⟩ := (aux_sym_2575 g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem eq_of_laurent_alg_hom_lem_13 (aux_sym_7773 : AuxNs2638) (h_step_24630 : AuxNs3968.auxDef_12298) {g : ℕ} {C C' E : AuxStruct209 ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_step_31245 : C.AuxNs91) (hCe : C.AuxNs124) (hiso : C.AuxNs199 C' μ Φ)
    (h_step_54047 : E.AuxNs91) (h_step_42209 : E.AuxNs124) (h_step_35653 : E.ring = C'.ring) : E.aux_sym_7455 = C.aux_sym_7455 := by
  have hsub : C.aux_sym_7455 ⊆ E.aux_sym_7455 := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := h_step_35653 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := h_step_42209 k (n + k) (by omega)
      simpa [AuxStruct209.c] using this
    have hch := (((h_step_24630 ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [h_step_54047.aux_sym_8234 k hk' k hk']; simp
    have h0 := coeff_eq_zero_of_laurent_complex_lem aux_sym_7773 C h_step_31245 hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h_step_54047.card, h_step_31245.card])).symm

theorem finset_coeff_mem_of_complex_lem {g : ℕ} (E : AuxStruct209 ℂ g) (h_step_54047 : E.AuxNs91) (h_step_42209 : E.AuxNs124) (aux_sym_1208 : Fin g → ℕ)
    (hG : E.aux_sym_7455 = Finset.univ.image aux_sym_1208) (hinj : Function.Injective aux_sym_1208) (k : ℕ) (hk : k ∉ E.aux_sym_7455)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(aux_sym_1208 b : ℤ)) * F (aux_sym_1208 b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.aux_sym_7455 then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.aux_sym_7455
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [h_step_54047.aux_sym_8234 k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.aux_sym_7455) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := h_step_42209 k (-(l : ℤ) + k) (by omega)
    simp only [AuxStruct209.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem coeff_sum_of_complex_lem (aux_sym_7773 : AuxNs2638) {g : ℕ} (E C' : AuxStruct209 ℂ g) (h_step_54047 : E.AuxNs91) (h_step_42209 : E.AuxNs124)
    (hC' : C'.AuxNs91) (h_step_35653 : E.ring = C'.ring) (aux_sym_1208 : Fin g → ℕ)
    (hG : E.aux_sym_7455 = Finset.univ.image aux_sym_1208) (hinj : Function.Injective aux_sym_1208) (k : ℕ) (hk : k ∉ E.aux_sym_7455)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(aux_sym_1208 b : ℤ)) * (C'.f (aux_sym_1208 b)).coeff n := by
  have hy : E.f k ∈ C'.ring := h_step_35653 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := h_step_42209 k (n + k) (by omega)
    simpa [AuxStruct209.c] using this
  have h := (aux_sym_7773 g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact finset_coeff_mem_of_complex_lem E h_step_54047 h_step_42209 aux_sym_1208 hG hinj k hk _

theorem coeff_sum_eq_zero_of_complex_lem (aux_sym_7773 : AuxNs2638) {g : ℕ} (E C' : AuxStruct209 ℂ g) (h_step_54047 : E.AuxNs91) (h_step_42209 : E.AuxNs124)
    (hC' : C'.AuxNs91) (h_step_35653 : E.ring = C'.ring) (aux_sym_1208 : Fin g → ℕ)
    (hG : E.aux_sym_7455 = Finset.univ.image aux_sym_1208) (hinj : Function.Injective aux_sym_1208) (k : ℕ) (hk : k ∉ E.aux_sym_7455)
    (q : ℕ) : aux_sym_6188 C' q k + ∑ b, (E.f k).coeff (-(aux_sym_1208 b : ℤ)) * aux_sym_6188 C' q (aux_sym_1208 b) = 0 := by
  have hy : E.f k ∈ C'.ring := h_step_35653 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := h_step_42209 k (n + k) (by omega)
    simpa [AuxStruct209.c] using this
  rw [← finset_coeff_mem_of_complex_lem E h_step_54047 h_step_42209 aux_sym_1208 hG hinj k hk]
  exact aux_decl_412 aux_sym_7773 C' hC' _ hy k hyk q

theorem aux_sym_8781 (aux_sym_7773 : AuxNs2638) (aux_sym_2575 : aux_decl_748) {g : ℕ} (E C' : AuxStruct209 ℂ g) (h_step_54047 : E.AuxNs91)
    (h_step_42209 : E.AuxNs124) (hC' : C'.AuxNs91) (h_step_35653 : E.ring = C'.ring) (aux_sym_1208 : Fin g → ℕ)
    (hG : E.aux_sym_7455 = Finset.univ.image aux_sym_1208) (hinj : Function.Injective aux_sym_1208) :
    (Matrix.of fun a b : Fin g => aux_sym_6188 C' (aux_sym_233 C' a) (aux_sym_1208 b)).det ≠ 0 := by
  intro aux_sym_6395
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 aux_sym_6395
  set ω : ℕ → ℂ := fun l => ∑ a, c a * aux_sym_6188 C' (aux_sym_233 C' a) l with hω
  have h_step_38084 : ∀ b, ω (aux_sym_1208 b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have h_step_2164 : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.aux_sym_7455
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact h_step_38084 b
    · have h := fun a => coeff_sum_eq_zero_of_complex_lem aux_sym_7773 E C' h_step_54047 h_step_42209 hC' h_step_35653 aux_sym_1208 hG hinj l hl (aux_sym_233 C' a)
      have hsum : ∑ a, c a * (aux_sym_6188 C' (aux_sym_233 C' a) l +
          ∑ b, (E.f l).coeff (-(aux_sym_1208 b : ℤ)) * aux_sym_6188 C' (aux_sym_233 C' a) (aux_sym_1208 b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (aux_sym_6188 C' (aux_sym_233 C' a) l +
          ∑ b, (E.f l).coeff (-(aux_sym_1208 b : ℤ)) * aux_sym_6188 C' (aux_sym_233 C' a) (aux_sym_1208 b))) =
          ω l + ∑ b, (E.f l).coeff (-(aux_sym_1208 b : ℤ)) * ω (aux_sym_1208 b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [h_step_38084] using hsum
  apply hc0
  funext a'
  have aux_sym_3898 : aux_sym_233 C' a' ∈ C'.aux_sym_7455 := by
    rw [(finset_eq_of_complex_lem_2 aux_sym_2575 C' hC').1]; simp
  have := h_step_2164 (aux_sym_233 C' a')
  simp only [hω, aux_sym_6188, hC'.zero _ aux_sym_3898, HahnSeries.coeff_zero, sub_zero] at this
  have h_step_21209 := (finset_eq_of_complex_lem_2 aux_sym_2575 C' hC').2
  simpa [h_step_21209.eq_iff, eq_comm] using this


theorem aux_sym_296 (aux_sym_7773 : AuxNs2638) (aux_sym_2575 : aux_decl_748) (h_step_24630 : AuxNs3968.auxDef_12298) (h_step_29923 : laurentAlgHomDef_4)
    (h_step_27164 : AuxNs4260) {g : ℕ} {C C' : AuxStruct209 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h_step_31245 : C.AuxNs91) (hCe : C.AuxNs124) (hiso : C.AuxNs199 C' μ Φ) (h_step_23189 : C'.AuxNs91)
    (q aux_sym_1208 : Fin g → ℕ) (G : Finset ℕ) (hq : aux_sym_233 C' = q) (hp : aux_sym_233 C = aux_sym_1208) (h_step_23409 : C.aux_sym_7455 = G) :
    ∃ aux_sym_6395 : (Matrix.of fun a b : Fin g => aux_sym_6188 C' (q a) (aux_sym_1208 b)).det ≠ 0,
      ∃ (E : AuxStruct209 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.AuxNs91 ∧ E.AuxNs124 ∧ E.aux_sym_7455 = G ∧
        C'.AuxNs199 E (Units.mk0 _ aux_sym_6395) Ψ ∧
        (∀ y n, (Ψ y).coeff n = ((Units.mk0 _ aux_sym_6395 ^ n : ℂˣ) : ℂ) * y.coeff n) ∧
        (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => aux_sym_6188 C' (q a) (aux_sym_1208 b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => aux_sym_6188 C' (q a) (aux_sym_1208 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => aux_sym_6188 C' (q a) (aux_sym_1208 b)).adjugate *ᵥ
              fun a => aux_sym_6188 C' (q a) k) b * (C'.f (aux_sym_1208 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp h_step_23409
  obtain ⟨aux_sym_5432, h_step_11624, h_step_54955, h_step_27982⟩ := (h_step_29923 ℂ g C' 1 h_step_23189).2.1 AlgEquiv.refl (h_step_24630 ℂ).1
  have h_step_35653 : aux_sym_5432.ring = C'.ring := by
    rw [← h_step_27982.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have h_step_26686 := eq_of_laurent_alg_hom_lem_13 aux_sym_7773 h_step_24630 h_step_31245 hCe hiso h_step_11624 h_step_54955 h_step_35653
  obtain ⟨h_step_28050, hinj⟩ := finset_eq_of_complex_lem_2 aux_sym_2575 C h_step_31245
  have hG : aux_sym_5432.aux_sym_7455 = Finset.univ.image (aux_sym_233 C) := h_step_26686.trans h_step_28050
  have aux_sym_6395 := aux_sym_8781 aux_sym_7773 aux_sym_2575 aux_sym_5432 C' h_step_11624 h_step_54955 h_step_23189 h_step_35653 (aux_sym_233 C) hG hinj
  set M := Matrix.of fun a b : Fin g => aux_sym_6188 C' (aux_sym_233 C' a) (aux_sym_233 C b) with h_step_20107
  obtain ⟨E, h_step_42986, h_step_54047, aux_sym_9897, h_step_46319, h_step_54429, -, -, hex⟩ := (h_step_27164 ℂ g aux_sym_5432 h_step_11624).2.2.2.2.1 (Units.mk0 _ aux_sym_6395)
  have h_step_32798 := of_laurent_alg_hom_lem h_step_24630 h_step_27982 h_step_46319
  rw [one_mul] at h_step_32798
  refine ⟨aux_sym_6395, E, _, h_step_54047, hex h_step_54955, aux_sym_9897.1.trans h_step_26686, h_step_32798, fun y n => h_step_54429 y n,
    ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [aux_sym_9897.2, AuxStruct209.c, h_step_11624.zero k (h_step_26686 ▸ hk)]
    simp
  · intro k w hw
    rw [aux_sym_9897.2, h_step_54955 k w hw, mul_zero]
  · intro k hk
    rw [aux_sym_9897.2, AuxStruct209.c]
    have := h_step_11624.aux_sym_8234 k (h_step_26686 ▸ hk) k (h_step_26686 ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have aux_sym_6142 : k ∉ aux_sym_5432.aux_sym_7455 := h_step_26686 ▸ hk
    set x : Fin g → ℂ := fun b => (aux_sym_5432.f k).coeff (-(aux_sym_233 C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => aux_sym_6188 C' (aux_sym_233 C' a) k with hu
    have h_step_388 : M *ᵥ x = -u := by
      funext a
      have := coeff_sum_eq_zero_of_complex_lem aux_sym_7773 aux_sym_5432 C' h_step_11624 h_step_54955 h_step_23189 h_step_35653 (aux_sym_233 C) hG hinj k aux_sym_6142 (aux_sym_233 C' a)
      simp only [Matrix.mulVec, dotProduct, h_step_20107, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← h_step_388, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [aux_sym_9897.2, AuxStruct209.c, coeff_sum_of_complex_lem aux_sym_7773 aux_sym_5432 C' h_step_11624 h_step_54955 h_step_23189 h_step_35653 (aux_sym_233 C) hG hinj k aux_sym_6142]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((aux_sym_5432.f k).coeff (-(aux_sym_233 C b : ℤ)) *
        (C'.f (aux_sym_233 C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (aux_sym_233 C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (aux_sym_233 C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, AuxStruct209.c, Finset.mul_sum]
    ring


theorem eq_of_complex_lem_529 {g : ℕ} {C D : AuxStruct209 ℂ g} (h : C.aux_sym_7455 = D.aux_sym_7455) : aux_sym_233 C = aux_sym_233 D := by
  funext a
  simp only [aux_sym_233, h]

theorem aux_sym_4906 {g : ℕ} (C' C0 : AuxStruct209 ℂ g) (h : ∀ b, 1 ≤ aux_sym_233 C0 b) :
    aux_sym_14 C' C0 = (Matrix.of fun a b : Fin g => aux_sym_6188 C' (aux_sym_233 C' a) (aux_sym_233 C0 b)).det := by
  unfold aux_sym_14
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact coeff_eq_of_complex_lem_11 C' a _ (h b)

theorem aux_sym_5914 {P : Type} (c : ℂ) : (fun _ : P => c) ∈ aux_decl_379 P := ⟨‖c‖, fun _ => le_rfl⟩

theorem sum_mem_lem {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ aux_decl_379 P) :
    (fun p => ∑ i ∈ s, f i p) ∈ aux_decl_379 P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem prod_mem_lem_8 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ aux_decl_379 P) :
    (fun p => ∏ i ∈ s, f i p) ∈ aux_decl_379 P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem det_mem_of_matrix_complex_lem_3 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ aux_decl_379 P) : (fun p => (M p).det) ∈ aux_decl_379 P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum_mem_lem _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (aux_decl_379 P).mul_mem (aux_sym_5914 _) (prod_mem_lem_8 _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem aux_lem_16176 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ aux_decl_379 P) (i j : n) : (fun p => (M p).adjugate i j) ∈ aux_decl_379 P := by
  simp only [Matrix.adjugate_apply]
  apply det_mem_of_matrix_complex_lem_3
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact aux_sym_5914 _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev aux_sym_3628 (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

theorem sum_eq_lem_643 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) (k : ℕ)
    (hk : ∀ n < -(k : ℤ), y.coeff n = 0) :
    aux_sym_42 p y = ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * p l := by
  unfold aux_sym_42
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by rw [hk _ (by omega), zero_mul])

theorem aux_lem_32179 {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ k : ℕ, ∀ n < -(k : ℤ), y.coeff n = 0 :=
  ⟨(-y.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem aux_eq_lem_5541 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (p : ℕ → R)
    (y : R⸨X⸩) : ρ (aux_sym_42 p y) = aux_sym_42 (ρ ∘ p) (y.map ρ) := by
  obtain ⟨k, hk⟩ := aux_lem_32179 y
  rw [sum_eq_lem_643 p y k hk, sum_eq_lem_643 _ _ k (fun n hn => by simp [hk n hn]), map_sum]
  simp [map_mul]

theorem map_mul' {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem eq_of_laurent_alg_hom_lem_9 {d : ℂˣ} {Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (y : ℂ⸨X⸩)
    (hΨ : ∀ n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n) (p : ℕ → ℂ) :
    aux_sym_42 (fun l => (d : ℂ) ^ l * p l) (Ψ y) = aux_sym_42 p y := by
  unfold aux_sym_42
  refine finsum_congr fun l => ?_
  rw [hΨ, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have h : (d : ℂ) ^ l ≠ 0 := pow_ne_zero _ d.ne_zero
  rw [show ((d : ℂ) ^ l)⁻¹ * y.coeff (-(l : ℤ)) * ((d : ℂ) ^ l * p l) =
    ((d : ℂ) ^ l)⁻¹ * (d : ℂ) ^ l * (y.coeff (-(l : ℤ)) * p l) by ring, inv_mul_cancel₀ h, one_mul]

theorem complex_eq_of_laurent_alg_hom_lem_2 (hPL : aux_decl_999) {g : ℕ} {C C' E : AuxStruct209 ℂ g} {μ d : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_step_23189 : C'.AuxNs91) (h_step_54047 : E.AuxNs91) (hiso : C.AuxNs199 C' μ Φ)
    (h_step_32798 : C'.AuxNs199 E d Ψ) (hΨ : ∀ y n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n)
    (p p' : ℕ → ℂ) (hp' : aux_decl_954 C' p') (hrel : ∀ j, p j = aux_sym_42 p' (Φ (C.f j))) :
    ∃ q, aux_decl_954 E q ∧ (∀ j, p j = aux_sym_42 q ((Φ.trans Ψ) (C.f j))) ∧
      ∀ k, q k = aux_sym_42 (fun l => (d : ℂ) ^ l * p' l) (E.f k) := by
  have hL := ((hPL ℂ g C' h_step_23189).2 p' hp').2.2.2.2.2 E d Ψ h_step_54047 h_step_32798
  obtain ⟨q, ⟨hq, h_step_4880⟩, -⟩ := hL.1
  have aux_sym_3246 := hL.2 q hq h_step_4880
  refine ⟨q, hq, fun j => ?_, fun k => ?_⟩
  · rw [hrel j, AlgEquiv.trans_apply]
    apply aux_sym_3246
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · have hk : E.f k ∈ E.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← h_step_32798.2] at hk
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hk
    have h_step_25979 : Ψ y = E.f k := hyk
    have h1 : q k = aux_sym_42 q (E.f k) := (((hPL ℂ g E h_step_54047).2 q hq).2.1 k).symm
    rw [h1, ← h_step_25979, ← aux_sym_3246 y hy, eq_of_laurent_alg_hom_lem_9 y (hΨ y)]

theorem of_subalgebra_complex_lem_3 {P : Type} {g : ℕ} (S : Subalgebra ℂ (P → ℂ)) (C₀ : AuxStruct209 S g) (q : ℕ → S)
    (qp : P → ℕ → ℂ)
    (hp : ∀ x, aux_decl_954 (C₀.map ((Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom)) (qp x))
    (hq : ∀ x l, (q l : P → ℂ) x = qp x l) : aux_decl_954 C₀ q := by
  refine ⟨?_, fun l hl => ?_, fun a b => ?_⟩
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).1
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).2.1 l hl
  · apply Subtype.ext; funext x
    have h := (hp x).2.2 a b
    set ρ := (Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom with hρ
    have h_step_10759 : (ρ ∘ q) = qp x := funext fun l => hq x l
    show (q a : P → ℂ) x * (q b : P → ℂ) x = ρ (aux_sym_42 q (C₀.f a * C₀.f b))
    rw [aux_eq_lem_5541, h_step_10759, hq, hq, h, map_mul']
    rfl


theorem aux_decl_21 (e : AuxStruct306) : auxDef_13690 := by
  intro g n M M' μ r i j hg hr hdiff aux_sym_9871 aux_sym_398
  have aux_sym_7773 := e.blocks.fld_1119
  have h_step_24630 := e.blocks.aux_sym_7914
  have aux_sym_2575 := e.aux_sym_6879
  have hPL := e.points
  have h_step_42035 : ∀ (l : ℕ) (w : ℤ),
      DifferentiableOn ℂ (fun s => (M' s).toAuxStruct209.c l w) (ball 0 r) :=
    fun l w => hdiff (Sum.inl (l, w))
  have h_step_27263 : ∀ l : ℕ, DifferentiableOn ℂ (fun s => (M' s).val i l) (ball 0 r) :=
    fun l => hdiff (Sum.inr (i, l))
  have h_step_33306 : ∀ s ∈ ball (0 : ℂ) r,
      (M' s).toAuxStruct209.aux_sym_7455 = (M' 0).toAuxStruct209.aux_sym_7455 ∧ (M' s).toAuxStruct209.AuxNs91 :=
    fun s hs => ⟨(aux_sym_9871 s hs).1, (aux_sym_9871 s hs).2.1⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 aux_sym_398
  set ε := min ε₁ (r / 2) with h_step_14735
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have aux_sym_2202 : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (M s).AuxNs2025 (M 0).aux_sym_7455 ∧
      ∃ Φ, (M s).AuxNs199 (M' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have h_step_40268 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have h_step_24010 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (M 0).toAuxStruct209.aux_sym_7455 with h_step_15761
  set q := aux_sym_233 (M' 0).toAuxStruct209 with h_step_4024
  set aux_sym_1208 := aux_sym_233 (M 0).toAuxStruct209 with h_step_54033
  have h_step_32762 : ∀ b, 1 ≤ aux_sym_1208 b := by
    obtain ⟨⟨⟨aux_sym_6589, -, -, hg0⟩, -⟩, -⟩ := aux_sym_2202 _ hs0.1 hs0.2
    intro b
    have hmem : aux_sym_233 (M ((ε / 2 : ℝ) : ℂ)).toAuxStruct209 b ∈ (M ((ε / 2 : ℝ) : ℂ)).toAuxStruct209.aux_sym_7455 := by
      rw [(finset_eq_of_complex_lem_2 aux_sym_2575 _ aux_sym_6589).1]; simp
    rw [eq_of_complex_lem_529 hg0] at hmem
    exact (aux_sym_6589.range _ hmem).1
  have h_step_19501 : ∀ s ∈ ball (0 : ℂ) r,
      aux_sym_14 (M' s).toAuxStruct209 (M 0).toAuxStruct209 =
        (Matrix.of fun a b : Fin g => aux_sym_6188 (M' s).toAuxStruct209 (q a) (aux_sym_1208 b)).det := by
    intro s hs
    rw [aux_sym_4906 _ _ h_step_32762, eq_of_complex_lem_529 (h_step_33306 s hs).1]
  have hcb : ∀ (l : ℕ) (w : ℤ), (fun p : aux_sym_3628 ε => (M' p.1).toAuxStruct209.c l w) ∈ aux_decl_379 (aux_sym_3628 ε) := by
    intro l w
    have hcont : ContinuousOn (fun s => (M' s).toAuxStruct209.c l w) (closedBall (0 : ℂ) (r / 2)) :=
      (h_step_42035 l w).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (h_step_24010 _ p.2.1)⟩
  have hvb : ∀ l : ℕ, (fun p : aux_sym_3628 ε => (M' p.1).val i l) ∈ aux_decl_379 (aux_sym_3628 ε) := by
    intro l
    have hcont : ContinuousOn (fun s => (M' s).val i l) (closedBall (0 : ℂ) (r / 2)) :=
      (h_step_27263 l).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (h_step_24010 _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (w : ℤ), (fun p : aux_sym_3628 ε => ((M' p.1).toAuxStruct209.f l).coeff w) ∈ aux_decl_379 (aux_sym_3628 ε) := by
    intro l w
    have : (fun p : aux_sym_3628 ε => ((M' p.1).toAuxStruct209.f l).coeff w) =
        fun p => (M' p.1).toAuxStruct209.c l (w + l) := by
      funext p; simp [AuxStruct209.c]
    rw [this]
    exact hcb _ _
  have h_step_45599 : ∀ (q' l : ℕ), (fun p : aux_sym_3628 ε => aux_sym_6188 (M' p.1).toAuxStruct209 q' l) ∈ aux_decl_379 (aux_sym_3628 ε) :=
    fun q' l => (aux_decl_379 _).sub_mem (aux_sym_5914 _) (hcf _ _)
  have : Nonempty (aux_sym_3628 ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : aux_sym_3628 ε,
      ∃ aux_sym_6395 : (Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det ≠ 0,
      ∃ (E : AuxStruct209 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (aux_sym_9275 : ℕ → ℂ), E.AuxNs91 ∧ E.AuxNs124 ∧ E.aux_sym_7455 = G ∧
        (M p.1).toAuxStruct209.AuxNs199 E (μ p.1 * Units.mk0 _ aux_sym_6395) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        (∀ k (m : ℕ), k ∉ G → E.c k ((m + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det ^ (m + 1) *
            (M' p.1).toAuxStruct209.c k ((m + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det ^ m *
            ∑ b, ((Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).adjugate *ᵥ
              fun a => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) k) b *
                ((M' p.1).toAuxStruct209.f (aux_sym_1208 b)).coeff (((m + 1 : ℕ) : ℤ) - k)) ∧
        aux_decl_954 E aux_sym_9275 ∧ (∀ j, (M p.1).val i j = aux_sym_42 aux_sym_9275 (Ψ ((M p.1).toAuxStruct209.f j))) ∧
        ∀ k, aux_sym_9275 k = aux_sym_42 (fun l =>
          ((Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det) ^ l *
          (M' p.1).val i l) (E.f k) := fun p => by
    obtain ⟨⟨⟨h_step_31245, hCe, -, h_step_21196⟩, -⟩, Φ, hΦ⟩ := aux_sym_2202 p.1 p.2.1 p.2.2
    have hM' := aux_sym_9871 p.1 (h_step_40268 _ p.2.1)
    obtain ⟨aux_sym_6395, E, h_step_17131, h_step_54047, h_step_42209, h_step_6029, h_step_42482, h_step_19498, h1, h2, h3, h4⟩ :=
      aux_sym_296 aux_sym_7773 aux_sym_2575 h_step_24630 e.blocks.aux_sym_8896 e.blocks.aux_sym_9134 h_step_31245 hCe hΦ.1 hM'.2.1 q aux_sym_1208 G
        (eq_of_complex_lem_529 hM'.1) (eq_of_complex_lem_529 h_step_21196) h_step_21196
    obtain ⟨aux_sym_9275, hqv, hrel, aux_sym_4336⟩ := complex_eq_of_laurent_alg_hom_lem_2 hPL hM'.2.1 h_step_54047 hΦ.1 h_step_42482 h_step_19498 _ _
      (hM'.2.2 i) (fun j => hΦ.2 i j)
    exact ⟨aux_sym_6395, E, Φ.trans h_step_17131, aux_sym_9275, h_step_54047, h_step_42209, h_step_6029, of_laurent_alg_hom_lem h_step_24630 hΦ.1 h_step_42482, h1, h2, h3, h4, hqv,
      hrel, aux_sym_4336⟩
  choose aux_sym_6395 E Ψ aux_sym_9275 hE using hP
  have h_step_47478 : ∀ a b, (fun p : aux_sym_3628 ε =>
      (Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)) a b) ∈ aux_decl_379 (aux_sym_3628 ε) :=
    fun a b => h_step_45599 _ _
  have hdm := det_mem_of_matrix_complex_lem_3 _ h_step_47478
  have h_step_33971 : ∀ k (w : ℤ), (fun p => (E p).c k w) ∈ aux_decl_379 (aux_sym_3628 ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact aux_sym_5914 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact aux_sym_5914 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact aux_sym_5914 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, w = ((m + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2.1 k m hk
      rw [this]
      refine (aux_decl_379 _).sub_mem ((aux_decl_379 _).mul_mem ((aux_decl_379 _).pow_mem hdm _) (hcb _ _))
        ((aux_decl_379 _).mul_mem ((aux_decl_379 _).pow_mem hdm _) (sum_mem_lem _ _ fun b _ =>
          (aux_decl_379 _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact sum_mem_lem _ _ fun a _ => (aux_decl_379 _).mul_mem (aux_lem_16176 _ h_step_47478 _ _) (h_step_45599 _ _)
  have h_step_37704 : ∀ k, (fun p : aux_sym_3628 ε => ∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
      ((Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det ^ l *
        (M' p.1).val i l)) ∈ aux_decl_379 (aux_sym_3628 ε) :=
    fun k => sum_mem_lem _ _ fun l _ =>
      (aux_decl_379 _).mul_mem (h_step_33971 _ _) ((aux_decl_379 _).mul_mem ((aux_decl_379 _).pow_mem hdm _) (hvb l))
  let aux_sym_8297 : ℕ → aux_decl_379 (aux_sym_3628 ε) := fun k => ⟨_, h_step_37704 k⟩
  have h_step_14299 : ∀ p k, (aux_sym_8297 k : aux_sym_3628 ε → ℂ) p = aux_sym_9275 p k := by
    intro p k
    rw [(hE p).2.2.2.2.2.2.2.2.2.2 k, sum_eq_lem_643 _ _ k]
    · show (∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
          ((Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det ^ l *
            (M' p.1).val i l)) = _
      simp only [AuxStruct209.c, add_sub_cancel_right]
    · intro m hm
      have := (hE p).2.1 k (m + k) (by omega)
      simpa [AuxStruct209.c] using this
  obtain ⟨C₀, h_step_47506, aux_sym_5060⟩ := e.blocks.family g (aux_sym_3628 ε) (aux_decl_379 _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) h_step_33971
  have aux_sym_2239 : ∀ (D : AuxStruct209 (aux_decl_379 (aux_sym_3628 ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (aux_decl_379 _).val.toRingHom)).c k w =
        (D.c k w : aux_sym_3628 ε → ℂ) p := fun _ _ _ _ => rfl
  have h_step_47291 : C₀.AuxNs124 := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← aux_sym_5060 p, aux_sym_2239] at this
    simpa using this
  have aux_sym_4595 : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_1475 : IsUnit (small g : aux_decl_379 (aux_sym_3628 ε)) := by
    rw [← map_natCast (algebraMap ℂ (aux_decl_379 (aux_sym_3628 ε)))]
    exact (IsUnit.mk0 _ aux_sym_4595).map _
  have h_step_20934 : aux_decl_954 C₀ aux_sym_8297 := of_subalgebra_complex_lem_3 _ C₀ aux_sym_8297 aux_sym_9275
    (fun p => by rw [aux_sym_5060 p]; exact (hE p).2.2.2.2.2.2.2.2.1) h_step_14299
  obtain ⟨-, ⟨b, N, ⟨⟨-, h_step_34140, h_step_43032, h_step_16486, h_step_32128, -⟩, h_step_45970, -⟩, -⟩, -⟩ :=
    e.blocks.normalForm (aux_decl_379 (aux_sym_3628 ε)) g C₀ hg h_step_1475 h_step_47506 h_step_47291
  obtain ⟨aux_sym_1137, ⟨h_step_13302, h_step_15587⟩, -⟩ := (((hPL _ g C₀ h_step_47506).2 aux_sym_8297 h_step_20934).2.2.2.2.2 N 1 h_step_16486 h_step_34140 h_step_32128).1
  set z : aux_decl_379 (aux_sym_3628 ε) := ∑ l ∈ Finset.range (j + 1), (N.f j).coeff (-(l : ℤ)) * aux_sym_1137 l with hz
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(z : aux_sym_3628 ε → ℂ) p‖ ≤ B := z.2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, h_step_52723⟩ := hs
  have hs0 : s ≠ 0 := h_step_52723
  set p : aux_sym_3628 ε := ⟨s, hs, hs0⟩ with h_step_12248
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp (aux_decl_379 (aux_sym_3628 ε)).val.toRingHom with hρ
  obtain ⟨Φ', h_step_17480, h_step_39496⟩ := (((h_step_24630 (aux_decl_379 (aux_sym_3628 ε))).2 1).2 h_step_16486 h_step_32128.1).2.2.1 ℂ ρ
  have hI := ((e.blocks.aux_sym_9134 _ g C₀ h_step_47506).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 h_step_16486 Φ' h_step_34140 h_step_32128
    h_step_17480 h_step_39496
  rw [map_one, aux_sym_5060 p] at hI
  obtain ⟨h_step_26313, -, h_step_15145, -, -⟩ := (e.blocks.aux_sym_9134 _ g N h_step_34140).2.2.2.2.2.1 ℂ ρ
  obtain ⟨⟨⟨h_step_31245, hCe, h_step_9951, h_step_21196⟩, -⟩, -⟩ := aux_sym_2202 s hs hs0
  have h_step_54047 : (E p).AuxNs91 := (hE p).1
  have h_step_53596 : (M s).toAuxStruct209.AuxNs199 (E p) (μ s * Units.mk0 _ (aux_sym_6395 p)) (Ψ p) := (hE p).2.2.2.1
  have h_step_12015 : aux_decl_954 (E p) (aux_sym_9275 p) := (hE p).2.2.2.2.2.2.2.2.1
  have h_step_15780 : ∀ j, (M s).val i j = aux_sym_42 (aux_sym_9275 p) (Ψ p ((M s).toAuxStruct209.f j)) :=
    (hE p).2.2.2.2.2.2.2.2.2.1
  obtain ⟨h_step_39797, h_step_33744⟩ := ((hPL _ g N h_step_34140).2 aux_sym_1137 h_step_13302).2.2.2.2.1 ℂ ρ
  have h_step_51432 : ∀ k, aux_sym_9275 p k = aux_sym_42 (ρ ∘ aux_sym_1137) (Φ' ((E p).f k)) := by
    intro k
    have h1 : aux_sym_9275 p k = ρ (aux_sym_8297 k) := (h_step_14299 p k).symm
    rw [h1, h_step_15587 k, ← h_step_33744, ← h_step_39496, ← aux_sym_5060 p]
    rfl
  have aux_sym_3246 := (((hPL ℂ g (E p) h_step_54047).2 (aux_sym_9275 p) h_step_12015).2.2.2.2.2 (N.map ρ) 1 Φ' h_step_26313 hI).2
    (ρ ∘ aux_sym_1137) h_step_39797 h_step_51432
  have aux_sym_1515 : (M s).val i j = aux_sym_42 (ρ ∘ aux_sym_1137) (Φ' (Ψ p ((M s).toAuxStruct209.f j))) := by
    rw [h_step_15780 j]
    apply aux_sym_3246
    rw [← h_step_53596.2]
    exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  have hchain := of_laurent_alg_hom_lem h_step_24630 h_step_53596 hI
  obtain ⟨D, h_step_51885, h_step_38058, hDs, h_step_44711, h_step_3241, -, h_step_30864, h_step_41706⟩ :=
    (e.blocks.aux_sym_9134 ℂ g (M s).toAuxStruct209 h_step_31245).2.2.2.2.1 (μ s * Units.mk0 _ (aux_sym_6395 p) * 1)
  have h1 := of_laurent_alg_hom_lem h_step_24630 (aux_lem_16657 h_step_24630 h_step_44711) hchain
  rw [inv_mul_cancel] at h1
  have h_step_234 : (N.map ρ).aux_sym_7455 = D.aux_sym_7455 := by
    show N.aux_sym_7455 = D.aux_sym_7455
    rw [h_step_43032, hDs.1, h_step_21196]
    exact (congrArg AuxStruct209.aux_sym_7455 (aux_sym_5060 p)).trans (hE p).2.2.1
  have h_step_22190 := ((e.blocks.normalForm ℂ g D hg (IsUnit.mk0 _ aux_sym_4595) h_step_38058 (h_step_41706 hCe)).2.2 (N.map ρ) _
    (h_step_30864 h_step_9951) h_step_26313 (h_step_15145 h_step_45970) h_step_234 h1)
  have h_step_4284 : ∀ y, Φ' (Ψ p y) = h_step_51885 y := by
    intro y
    have := congrArg (fun F : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ => F (h_step_51885 y)) h_step_22190.2
    simpa using this
  rw [h_step_4284] at aux_sym_1515
  set lam := μ s * Units.mk0 _ (aux_sym_6395 p) * 1 with aux_sym_6910
  have hfin : (lam : ℂ) ^ j * (M s).val i j = ρ z := by
    rw [aux_sym_1515, sum_eq_lem_643 _ _ j]
    · rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ρ ((N.f j).coeff (-(l : ℤ))) = (D.f j).coeff (-(l : ℤ)) := by
        rw [← h_step_22190.1]; rfl
      have h_step_21046 : (D.f j).coeff (-(l : ℤ)) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) * ((M s).toAuxStruct209.f j).coeff (-(l : ℤ)) := by
        have := hDs.2 j (-(l : ℤ) + j)
        simp only [AuxStruct209.c, add_sub_cancel_right] at this
        exact this
      have hu : (lam : ℂ) ^ j * ((lam ^ (-(l : ℤ)) : ℂˣ) : ℂ) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]
      rw [map_mul, hc, h_step_21046, h_step_3241, ← mul_assoc, ← mul_assoc, hu]
      rfl
    · intro m hm
      rw [h_step_3241]
      have := hCe j (m + j) (by omega)
      simp only [AuxStruct209.c, add_sub_cancel_right] at this
      rw [this, mul_zero]
  have hlv : ((lam : ℂˣ) : ℂ) =
      μ s * (Matrix.of fun a b : Fin g => aux_sym_6188 (M' s).toAuxStruct209 (q a) (aux_sym_1208 b)).det := by
    have h : ((lam : ℂˣ) : ℂ) =
        μ s * (Matrix.of fun a b : Fin g => aux_sym_6188 (M' p.1).toAuxStruct209 (q a) (aux_sym_1208 b)).det := by
      rw [aux_sym_6910, Units.val_mul, Units.val_mul, Units.val_one, mul_one, Units.val_mk0]
    exact h
  rw [h_step_19501 s (h_step_40268 s hs), ← hlv, hfin]
  exact hB p

end AuxNs1890

theorem AuxNs1890 : auxDef_10576 := by
  exact AuxNs1890.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
