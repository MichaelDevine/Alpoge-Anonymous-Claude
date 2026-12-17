import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEqZero
import Proofs.MvPolynomial.MvpolyPolyLt
import Proofs.MvPolynomial.MvpolyPolyLaurentEqZero

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open aux_sym_5167.aux_sym_7962.AuxNs3968 MvPolynomial MvpolyPowerSeriesNs3 AuxNs6186 MvpolyPolyNs68

variable {R : Type} [CommRing R]

private theorem aux_lt_lem_279 {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem coeff_sum_eq_of_mvpoly_lem_32 {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' aux_sym_8036 => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) aux_sym_8036

private theorem eq_of_mvpoly_laurent_lem_3 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : AuxNs2916 a y)
    (hz : AuxNs2916 b z) {F F' : MvPolynomial (Fin 2) R} (hF : auxDef_10224 a b y z F)
    (hF' : auxDef_10224 a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact aux_lt_lem_279 (hF.2 m h)
    · exact aux_lt_lem_279 (hF'.2 m h)
  have h0 := eq_zero_of_aeval_lem hy hz ((lt_of_coprime_lem_2 hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem coeff_mem_of_mvpoly_laurent_lem {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : AuxNs2916 a y)
    (hz : AuxNs2916 b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : auxDef_10224 a b y z F)
    (hyS : laurentCoeffDef_5 (S : Set R) a (a * b) y) (h_step_3067 : laurentCoeffDef_5 (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have aux_sym_2575 : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have h_step_16576 : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      laurentCoeffDef_5 (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := of_laurent_lem_20 hy (m 0)
    have h2 := of_laurent_lem_20 hz (m 1)
    have h12 := LaurentSubmoduleNs5.of_laurent_lem_22 h1 h2
    exact ⟨h12.2, h12.1, of_laurent_subring_lem_4 S h1.2 h2.2 (of_laurent_subring_lem_3 S hy.2 hyS _) (of_laurent_subring_lem_3 S hz.2 h_step_3067 _)⟩
  have h_step_47145 : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (lt_of_coprime_lem_2 hab).mono (fun m hm => aux_lt_lem_279 (hF.2 m hm))
  have h_step_8232 : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have h_step_31256 : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := coeff_aeval_lem y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (h_step_16576 m).2.1, mul_one, h_step_47145] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_step_31256.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_step_31256.le]; push_cast; ring
      have h1 := of_laurent_subring_lem_3 S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := of_laurent_subring_lem_3 S hz.2 h_step_3067 a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have h_step_12352 : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨aux_sym_8036, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(h_step_16576 m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) aux_sym_8036
      · have h_step_3119 : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (h_step_16576 m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs h_step_12352
  have h_step_38552 : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact h_step_8232 _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [aux_sym_2575, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (h_step_38552 m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem of_mvpoly_laurent_lem_9 {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) {F G : MvPolynomial (Fin 2) R} (hF : auxDef_10224 a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, h_step_11323, hH⟩ := mvpoly_lt_lem (a := a) hb hF.2 G
  have h_step_8519 : H = 0 := eq_zero_of_aeval_lem hy hz ((lt_of_coprime_lem_3 hab).mono hH) (by
    have := congrArg (aeval ![y, z]) h_step_11323
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [h_step_11323, h_step_8519, add_zero]⟩

private theorem of_mvpoly_laurent_lem_10 [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : auxDef_10224 a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (lt_of_coprime_lem_2 hab).mono hL
  have h_step_4123 : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : AuxNs2916 (a * b) (z ^ a) := of_laurent_lem_20 hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have h_step_34892 : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := coeff_aeval_eq_zero_of_mvpoly_lem_10 hy hz L hmax
    rw [coeff_sum_eq_of_mvpoly_lem_32 hinj hm₀, h_step_4123, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := coeff_aeval_eq_zero_of_mvpoly_lem_10 (N := a * b) hy hz L hle
  rw [h_step_4123, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set aux_sym_9404 : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have h_step_8608 : aux_sym_9404 0 = b := by simp [hmb]
  have h_step_5594 : aux_sym_9404 1 = 0 := by simp [hmb]
  have h_step_54025 : aux_sym_9404 0 * a + aux_sym_9404 1 * b = a * b := by rw [h_step_8608, h_step_5594]; ring
  have h_step_3890 : aux_sym_9404 ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (lt_of_coprime_lem_2 hab (hL m' hm'.1) (show aux_sym_9404 1 < a by rw [h_step_5594]; exact ha) (hm'.2.trans h_step_54025.symm)
      ▸ hm'.1) hc
  have h_step_36023 : L.coeff aux_sym_9404 = -1 := by
    rw [← h_step_54025, coeff_sum_eq_of_mvpoly_lem_32 hinj h_step_3890] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : aux_sym_9404 = m
  · subst hmm
    rw [h_step_36023] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have h_step_49257 : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m h_step_49257) fun heq => hmm ?_
    exact (lt_of_coprime_lem_2 hab (hL m h_step_49257) (show aux_sym_9404 1 < a by rw [h_step_5594]; exact ha) (heq.trans h_step_54025.symm)).symm

private def aux_decl_402 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_eq_of_laurent_ring_hom_lem_3 {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (aux_decl_402 ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem of_laurent_ring_hom_lem {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : AuxNs2916 k y) :
    AuxNs2916 k (aux_decl_402 ρ y) :=
  ⟨by rw [coeff_eq_of_laurent_ring_hom_lem_3, hy.1, map_one], fun n hn => by rw [coeff_eq_of_laurent_ring_hom_lem_3, hy.2 n hn, map_zero]⟩

private theorem aeval_eq_of_laurent_ring_hom_lem_2 {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    aux_decl_402 ρ (aeval ![y, z] F) = aeval ![aux_decl_402 ρ y, aux_decl_402 ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (aux_decl_402 ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, laurent_alg_hom_eq_lem_28]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [coeff_eq_of_laurent_ring_hom_lem_3]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => aux_decl_402 ρ (![y, z] i)) = ![aux_decl_402 ρ y, aux_decl_402 ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem exists_of_mvpoly_laurent_lem {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    {aux_sym_6675 : MvPolynomial (Fin 2) K} (h_step_21389 : auxDef_10224 a b (aux_decl_402 ρ y) (aux_decl_402 ρ z) aux_sym_6675) :
    ∃ F, auxDef_10224 a b y z F := by
  have h_step_36023 : ∀ m, aux_sym_6675.coeff m ∈ ρ.range := coeff_mem_of_mvpoly_laurent_lem hab (of_laurent_ring_hom_lem ρ hy)
    (of_laurent_ring_hom_lem ρ hz) ρ.range h_step_21389 (fun w _ => ⟨_, (coeff_eq_of_laurent_ring_hom_lem_3 ρ y _).symm⟩)
    (fun w _ => ⟨_, (coeff_eq_of_laurent_ring_hom_lem_3 ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : aux_sym_6675 ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact h_step_36023 m
  have h_step_43192 : Function.Injective (aux_decl_402 ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← coeff_eq_of_laurent_ring_hom_lem_3, ← coeff_eq_of_laurent_ring_hom_lem_3, hxx])
  refine ⟨F, h_step_43192 ?_, fun m hm => h_step_21389.2 m ?_⟩
  · rw [aeval_eq_of_laurent_ring_hom_lem_2, hF, h_step_21389.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = aux_sym_6675 - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem exists_of_laurent_coprime_lem (aux_sym_9134 : AuxNs4260) (aux_sym_9094 : AuxNs5107) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) {g : ℕ}
    (C : AuxStruct209 R g) (hC : C.AuxNs91) (h_step_32025 : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, auxDef_10224 a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨aux_sym_5794, -, -, hmem, -⟩ := (aux_sym_9134 R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have h_step_21099 := ((aux_sym_9094 (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) aux_sym_5794 rfl).2.2
  let y' : (C.map ρ).ring := ⟨aux_decl_402 ρ y, hmem y h_step_32025⟩
  let z' : (C.map ρ).ring := ⟨aux_decl_402 ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := h_step_21099 a y' (of_laurent_ring_hom_lem ρ hy) ha
  obtain ⟨L, hL, h_step_20551⟩ := mvpoly_laurent_eq_zero_of_finrank_lem (C.map ρ).ring y' z' a hfin hrank
  exact exists_of_mvpoly_laurent_lem ρ hρ hab hy hz
    (of_mvpoly_laurent_lem_10 ha hab (of_laurent_ring_hom_lem ρ hy) (of_laurent_ring_hom_lem ρ hz) hL h_step_20551)

theorem AuxNs3667 : auxDef_11641 := by
  intro aux_sym_9134 aux_sym_9094 R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => eq_of_mvpoly_laurent_lem_3 hab hy hz hF hF',
    fun F S hF hyS h_step_3067 m => coeff_mem_of_mvpoly_laurent_lem hab hy hz S hF hyS h_step_3067 m,
    fun F G hF hG => of_mvpoly_laurent_lem_9 hb hab hy hz hF hG,
    fun g C hdom hC h_step_32025 hzC => by
      have := hdom
      exact exists_of_laurent_coprime_lem aux_sym_9134 aux_sym_9094 ha hab hy hz C hC h_step_32025 hzC⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
