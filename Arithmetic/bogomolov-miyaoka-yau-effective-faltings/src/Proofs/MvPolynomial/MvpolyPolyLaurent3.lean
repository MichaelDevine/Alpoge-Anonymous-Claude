import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent
import Proofs.Submodule.SubmoduleLinearMapSubalgebra
import Proofs.MvPolynomial.MvpolyPolyLaurentMem2
import Proofs.MvPolynomial.MvpolyPolyLaurentEq4
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq2

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs83

open aux_sym_5167.aux_sym_7962.AuxNs1513 aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

def mvpolyLaurentSubalgebraDef (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {y | ∃ (n : ℕ) (H : AuxNs781 K), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H}
  mul_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', h_step_47210, hb⟩
    refine ⟨n + m, H * H', hH.mul h_step_47210, ?_⟩
    rw [map_mul, ← ha, ← hb]; ring
  one_mem' := ⟨0, 1, isHomogeneous_one _ _, by simp⟩
  add_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', h_step_47210, hb⟩
    refine ⟨n + m, H * MvPolynomial.X 0 ^ m + H' * MvPolynomial.X 0 ^ n, ?_, ?_⟩
    · exact (hH.mul (isHomogeneous_X_pow _ _)).add (by
        simpa [add_comm] using h_step_47210.mul (isHomogeneous_X_pow 0 n))
    · simp only [map_add, map_mul, map_pow, aeval_X, ← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, isHomogeneous_zero _ _ _, by simp⟩
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ c, by simp⟩

def mvpolyLaurentAlgHomDef (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {q | ∃ N : ℕ, q * X 0 ^ N ∈ (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show a * b * (X 0 ^ n * X 0 ^ m) = (a * X 0 ^ n) * (b * X 0 ^ m) by ring]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := ⟨0, by simpa using Subalgebra.one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    have hX : X 0 ∈ (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range := ⟨MvPolynomial.X 0, aeval_X _ _⟩
    refine ⟨n + m, ?_⟩
    rw [show (a + b) * X 0 ^ (n + m) = (a * X 0 ^ n) * X 0 ^ m + (b * X 0 ^ m) * X 0 ^ n by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (Subalgebra.pow_mem _ hX _))
      (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ hX _))
  zero_mem' := ⟨0, by simpa using Subalgebra.zero_mem _⟩
  algebraMap_mem' c := ⟨0, by simpa using Subalgebra.algebraMap_mem _ c⟩

def laurentAevalDef_3 (X : Fin 3 → K⸨X⸩) (E : ℕ → AuxNs781 K) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.single (-(n + 1 : ℕ) : ℤ) 1 * aeval X (E n)

def laurentDef_16 (δ : ℕ) (X : Fin 3 → K⸨X⸩) (ι : Fin (aux_sym_2928 δ)) : K⸨X⸩ :=
  HahnSeries.single (-((aux_sym_1882 δ ι).1.2 : ℤ)) 1 * X 2 ^ (aux_sym_1882 δ ι).1.1

def laurentSubmoduleAlgHomDef_3 (X : Fin 3 → K⸨X⸩) (E : ℕ → AuxNs781 K) : Submodule K K⸨X⸩ :=
  Subalgebra.toSubmodule (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range ⊔ Subalgebra.toSubmodule (mvpolyLaurentSubalgebraDef X) ⊔
    Submodule.span K (Set.range (laurentAevalDef_3 X E))

variable {δ : ℕ} {G : AuxNs781 K} {X : Fin 3 → K⸨X⸩} {E : ℕ → AuxNs781 K}

lemma laurent_eq_lem_6 (hP : laurentCoeffFinsuppDef δ G X) (j : ℕ) :
    HahnSeries.single (-(j : ℤ)) (1 : K) * X 0 ^ j = 1 := by
  rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

lemma aeval_eq_of_laurent_lem_4 (hB : AuxNs1996) (hP : laurentCoeffFinsuppDef δ G X) {f : K⸨X⸩} (hf : f ∈ aux_decl_46 X) :
    (∃ (n : ℕ) (H : AuxNs781 K), H.IsHomogeneous n ∧ f * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : AuxNs781 K), H.IsHomogeneous n ∧ f * X 2 ^ n = aeval X H := by
  obtain ⟨hG, -, -, h_step_54353, hX1, ρ, hρ⟩ := hP
  rw [((hB δ K G hG).2 _ _ _ hρ).1 f] at hf
  refine (MvpolyPowerSeriesNs2.aux_iff_lem_7 (by simp [h_step_54353]) (by simp [hX1]) ?_ f).mp hf
  simpa using (hρ.2.1 2).1

lemma aux_le_lem_10315 (hB : AuxNs1996) (hP : laurentCoeffFinsuppDef δ G X) : aux_decl_46 X ≤ mvpolyLaurentSubalgebraDef X :=
  fun _ hf => (aeval_eq_of_laurent_lem_4 hB hP hf).1

lemma laurent_alg_hom_le_lem : (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range ≤ mvpolyLaurentAlgHomDef X :=
  fun q hq => ⟨0, by simpa using hq⟩

lemma aux_le_lem_4352 : mvpolyLaurentSubalgebraDef X ≤ mvpolyLaurentAlgHomDef X := by
  rintro q ⟨n, H, -, h⟩
  exact ⟨n, H, h.symm⟩

private lemma laurent_alg_hom_eq_lem_28 (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma le_of_laurent_lem_2 {x : K⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : K))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma le_of_laurent_coeff_lem_3 {x : K⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    (a : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by rw [← hg] at hlt; exact_mod_cast hlt))

private lemma aux_le_lem_4050 (hP : laurentCoeffFinsuppDef δ G X) : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨-, -, -, h_step_54353, hX1, ρ, hρ⟩ := hP
  intro i
  apply le_of_laurent_coeff_lem_3
  intro m hm
  fin_cases i
  · simp [h_step_54353, HahnSeries.coeff_single, show m ≠ 1 by omega]
  · simp [hX1, HahnSeries.coeff_one, show m ≠ 0 by omega]
  · exact (hρ.2.1 2).2 m hm

private lemma aeval_le_lem_8 (hP : laurentCoeffFinsuppDef δ G X) (F : AuxNs781 K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, laurent_alg_hom_eq_lem_28]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (aux_le_lem_4050 hP i)

lemma coeff_aeval_eq_zero_lem (hP : laurentCoeffFinsuppDef δ G X) (F : AuxNs781 K) {m : ℤ} (hm : m < 0) : (aeval X F).coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) (aeval_le_lem_8 hP F))

lemma coeff_eq_zero_lem_28 (hP : laurentCoeffFinsuppDef δ G X) (hE : laurentAlgHomAevalDef δ X E) (n : ℕ) {i : ℤ} (hi : i ≤ n) :
    (aeval X (E n)).coeff i = if i = 0 then 1 else 0 := by
  obtain ⟨-, ⟨u, ⟨U, rfl⟩, hu⟩, -, -⟩ := hE n
  have h2 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * aeval X U).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
      obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
      apply le_of_laurent_coeff_lem_3
      intro m hm
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
      · exact (hρ.2.1 2).2 m h
      · subst h; simpa using (hρ.2.1 2).1
    have := add_le_add (le_of_laurent_lem_2 h1 (n + 1)) (aeval_le_lem_8 hP U)
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz : (X 2 ^ (n + 1) * aeval X U).coeff i = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by push_cast; exact_mod_cast (by omega : i < n + 1)) h2)
  have := congrArg (fun x : K⸨X⸩ => x.coeff i) hu
  simp only [HahnSeries.coeff_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [hz, sub_eq_zero] at this
  rw [← this, HahnSeries.coeff_one]
  split_ifs <;> rfl

lemma aux_sym_2372 (hP : laurentCoeffFinsuppDef δ G X) (ι : Fin (aux_sym_2928 δ)) : laurentDef_16 δ X ι ∈ mvpolyLaurentAlgHomDef X := by
  refine ⟨(aux_sym_1882 δ ι).1.2, MvPolynomial.X 2 ^ (aux_sym_1882 δ ι).1.1, ?_⟩
  rw [laurentDef_16, mul_comm (HahnSeries.single _ _), mul_assoc, laurent_eq_lem_6 hP, mul_one]
  simp

lemma aeval_eq_lem_139 (hP : laurentCoeffFinsuppDef δ G X) (n : ℕ) :
    laurentAevalDef_3 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [laurentAevalDef_3, mul_comm (HahnSeries.single _ _), mul_assoc, laurent_eq_lem_6 hP, mul_one]

lemma subalgebra_le_lem_3 (hP : laurentCoeffFinsuppDef δ G X) : laurentSubmoduleAlgHomDef_3 X E ≤ Subalgebra.toSubmodule (mvpolyLaurentAlgHomDef X) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun q hq => laurent_alg_hom_le_lem hq
  · exact fun q hq => aux_le_lem_4352 hq
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, E n, (aeval_eq_lem_139 hP n).symm⟩

lemma laurent_submodule_mem_lem_2 (hP : laurentCoeffFinsuppDef δ G X) (hE : laurentAlgHomAevalDef δ X E) {q : K⸨X⸩} (hq : q ∈ mvpolyLaurentAlgHomDef X)
    {N : ℕ} (hz : q * X 2 ^ N ∈ (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range) :
    q ∈ Subalgebra.toSubmodule (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range ⊔
      Submodule.span K (Set.range (laurentAevalDef_3 X E)) := by
  obtain ⟨aux_sym_3759, aux_sym_2439⟩ := hq
  set S := (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_step_33553 : ∀ k : ℕ, X 0 ^ k = HahnSeries.single (k : ℤ) 1 := fun k => by
    rw [hP.2.2.2.1, HahnSeries.single_pow, one_pow]; simp
  set L := max aux_sym_3759 N
  set v := q - ∑ n ∈ Finset.range aux_sym_3759, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * laurentAevalDef_3 X E n with h_step_46596
  have hz2 : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · subst h; simpa using (hρ.2.1 2).1
  have hqc : ∀ m : ℤ, m < -(aux_sym_3759 : ℤ) → q.coeff m = 0 := by
    intro m hm
    obtain ⟨F, hF⟩ := aux_sym_2439
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF
    have h := coeff_aeval_eq_zero_lem hP F (m := m + aux_sym_3759) (by omega)
    rw [hF, h_step_33553, HahnSeries.coeff_mul_single_add, mul_one] at h
    exact h
  have hpc : ∀ (n : ℕ) (m : ℤ), m < 0 → (laurentAevalDef_3 X E n).coeff m = if m = -(n + 1 : ℕ) then 1 else 0 := by
    intro n m hm
    rw [laurentAevalDef_3, HahnSeries.coeff_single_mul, one_mul, coeff_eq_zero_lem_28 hP hE n (by push_cast; omega)]
    push_cast
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have aux_sym_6589 : v ∈ S := by
    obtain ⟨-, hu, hw, ht⟩ := hE L
    refine MvpolyPolyNs3.aeval_mem_of_laurent_coeff_lem hP.2.2.2.1 hP.2.2.2.2.1 hz2 (N := aux_sym_3759) (M := L + 1)
      (by omega) (AlgHom.mem_range_self _ _) hu hw ht ?_ ?_ ?_
    · intro m hm
      rw [h_step_46596, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp only [laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_mul, sub_zero, hpc _ m hm, mul_ite, mul_one,
        mul_zero]
      by_cases hmN : -(aux_sym_3759 : ℤ) ≤ m
      · rw [Finset.sum_eq_single_of_mem (-m - 1).toNat (by simp; omega)]
        · rw [if_pos (by omega), show (-(((-m - 1).toNat + 1 : ℕ) : ℤ)) = m by omega, sub_self]
        · intro b _ hb
          rw [if_neg (by omega)]
      · rw [hqc m (by omega), Finset.sum_eq_zero (fun b hb => by
          rw [if_neg (by simp at hb; omega)]), sub_zero]
    · rw [h_step_46596, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ aux_sym_2439 (Subalgebra.sum_mem _ fun n hn => ?_)
      have hn' : n + 1 ≤ aux_sym_3759 := by simp at hn; omega
      rw [mul_assoc, show X 0 ^ aux_sym_3759 = X 0 ^ (n + 1) * X 0 ^ (aux_sym_3759 - (n + 1)) by
        rw [← pow_add]; congr 1; omega, ← mul_assoc (laurentAevalDef_3 X E n), aeval_eq_lem_139 hP]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) (Subalgebra.pow_mem _ (hX 0) _))
    · rw [h_step_46596, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun n hn => ?_)
      · rw [show X 2 ^ (L + 1) = X 2 ^ N * X 2 ^ (L + 1 - N) by
          rw [← pow_add]; congr 1; omega, ← mul_assoc]
        exact Subalgebra.mul_mem _ hz (Subalgebra.pow_mem _ (hX 2) _)
      · have aux_sym_6924 : n ≤ L := by simp at hn; omega
        obtain ⟨-, -, ⟨w, h_step_53232, hw⟩, -⟩ := hE n
        have h_step_38512 : laurentAevalDef_3 X    E n * X 2 ^ (n + 1) = w := by
          rw [laurentAevalDef_3, mul_assoc,   mul_comm (aeval X (E n)), hw, ← mul_assoc,
            laurent_eq_lem_6 hP,             one_mul]
        rw [mul_assoc, show X 2     ^ (L + 1) = X 2 ^ (n + 1) * X 2 ^ (L - n) by
          rw [← pow_add]; congr     1; omega, ← mul_assoc (laurentAevalDef_3 X E n), h_step_38512]
        exact Subalgebra.mul_mem    _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _     h_step_53232 (Subalgebra.pow_mem _ (hX 2) _))
  have hqv : q = v + ∑ n ∈ Finset.range aux_sym_3759, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * laurentAevalDef_3 X E n := by
    rw [h_step_46596]; ring
  rw [hqv]
  refine Submodule.add_mem _ (Submodule.mem_sup_left aux_sym_6589) (Submodule.mem_sup_right ?_)
  exact Submodule.sum_mem _ fun n _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma mem_of_laurent_lem_7 (hB : AuxNs1996) (hP : laurentCoeffFinsuppDef δ G X) {f : K⸨X⸩} (hf : f ∈ aux_decl_46 X)
    {q : K⸨X⸩} (hq : q ∈ mvpolyLaurentAlgHomDef X) : f * q ∈ mvpolyLaurentAlgHomDef X :=
  Subalgebra.mul_mem _ (aux_le_lem_4352 (aux_le_lem_10315 hB hP hf)) hq

lemma laurent_alg_hom_mem_lem (hP : laurentCoeffFinsuppDef δ G X) (hE : laurentAlgHomAevalDef δ X E) (n : ℕ) :
    laurentAevalDef_3 X E n * X 2 ^ (n + 1) ∈ (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range := by
  obtain ⟨-, -, ⟨w, h_step_53232, hw⟩, -⟩ := hE n
  rw [laurentAevalDef_3, mul_assoc, mul_comm (aeval X (E n)), hw, ← mul_assoc, laurent_eq_lem_6 hP, one_mul]
  exact h_step_53232

lemma mem_of_laurent_lem_2 (hB : AuxNs1996) (hP : laurentCoeffFinsuppDef δ G X) (hE : laurentAlgHomAevalDef δ X E)
    {f : K⸨X⸩} (hf : f ∈ aux_decl_46 X) {q : K⸨X⸩} (hq : q ∈ laurentSubmoduleAlgHomDef_3 X E) : f * q ∈ laurentSubmoduleAlgHomDef_3 X E := by
  obtain ⟨-, aux_sym_6166, aux_sym_1830, -, hfz⟩ := aeval_eq_of_laurent_lem_4 hB hP hf
  have key : ∀ x ∈ mvpolyLaurentAlgHomDef X, ∀ M : ℕ, x * X 2 ^ M ∈ (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range →
      f * x ∈ laurentSubmoduleAlgHomDef_3 X E := by
    intro x hx M h_step_42628
    have h := laurent_submodule_mem_lem_2 hP hE (mem_of_laurent_lem_7 hB hP hf hx) (N := aux_sym_6166 + M) (by
      rw [pow_add, show f * x * (X 2 ^ aux_sym_6166 * X 2 ^ M) = (f * X 2 ^ aux_sym_6166) * (x * X 2 ^ M) by ring, hfz]
      exact Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) h_step_42628)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) (Submodule.mem_sup_right hb)
  suffices h : laurentSubmoduleAlgHomDef_3 X E ≤ (laurentSubmoduleAlgHomDef_3 X E).comap (LinearMap.mulLeft K f) from h hq
  refine sup_le (sup_le ?_ ?_) ?_
  · intro a ha
    exact key a (laurent_alg_hom_le_lem ha) 0 (by simpa using ha)
  · intro b hb
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Subalgebra.mul_mem _ (aux_le_lem_10315 hB hP hf) hb))
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact key _ (subalgebra_le_lem_3 hP (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n))))
      (n + 1)
      (laurent_alg_hom_mem_lem hP hE n)

private lemma aux_lem_29165 (N : Polynomial K) (hN : N ≠ 0) :
    ∃ (m : ℕ) (c : K) (h : Polynomial K), c ≠ 0 ∧ N = Polynomial.X ^ m * (Polynomial.C c + Polynomial.X * h) := by
  induction hd : N.natDegree using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases h0 : N.coeff 0 = 0
    · have hN' : N = Polynomial.X * N.divX := by
        have := Polynomial.X_mul_divX_add N
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have aux_sym_2075 : N.divX ≠ 0 := fun h => hN (by rw [hN', h, mul_zero])
      have hlt : N.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have : N.natDegree ≠ 0 := by
          intro hz
          rw [Polynomial.natDegree_eq_zero] at hz
          obtain ⟨a, ha⟩ := hz
          rw [← ha, Polynomial.coeff_C_zero] at h0
          exact hN (by rw [← ha, h0, map_zero])
        omega
      obtain ⟨m, c, h, hc, he⟩ := ih _ hlt N.divX aux_sym_2075 rfl
      exact ⟨m + 1, c, h, hc, by rw [hN', he, pow_succ]; ring⟩
    · exact ⟨0, N.coeff 0, N.divX, h0, by rw [pow_zero, one_mul, add_comm, Polynomial.X_mul_divX_add]⟩

lemma mem_of_laurent_lem (hB : AuxNs1996) (hP : laurentCoeffFinsuppDef δ G X) {f : K⸨X⸩} (hf : f ∈ aux_decl_46 X)
    (aux_sym_706 : f ≠ 0) {q : K⸨X⸩} (hq : q ∈ mvpolyLaurentAlgHomDef X) :
    ∃ q' ∈ mvpolyLaurentAlgHomDef X, f * q' - q ∈ laurentSubmoduleAlgHomDef_3 X E := by
  obtain ⟨⟨n, F, -, h_step_20863⟩, -⟩ := aeval_eq_of_laurent_lem_4 hB hP hf
  obtain ⟨L, h_step_960⟩ := hq
  have h_step_54353 : X 0 ≠ 0 := by
    rw [hP.2.2.2.1]; exact HahnSeries.single_ne_zero one_ne_zero
  have hF0 : aeval X F ≠ 0 := by rw [← h_step_20863]; exact mul_ne_zero aux_sym_706 (pow_ne_zero _ h_step_54353)
  obtain ⟨f', h_step_53838, N, hN, h_step_45346⟩ := MvpolyPolyNs31.aeval_ne_zero_lem_29 hP (AlgHom.mem_range_self _ F) hF0
  obtain ⟨m, c, h, hc, rfl⟩ := aux_lem_29165 N hN
  set S := (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_step_52184 : Polynomial.aeval (X 0) h ∈ S := by
    have : Algebra.adjoin K {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hX 0))
    exact this (Polynomial.aeval_mem_adjoin_singleton K (X 0))
  set t : K⸨X⸩ := -(X 0 * Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹ with h_step_40009
  have htS : t ∈ S := Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hX 0) h_step_52184))
    (Subalgebra.algebraMap_mem _ _)
  have hct : algebraMap K K⸨X⸩ c * (1 - t) = algebraMap K K⸨X⸩ c + X 0 * Polynomial.aeval (X 0) h := by
    have hcc : algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [h_step_40009]
    linear_combination (X 0 * Polynomial.aeval (X 0) h) * hcc
  have h_step_52827 : HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m = 1 := laurent_eq_lem_6 hP m
  set P : K⸨X⸩ := ∑ i ∈ Finset.range L, t ^ i
  have h_step_32314 : P ∈ S := Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ htS _
  refine ⟨f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ⟨L, h_step_960⟩) ⟨m, by rw [h_step_52827]; exact Subalgebra.one_mem _⟩
    exact laurent_alg_hom_le_lem (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h_step_53838
      (Subalgebra.pow_mem _ (hX 0) _)) (Subalgebra.algebraMap_mem _ _)) h_step_32314)
  · have h_step_7688 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) - q =
        -(t ^ L * q) := by
      have h1 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) =
          (aeval X F * f') * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1 := by
        rw [← h_step_20863]; ring
      rw [h1, h_step_45346]
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      rw [← hct]
      have h_step_54523 : (1 - t) * P = 1 - t ^ L := by
        rw [show (1 - t) * P = -((∑ i ∈ Finset.range L, t ^ i) * (t - 1)) by simp only [P]; ring, geom_sum_mul]
        ring
      calc X 0 ^ m * (algebraMap K K⸨X⸩ c * (1 - t)) * algebraMap K K⸨X⸩ c⁻¹ * P * q *
            HahnSeries.single (-(m : ℤ)) 1 - q
          = (HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m) *
              (algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹) * ((1 - t) * P) * q - q := by ring
        _ = -(t ^ L * q) := by
          rw [h_step_52827, ← map_mul, mul_inv_cancel₀ hc, map_one, h_step_54523]; ring
    rw [h_step_7688]
    refine Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    obtain ⟨F', hF'⟩ := h_step_960
    have h_step_14728 : t ^ L = X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L := by
      rw [← mul_pow]; congr 1; rw [h_step_40009]; ring
    show t ^ L * q ∈ S
    rw [h_step_14728, show X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L * q =
      (q * X 0 ^ L) * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L by ring]
    exact Subalgebra.mul_mem _ ⟨F', hF'⟩ (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ h_step_52184) (Subalgebra.algebraMap_mem _ _)) _)

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs83
