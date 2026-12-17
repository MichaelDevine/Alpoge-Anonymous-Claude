import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial Module V.aux_sym_956

namespace AuxNs1295

variable {K : Type} [Field K] [CharZero K]

def AuxNs245 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def AuxNs5348 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem aux_lem_366 (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem aux_lem_222 {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem aux_lem_8378 {y : K} (h : y ∈ A) : AuxNs245 A q y :=
  ⟨1, aux_lem_366 q, by simpa using h⟩

theorem AuxNs245.mul {y y' : K} (h : AuxNs245 A q y) (h' : AuxNs245 A q y') : AuxNs245 A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_step_29111⟩ := h'
  refine ⟨s * s', aux_lem_222 hs hs', ?_⟩
  have := A.mul_mem hsy h_step_29111
  push_cast
  convert this using 1
  ring

theorem prod_mem_of_finset_lem_10 {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, AuxNs245 A q (y i)) :
    AuxNs245 A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (aux_lem_8378 A.one_mem) h

theorem of_submodule_lem_38 {L : Submodule A K} {y : K} (h : y ∈ L) : AuxNs5348 A q L y :=
  ⟨1, aux_lem_366 q, by simpa using h⟩

theorem AuxNs5348.add {L : Submodule A K} {y y' : K} (h : AuxNs5348 A q L y)
    (h' : AuxNs5348 A q L y') : AuxNs5348 A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_step_29111⟩ := h'
  refine ⟨s * s', aux_lem_222 hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s h_step_29111)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem AuxNs5348.mul {L : Submodule A K} {c y : K} (hc : AuxNs245 A q c) (h : AuxNs5348 A q L y) :
    AuxNs5348 A q L (c * y) := by
  obtain ⟨s, hs, aux_sym_9897⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', aux_lem_222 hs hs', ?_⟩
  have := L.smul_mem (⟨_, aux_sym_9897⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem sum_mem_of_submodule_finset_lem_4 {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, AuxNs5348 A q L (y i)) : AuxNs5348 A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (of_submodule_lem_38 L.zero_mem) h

theorem mem_of_submodule_lem_97 (L : Submodule A K) (y : K) (h : ∀ q, AuxNs5348 A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have aux_sym_5952 : J = ⊤ := by
    by_contra aux_sym_5952
    obtain ⟨m, hm, h_step_45809⟩ := Ideal.exists_le_maximal J aux_sym_5952
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (h_step_45809 (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := aux_sym_5952 ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem derivation_sum_eq_lem_3 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm h_step_50446 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ h_step_50446 (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem derivation_sum_eq_lem_7 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : AuxNs245 _ q z) :
    ∃ c : ι → K, (∀ j, AuxNs245 _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, aux_sym_2965⟩ := hz
  obtain ⟨c, hc, hD⟩ := derivation_sum_eq_lem_3 u aux_sym_2965
  obtain ⟨c', hc', hD'⟩ := derivation_sum_eq_lem_3 u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, aux_lem_222 hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ aux_sym_2965 (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem sum_prod_eq_of_derivation_lem {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    aux_sym_343 δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * aux_sym_343 δ fun a => u (J a) := by
  unfold aux_sym_343
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem submodule_sum_of_derivation_lem {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, AuxNs245 _ q (c a))
    (hz : ∀ a e i, AuxNs245 _ q (z a e i)) :
    AuxNs5348 _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, aux_sym_343 δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, aux_sym_343 δ (z a e)) := by
  refine sum_mem_of_submodule_finset_lem_4 _ _ fun a _ => AuxNs5348.mul (hc a) ?_
  choose C hC hCD using fun e i => derivation_sum_eq_lem_7 u (hz a e i)
  have aux_sym_4200 : ∀ e, aux_sym_343 δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * aux_sym_343 δ fun i => u (J i) :=
    fun e => sum_prod_eq_of_derivation_lem δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [aux_sym_4200]
  rw [Finset.prod_univ_sum]
  refine sum_mem_of_submodule_finset_lem_4 _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact AuxNs5348.mul (prod_mem_of_finset_lem_10 _ _ fun e _ => prod_mem_of_finset_lem_10 _ _ fun i _ => hC e i (I e i))
    (of_submodule_lem_38 (Submodule.subset_span ⟨I, rfl⟩))

end AuxNs1295

end aux_sym_5167.AuxNs5782
