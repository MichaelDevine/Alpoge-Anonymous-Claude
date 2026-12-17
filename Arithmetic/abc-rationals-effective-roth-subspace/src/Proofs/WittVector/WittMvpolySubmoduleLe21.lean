import Proofs.WittVector.WittMvpolySubmodule89

section

noncomputable section

namespace aux_sym_4781.AuxNs6450.AuxNs4568
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section auxDef_2810
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}

theorem sum_prod_le_of_witt_lem {d : ℕ} (f : WittVector p S) (N : ℕ) (v : Fin d → S)
    (aux_sym_6589 : ∀ i k, i ≠ k → v i * v k ∈ wittSubmoduleIdealDef n f N) :
    ∀ (s : ℕ) (e : Fin d → ℕ), 2 * s ≤ ∑ i, e i → (∀ i, e i + s ≤ ∑ i, e i) →
      ∏ i, v i ^ e i ∈ wittSubmoduleIdealDef n f (s * N) := by
  intro s
  induction s with
  | zero => intro e _ _; rw [zero_mul]; exact aux_sym_10339 _ _
  | succ s ih =>
    intro e h2 hmax
    classical
    obtain ⟨i0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := e) (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ e ⟨i0, Finset.mem_univ _⟩
    have h_step_12352 := Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
    obtain ⟨k, hk, aux_sym_6142⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ.erase i) (f := e)
      (by have := hmax i; omega)
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have h_step_44514 : 1 ≤ e k := Nat.one_le_iff_ne_zero.mpr aux_sym_6142
    have aux_sym_5070 : 1 ≤ e i := le_trans h_step_44514 (hi k (Finset.mem_univ k))
    set e' : Fin d → ℕ := fun m => e m - (if m = i then 1 else 0) -
        (if m = k then 1 else 0) with aux_sym_7719
    have hsplit : ∀ m, e m = e' m + (if m = i then 1 else 0) + (if m = k then 1 else 0) := by
      intro m
      simp only [aux_sym_7719]
      by_cases h1 : m = i
      · have h2 : m ≠ k := fun h => hki (h ▸ h1)
        have : 1 ≤ e m := h1 ▸ aux_sym_5070
        rw [if_pos h1, if_neg h2]; omega
      · by_cases h2 : m = k
        · have : 1 ≤ e m := h2 ▸ h_step_44514
          rw [if_neg h1, if_pos h2]; omega
        · rw [if_neg h1, if_neg h2]; omega
    have hsum : ∑ m, e m = ∑ m, e' m + 1 + 1 := by
      rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have aux_sym_8200 : ∏ m, v m ^ e m = (v i * v k) * ∏ m, v m ^ e' m := by
      have h : ∀ m, v m ^ e m =
          v m ^ e' m * ((if m = i then v m else 1) * (if m = k then v m else 1)) := by
        intro m
        rw [hsplit m, pow_add, pow_add, mul_assoc]
        congr 2 <;> split_ifs <;> simp
      rw [Finset.prod_congr rfl fun m _ => h m, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    have h2' : 2 * s ≤ ∑ m, e' m := by omega
    have h_step_5434 : ∀ m, e' m + s ≤ ∑ m, e' m := by
      intro m
      have hm := hsplit m
      have hmm := hmax m
      by_cases h1 : m = i
      · have h2 : m ≠ k := fun h => hki (h ▸ h1)
        rw [if_pos h1, if_neg h2] at hm; omega
      · by_cases h2 : m = k
        · rw [if_neg h1, if_pos h2] at hm; omega
        · rw [if_neg h1, if_neg h2] at hm
          have h3 : e m + e i + e k ≤ ∑ x, e x := by
            have hsub : ({m, i, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset (f := e) hsub
            rwa [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair hki.symm, ← add_assoc]
                at this
          have := hi m (Finset.mem_univ m)
          omega
    rw [aux_sym_8200, show (s + 1) * N = N + s * N by ring]
    exact mem_of_witt_lem_10 f (aux_sym_6589 i k hki.symm) (ih e' h2' h_step_5434)

theorem ideal_sum_eq_lem_2 {d : ℕ} (w : Fin d → S) (M : ℕ) :
    (∑ i, w i) ^ M ∈ Ideal.span {z | ∃ e : Fin d → ℕ, ∑ i, e i = M ∧ z = ∏ i, w i ^ e i} := by
  classical
  induction M with
  | zero => exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ M ih =>
    rw [pow_succ, Finset.mul_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    refine Submodule.span_induction (p := fun z _ =>
      z * w i ∈ Ideal.span {z | ∃ e : Fin d → ℕ, ∑ i, e i = M + 1 ∧ z = ∏ i, w i ^ e i}) ?_ ?_
          ?_ ?_ ih
    · rintro _ ⟨e, he, rfl⟩
      refine Ideal.subset_span ⟨e + Pi.single i 1, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, he]
      · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, pow_zero])
            (by simp),
          Pi.single_eq_same, pow_one]
    · simp
    · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
    · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

end auxDef_2810

theorem ideal_alg_hom_mem_of_finset_lem {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]
    {ι : Type}
    [DecidableEq ι] (a b : ι → K) (x y : S) (s : Finset ι) (hs : s.Nonempty)
    (hab : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → a i * b k - a k * b i ≠ 0) :
    y ^ (s.card - 1) ∈ Ideal.span ((fun i => ∏ k ∈ s.erase i,
      (algebraMap K S (a k) * x + algebraMap K S (b k) * y)) '' (s : Set ι)) := by
  revert hs hab
  refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
  intro c s hc ih hs hab
  set L : ι → S := fun k => algebraMap K S (a k) * x + algebraMap K S (b k) * y with hL
  rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
  · refine Ideal.subset_span ⟨c, by simp, ?_⟩
    simp
  have ih' := ih aux_sym_8036 fun i hi k hk hik => hab i (Finset.mem_insert_of_mem hi) k
      (Finset.mem_insert_of_mem hk) hik
  have hcard : (insert c s).card - 1 = s.card - 1 + 1 := by
    have h1 : (insert c s).card = s.card + 1 := by simp [hc]
    have := Finset.card_pos.mpr aux_sym_8036
    omega
  rw [hcard, pow_succ']
  refine Submodule.span_induction
      (p := fun z _ => y * z ∈ Ideal.span ((fun i => ∏ k ∈ (insert c s).erase i, L k) ''
    ((insert c s : Finset ι) : Set ι))) ?_ ?_ ?_ ?_ ih'
  · rintro _ ⟨i, hi, rfl⟩
    have hi : i ∈ s := hi
    have hci : c ≠ i := fun h => hc (h ▸ hi)
    have aux_sym_6395 : a i * b c - a c * b i ≠ 0 :=
      hab i (Finset.mem_insert_of_mem hi) c (Finset.mem_insert_self c s) hci.symm
    have key : algebraMap K S (a i) * L c - algebraMap K S (a c) * L i = algebraMap K S
        (a i * b c - a c * b i) * y := by
      simp only [hL, map_sub, map_mul]
      ring
    have h1 : L c * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase i, L k := by
      rw [Finset.erase_insert_of_ne hci, Finset.prod_insert
          (fun h => hc (Finset.mem_of_mem_erase h))]
    have h2 : L i * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase c, L k := by
      rw [Finset.erase_insert hc, Finset.mul_prod_erase s L hi]
    have hy : y * ∏ k ∈ s.erase i, L k = algebraMap K S (a i * b c - a c * b i)⁻¹ *
        (algebraMap K S (a i) * (L c * ∏ k ∈ s.erase i, L k) -
          algebraMap K S (a c) * (L i * ∏ k ∈ s.erase i, L k)) := by
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, key, ← mul_assoc, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ aux_sym_6395,
        map_one, one_mul]
    show y * ∏ k ∈ s.erase i, L k ∈ _
    rw [hy, h1, h2]
    refine Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, ?_, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, ?_, rfl⟩)))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self c s)
  · simp
  · intro u v _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r u _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

theorem coeff_prod_eq_of_finset_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → WittVector p S) : (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  refine Finset.induction_on s (by simp) fun c s hc ih => ?_
  rw [Finset.prod_insert hc, Finset.prod_insert hc, WittVector.mul_coeff_zero, ih]

end aux_sym_4781.AuxNs6450.AuxNs4568

namespace aux_sym_4781.AuxNs6450
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs4568

theorem aux_lem_33485 : wittPrimeCoeffDef_11 := by
  intro p _ n d t α β Q _ hn hd _ hind _ hQ
  classical
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  haveI : CharP (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) p :=
    charP_of_injective_algebraMap
        (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))).injective p
  have aux_sym_1930 : 0 < n := hn
  obtain ⟨l, hl⟩ : ∃ l : Fin d → WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)),
      l = fun i => wittAlgHomPrimeDef_5 p n (α i) (β i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin d → WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)),
      ∀ i, U i = ∏ k ∈ Finset.univ.erase i, l k := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin d → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n), ∀ i, u i = (U i).coeff 0 :=
      ⟨_, fun _ => rfl⟩
  have h_step_54226 : ∀ i, l i * U i = ∏ i, l i := by
    intro i; rw [hU i]; exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hQ' : ∀ i, Q ∈ wittSubmoduleIdealDef n (l i) (t * p ^ (n - 1)) := by
    intro i; rw [← aux_sym_6387 hn, hl]; exact hQ i
  have hgoal : ∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i) = ∏ i, l i := by rw [hl]
  rw [hgoal, aux_sym_6387 hn]
  have aux_sym_6778 : ∀ i, u i ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ wittSubmoduleIdealDef n (∏ i, l i)
      (t * p ^ (n - 1)) := by
    intro i
    have := coeff_mem_of_witt_lem_15 hn (l i) (U i) t (hQ' i)
    rwa [h_step_54226 i, ← hu i] at this
  have h_step_16059 : ∀ i k, i ≠ k → u i ^ p ^ (n - 1) * u k ^ p ^ (n - 1) ∈ wittSubmoduleIdealDef n (∏ i, l i)
      (p ^ (n - 1)) := by
    intro i k hik
    have aux_sym_9143 : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hW : U i * U k = (∏ i, l i) * ∏ m ∈ (Finset.univ.erase i).erase k, l m := by
      rw [hU i, ← Finset.mul_prod_erase _ _ aux_sym_9143, ← h_step_54226 k]
      ring
    rw [← mul_pow, hu i, hu k, ← WittVector.mul_coeff_zero, hW, WittVector.mul_coeff_zero, mul_pow]
    exact Ideal.mul_mem_right _ _
        (by simpa using coeff_mem_of_witt_lem_3 (n := n) (∏ i, l i) aux_sym_1930 (p ^ (n - 1)))
  have h_step_17229 : ∀ i, (l i).coeff 0 =
      algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) ((α i).coeff 0)
          * X ⟨((0 : Fin 2), 0), aux_sym_1930⟩ +
        algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) ((β i).coeff 0)
            * X ⟨((1 : Fin 2), 0), aux_sym_1930⟩ := by
    intro i
    rw [hl]
    simp only
        [wittAlgHomPrimeDef_5, aux_sym_3790, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.map_coeff,
      WittVector.coeff_mk]
    simp [auxDef_9200, aux_sym_1930]
  have h_step_36098 : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) = X ⟨((1 : Fin 2), 0), aux_sym_1930⟩ ^ p ^ (n - 1) := by
    simp [aux_sym_2528, aux_sym_3790, aux_sym_1930]
  have aux_sym_6395 : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ k ∈ (Finset.univ : Finset (Fin d)), i ≠ k →
      (α i).coeff 0 * (β k).coeff 0 - (α k).coeff 0 * (β i).coeff 0 ≠ 0 := by
    intro i _ k _ hik
    have hsub : ∀ x y : WittVector p (aux_sym_1256.aux_sym_7932 p), (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
        fun x y => by
      rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]
    have := hind i k hik
    rwa [hsub, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at this
  have hbasis := ideal_alg_hom_mem_of_finset_lem (S := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (fun i => (α i).coeff 0)
    (fun i => (β i).coeff 0) (X ⟨((0 : Fin 2), 0), aux_sym_1930⟩) (X ⟨((1 : Fin 2), 0), aux_sym_1930⟩) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ aux_sym_6395
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.image_univ] at hbasis
  have hgen : (fun i => ∏ k ∈ Finset.univ.erase i,
      (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) ((α k).coeff 0)
          * X ⟨((0 : Fin 2), 0), aux_sym_1930⟩ +
        algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) ((β k).coeff 0)
            * X ⟨((1 : Fin 2), 0), aux_sym_1930⟩)) = u := by
    funext i
    rw [hu i, hU i, coeff_prod_eq_of_finset_lem]
    exact Finset.prod_congr rfl fun k _ => (h_step_17229 k).symm
  rw [hgen] at hbasis
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hbasis
  have hy : aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ (d - 1) = ∑ i, r i ^ p ^ (n - 1) * u i ^ p ^
      (n - 1) := by
    rw [h_step_36098, pow_right_comm, ← hr, sum_pow_char_pow]
    simp only [smul_eq_mul, mul_pow]
  have h_step_16576 : ∀ e : Fin d → ℕ, ∑ i, e i = (n + 2) * (t + 1) →
      (∏ i, (u i ^ p ^ (n - 1)) ^ e i) * Q ∈ wittSubmoduleIdealDef n (∏ i, l i) (t * p ^ (n - 1)) := by
    intro e he
    obtain ⟨c, hc⟩ : ∃ c, c = n * (t + 1) := ⟨_, rfl⟩
    have hM : (n + 2) * (t + 1) = c + 2 * t + 2 := by rw [hc]; ring
    rw [hM] at he
    by_cases h_step_34892 : ∃ i, c ≤ e i
    · obtain ⟨i, hi⟩ := h_step_34892
      have hsplit : (u i ^ p ^ (n - 1)) ^ e i =
          (u i ^ p ^ (n - 1)) ^ (e i - c) * u i ^ (n * p ^ (n - 1) * (t + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        rw [show n * p ^ (n - 1) * (t + 1) = p ^ (n - 1) * c by rw [hc]; ring, ← mul_add,
            Nat.sub_add_cancel hi]
      have aux_sym_8919 : (∏ k, (u k ^ p ^ (n - 1)) ^ e k) * Q =
          ((u i ^ p ^ (n - 1)) ^ (e i - c) * ∏ k ∈ Finset.univ.erase i, (u k ^ p ^ (n - 1)) ^ e k) *
            (u i ^ (n * p ^ (n - 1) * (t + 1)) * Q) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (u k ^ p ^ (n - 1)) ^ e k)
            (Finset.mem_univ i)]
        rw [hsplit]
        ring
      rw [aux_sym_8919]
      exact Ideal.mul_mem_left _ _ (aux_sym_6778 i)
    · push_neg at h_step_34892
      refine Ideal.mul_mem_right _ _ (sum_prod_le_of_witt_lem (∏ i, l i) (p ^ (n - 1))
        (fun i => u i ^ p ^ (n - 1)) h_step_16059 t e (by omega) fun i => ?_)
      have := h_step_34892 i
      omega
  rw [mul_assoc (d - 1), pow_mul, hy]
  refine Submodule.span_induction (p := fun z _ => z * Q ∈ wittSubmoduleIdealDef n (∏ i, l i) (t * p ^ (n - 1)))
      ?_ ?_ ?_ ?_
    (ideal_sum_eq_lem_2 (fun i => r i ^ p ^ (n - 1) * u i ^ p ^ (n - 1)) ((n + 2) * (t + 1)))
  · rintro _ ⟨e, he, rfl⟩
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (h_step_16576 e he)
  · simp
  · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro a x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a h

end aux_sym_4781.AuxNs6450
