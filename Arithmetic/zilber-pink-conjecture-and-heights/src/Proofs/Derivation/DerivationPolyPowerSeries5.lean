import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Filter PowerSeries Nat
variable {A A' ι ι' : Type} [CommRing A] [CommRing A'] {m : ℕ}

def aux_sym_10453 (J : ℕ → Ideal A) (a : ι → A) (c : A) : Prop := ∀ k, ∀ᶠ s in atTop, c - ∑ i ∈ s, a i ∈ J k
def AuxNs796 (J : ℕ → Ideal A) (a : ι → A) : Prop := ∀ k, ∀ᶠ i in cofinite, a i ∈ J k
section
variable {J : ℕ → Ideal A} {J' : ℕ → Ideal A'} {a b : ι → A} {c e : A}
theorem aux_sym_10453.add (h : aux_sym_10453 J a c) (h' : aux_sym_10453 J b e) : aux_sym_10453 J (fun i => a i + b i) (c + e) := fun k =>
  ((h k).and (h' k)).mono fun s t => by rw [Finset.sum_add_distrib, add_sub_add_comm]; exact add_mem t.1 t.2
theorem aux_sym_10453.map (h : aux_sym_10453 J a c) (f : A →+ A') (hf : ∀ k, ∀ z ∈ J k, f z ∈ J' k) : aux_sym_10453 J' (fun i => f (a i)) (f c) := fun k =>
  (h k).mono fun s t => by rw [← map_sum, ← map_sub]; exact hf k _ t
theorem aux_sym_10453.mul (h : aux_sym_10453 J a c) (r : A) : aux_sym_10453 J (fun i => r * a i) (r * c) :=
  h.map (.mulLeft r) fun k _ => (J k).mul_mem_left r
theorem aux_sym_10453.aux_sym_39 {s : Finset ι'} {a : ι' → ι → A} {c : ι' → A} (h : ∀ j, aux_sym_10453 J (a j) (c j)) :
    aux_sym_10453 J (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, c j) := fun k => ((eventually_all_finset s).2 fun j _ => h j k).mono fun t u => by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; exact sum_mem u
theorem aux_sym_10453.aux_sym_208 (h : aux_sym_10453 J a c) {I : Ideal A} {k : ℕ} (l : J k ≤ I) {s : Finset ι} (hs : ∀ i ∉ s, a i ∈ I) :
    c - ∑ i ∈ s, a i ∈ I := by
  classical
  obtain ⟨t, h1, h2⟩ := ((h k).and (eventually_ge_atTop s)).exists
  rw [← Finset.sum_sdiff h2, ← sub_sub, sub_right_comm] at h1
  exact (I.sub_mem_iff_left (sum_mem fun i n => hs i (Finset.mem_sdiff.1 n).2)).1 (l h1)
theorem aux_sym_10453.inj {g : ι' → ι} (hg : Function.Injective g) (z : ∀ i ∉ Set.range g, a i = 0) (h : aux_sym_10453 J (fun i => a (g i)) c) :
    aux_sym_10453 J a c := fun k => by
  have := (eventually_map (P := fun z => c - z ∈ J k) (m := fun s => ∑ i ∈ s, a (g i))).2 (h k)
  rwa [hg.map_atTop_finset_sum_eq z] at this
theorem sum_mem_of_finset_lem_17 (s : Finset ι) (z : ∀ i ∉ s, a i = 0) : aux_sym_10453 J a (∑ i ∈ s, a i) := fun k => (eventually_ge_atTop s).mono
  fun t l => by rw [Finset.sum_subset l fun i _ => z i, sub_self]; exact zero_mem _
theorem AuxNs796.mul (h : AuxNs796 J a) (b : ι → A) : AuxNs796 J fun i => a i * b i := fun k => (h k).mono fun _ => (J k).mul_mem_right _
theorem eq_zero_of_ideal_lem_4 {I : Ideal A} [IsHausdorff I A] (h : ∀ k, c ∈ I ^ k) : c = 0 :=
  IsHausdorff.haus ‹_› c fun k => SModEq.zero.2 (by simpa using h k)
theorem exists_of_ideal_lem_7 {I : Ideal A} [IsPrecomplete I A] (h : AuxNs796 (I ^ ·) a) : ∃ c, aux_sym_10453 (I ^ ·) a c := by
  classical
  have k : ∀ k t, Set.Finite.toFinset (h k) ≤ t → ∑ i ∈ t, a i - ∑ i ∈ Set.Finite.toFinset (h k), a i ∈ I ^ k := fun k t l => by
    rw [← Finset.sum_sdiff l, add_sub_cancel_right]
    exact sum_mem fun i n => not_not.1 (mt (Set.Finite.mem_toFinset (h k)).2 (Finset.mem_sdiff.1 n).2)
  obtain ⟨c, hc⟩ := IsPrecomplete.prec ‹_› (f := fun k => ∑ i ∈ Set.Finite.toFinset (h k), a i) fun l =>
    (SModEq.sub_mem.2 (by
      rw [smul_eq_mul, Ideal.mul_top]
      exact k _ _ (Set.Finite.toFinset_mono fun i n e => n (Ideal.pow_le_pow_right l e)))).symm
  refine ⟨c, fun n => (eventually_ge_atTop (Set.Finite.toFinset (h n))).mono fun t l => ?_⟩
  have := SModEq.sub_mem.1 (hc n).symm
  rw [smul_eq_mul, Ideal.mul_top] at this
  simpa only [sub_sub_sub_cancel_right] using sub_mem this (k n t l)
end
abbrev aux_sym_10287 (A : Type) [CommRing A] := Derivation ℤ A A
def aux_decl_71 (f : A →+ A) (h : ∀ a b, f (a * b) = a * f b + b * f a) : aux_sym_10287 A := Derivation.mk' f.toIntLinearMap h
theorem sum_prod_eq_of_finset_lem_7 [DecidableEq ι] (δ : aux_sym_10287 A) (s : Finset ι) (f : ι → A) :
    δ (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * δ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, δ.leibniz, ih, Finset.erase_insert h, add_comm, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j n => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem n h).symm, Finset.prod_insert (mt Finset.mem_of_mem_erase h), mul_assoc]
    rfl

structure aux_sym_8188 (A : Type) [CommRing A] where
  J : ℕ → Ideal A
  haus : ∀ a, (∀ k, a ∈ J k) → a = 0
  aux_sym_7045 : ∀ (ι : Type) (a : ι → A), AuxNs796 J a → ∃ c, aux_sym_10453 J a c
  aux_sym_6746 : ∀ (n : ℕ) (a : A), a * (n + 1) = 0 → a = 0
  π : A
  reg : ∀ a, π * a = 0 → a = 0
  q : ℕ → A
  hq : ∀ j, (j + 1)! • q j = π ^ j
  aux_sym_9136 : AuxNs796 J q
namespace aux_sym_8188
variable (F : aux_sym_8188 A) {F' : aux_sym_8188 A'} {a b : ι → A} {c e : A}
theorem aux_lem_361 (h : aux_sym_10453 F.J a c) (h' : aux_sym_10453 F.J a e) : c = e := sub_eq_zero.1 (F.haus _ fun k =>
  ((h k).and (h' k)).exists.elim fun s t => by simpa using sub_mem t.1 t.2)
include F in
theorem aux_lem_7641 {n : ℕ} (h : n ≠ 0) (t : n • c = n • e) : c = e := by
  obtain ⟨n, rfl⟩ := exists_eq_succ_of_ne_zero h
  exact sub_eq_zero.1 (F.aux_sym_6746 n _ (by rw [← cast_succ, mul_comm, ← nsmul_eq_mul, smul_sub, t, sub_self]))
theorem aux_sym_148 {r : A} (g : ∀ a, r * a = 0 → a = 0) (d : ∀ i, r ∣ a i) (n : ∀ k, ∀ᶠ i in cofinite, ∃ z ∈ F.J k, a i = r * z) :
    ∃ b, AuxNs796 F.J b ∧ ∀ i, a i = r * b i := by
  choose b hb using d
  exact ⟨b, fun k => (n k).mono fun i ⟨z, l, t⟩ => sub_eq_zero.1 (g (z - b i) (by rw [mul_sub, ← t, ← hb, sub_self])) ▸ l, hb⟩
def aux_decl_36 : ℕ → A
  | 0 => 1
  | n + 1 => F.π * F.q n
theorem aux_sym_4142 : ∀ n, n ! • F.aux_decl_36 n = F.π ^ n
  | 0 => by simp [aux_decl_36]
  | n + 1 => by rw [aux_decl_36, ← mul_smul_comm, F.hq, _root_.pow_succ']
def co (I : Fin m → ℕ) : A := ∏ i, F.aux_decl_36 (I i)
theorem aux_sym_8282 (I : Fin m → ℕ) : (∏ i, (I i)!) • F.co I = F.π ^ ∑ i, I i := by
  rw [co, ← Finset.prod_smul, ← Finset.prod_pow_eq_pow_sum]; simp only [aux_sym_4142]
theorem aux_sym_7269 {P : ℕ → Prop} (h : ∀ᶠ n in cofinite, P n) : ∀ᶠ I : Fin m → ℕ in cofinite, ∃ i, P (I i) :=
  (Set.Finite.pi' fun _ : Fin m => h).subset fun _ n i e => n ⟨i, e⟩
theorem eventually_ne_zero_lem_10 (k : ℕ) : ∀ᶠ I : Fin m → ℕ in cofinite, I ≠ 0 ∧ ∃ z ∈ F.J k, F.co I = F.π * z := by
  have := F.aux_sym_9136 k
  rw [cofinite_eq_atTop] at this
  obtain ⟨N, h⟩ := eventually_atTop.1 this
  refine (aux_sym_7269 (cofinite_eq_atTop ▸ eventually_gt_atTop N)).mono fun I ⟨i, l⟩ => ⟨fun e => by simp [e] at l, ?_⟩
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_lt l
  exact ⟨_, Ideal.mul_mem_right _ _ (h (N + n) le_self_add), by
    rw [co, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, aux_decl_36, mul_assoc]⟩
theorem aux_lem_20508 : AuxNs796 F.J (F.co (m := m)) := fun k => (F.eventually_ne_zero_lem_10 k).mono fun _ ⟨_, _, l, e⟩ => e ▸ Ideal.mul_mem_left _ _ l
theorem aux_sym_6847 : F.co (0 : Fin m → ℕ) = 1 := Finset.prod_eq_one fun _ _ => rfl
theorem aux_sym_7793 : ∃ ρ : (Fin m → ℕ) → A, AuxNs796 F.J ρ ∧ ∀ I, (if I = 0 then 0 else F.co I) = F.π * ρ I :=
  F.aux_sym_148 F.reg (fun I => by
    split_ifs with h
    · exact dvd_zero _
    obtain ⟨i, l⟩ := Function.ne_iff.1 h
    obtain ⟨n, e⟩ := exists_eq_succ_of_ne_zero l
    exact Dvd.dvd.trans ⟨_, congrArg F.aux_decl_36 e⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    fun k => (F.eventually_ne_zero_lem_10 k).mono fun I h => by rw [if_neg h.1]; exact h.2
def aux_sym_1403 (u : Fin m → A) (I : Fin m → ℕ) : A := ∏ i, u i ^ I i
theorem aux_eq_zero_lem_1742 {I : Fin m → ℕ} (h : I ≠ 0) : aux_sym_1403 (0 : Fin m → A) I = 0 :=
  (Function.ne_iff.1 h).elim fun i l => Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow l)
section
variable {ρ : (Fin m → ℕ) → A} (h : AuxNs796 F.J ρ) (u : Fin m → A) (a : (Fin m → ℕ) → A)
def AuxNs78 : A := (F.aux_sym_7045 _ _ (h.mul fun I => aux_sym_1403 u I * a I)).choose
theorem aux_lem_25945 : aux_sym_10453 F.J (fun I => ρ I * (aux_sym_1403 u I * a I)) (F.AuxNs78 h u a) := (F.aux_sym_7045 _ _ (h.mul fun I => aux_sym_1403 u I * a I)).choose_spec
def S : ((Fin m → ℕ) → A) →ₗ[A] A where
  toFun := F.AuxNs78 F.aux_lem_20508 u
  map_add' a b := F.aux_lem_361 (F.aux_lem_25945 _ u _) (by simpa only [Pi.add_apply, mul_add] using (F.aux_lem_25945 _ u a).add (F.aux_lem_25945 _ u b))
  map_smul' r a := F.aux_lem_361 (F.aux_lem_25945 _ u _) (by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, RingHom.id_apply] using (F.aux_lem_25945 _ u a).mul r)
theorem aux_sym_5784 : aux_sym_10453 F.J (fun I => F.co I * (aux_sym_1403 u I * a I)) (F.S u a) := F.aux_lem_25945 F.aux_lem_20508 u a
theorem aux_eq_lem_10837 : F.AuxNs78 h 0 a = ρ 0 * a 0 := (F.aux_lem_361 (F.aux_lem_25945 h 0 a) (sum_mem_of_finset_lem_17 {0} fun I n => by
  rw [aux_eq_zero_lem_1742 (Finset.notMem_singleton.1 n), zero_mul, mul_zero])).trans (by simp [aux_sym_1403])
theorem aux_eq_lem_238 : F.S 0 a = a 0 := (F.aux_eq_lem_10837 F.aux_lem_20508 a).trans (by rw [aux_sym_6847, one_mul])
theorem aux_eq_lem_14029 (e : ∀ I, (if I = 0 then 0 else F.co I) = F.π * ρ I) : F.S u a = a 0 + F.π * F.AuxNs78 h u a := by
  refine F.aux_lem_361 (F.aux_sym_5784 u a) ?_
  convert (sum_mem_of_finset_lem_17 (a := fun I => if I = 0 then a 0 else 0) {0} fun I n => if_neg (Finset.notMem_singleton.1 n)).add
    ((F.aux_lem_25945 h u a).mul F.π) using 2 with I
  · rw [← mul_assoc F.π, ← e]
    split_ifs with t
    · simp [t, aux_sym_6847, aux_sym_1403]
    · rw [zero_add]
  · simp
theorem sum_eq_lem_906 (δ : aux_sym_10287 A) (d : δ F.π = 0) (l : ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k) :
    δ (F.S u a) = F.S u (fun I => δ (a I)) + ∑ j, F.π * δ (u j) * F.S u fun I => a (I + Pi.single j 1) := by
  have z : ∀ I : Fin m → ℕ, δ (F.co I) = 0 := fun I => F.aux_lem_7641 (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero (I i)) (by
    rw [← map_nsmul, aux_sym_8282, δ.leibniz_pow, d, smul_zero, smul_zero, smul_zero])
  refine F.aux_lem_361 ((F.aux_sym_5784 u a).map δ.toLinearMap.toAddMonoidHom l) ?_
  convert (F.aux_sym_5784 u fun I => δ (a I)).add (aux_sym_10453.aux_sym_39 (a := fun j I => F.co I * ((∏ i ∈ Finset.univ.erase j, u i ^ I i) *
    (I j • u j ^ (I j - 1) • δ (u j)) * a I)) fun j => aux_sym_10453.inj (add_left_injective (Pi.single j 1)) (fun I n => ?_) ?_)
    using 2 with I
  · change δ _ = _
    simp only [δ.leibniz, z, aux_sym_1403, sum_prod_eq_of_finset_lem_7, δ.leibniz_pow, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · rw [show I j = 0 from by_contra fun t => n ⟨I - Pi.single j 1, funext fun i => by
      by_cases r : i = j <;> simp [r]; omega⟩, zero_smul, mul_zero, zero_mul, mul_zero]
  convert (F.aux_sym_5784 u fun I => a (I + Pi.single j 1)).mul (F.π * δ (u j)) using 2 with I
  have p : ∀ f : Fin m → ℕ → A, ∏ i ∈ Finset.univ.erase j, f i ((I + Pi.single j 1 : Fin m → ℕ) i) =
      ∏ i ∈ Finset.univ.erase j, f i (I i) := fun f => Finset.prod_congr rfl fun i n => by simp [Finset.ne_of_mem_erase n]
  have r : (I j + 1) • F.aux_decl_36 (I j + 1) = F.π * F.aux_decl_36 (I j) := F.aux_lem_7641 (factorial_ne_zero (I j)) (by
    rw [smul_smul, mul_comm, ← factorial_succ, aux_sym_4142, ← mul_smul_comm, aux_sym_4142, _root_.pow_succ'])
  rw [co, co, aux_sym_1403, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), p fun _ => F.aux_decl_36, p fun i => (u i ^ ·)]
  simp only [Pi.add_apply, Pi.single_eq_same, add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul] at r ⊢
  linear_combination (∏ i ∈ Finset.univ.erase j, F.aux_decl_36 (I i)) * (∏ i ∈ Finset.univ.erase j, u i ^ I i) * u j ^ I j *
    δ (u j) * a (I + Pi.single j 1) * r
end
variable (F') in
structure aux_sym_995 (Γ : Subring (A × A')) : Prop where
  cl : ∀ z : A × A', (∀ k, ∃ w ∈ Γ, z.1 - w.1 ∈ F.J k ∧ z.2 - w.2 ∈ F'.J k) → z ∈ Γ
  dp : ∀ n, (F.aux_decl_36 n, F'.aux_decl_36 n) ∈ Γ
variable {F} {Γ : Subring (A × A')} {u : Fin m → A} {u' : Fin m → A'} {a : (Fin m → ℕ) → A} {a' : (Fin m → ℕ) → A'}
theorem aux_sym_995.AuxNs78 (l : F.aux_sym_995 F' Γ) {ρ ρ'} (h : AuxNs796 F.J ρ) (h' : AuxNs796 F'.J ρ') (r : ∀ I, (ρ I, ρ' I) ∈ Γ) (hu : ∀ i, (u i, u' i) ∈ Γ)
    (ha : ∀ I, (a I, a' I) ∈ Γ) : (F.AuxNs78 h u a, F'.AuxNs78 h' u' a') ∈ Γ := l.cl _ fun k =>
  ((F.aux_lem_25945 h u a k).and (F'.aux_lem_25945 h' u' a' k)).exists.elim fun s t => ⟨(∑ I ∈ s, _, ∑ I ∈ s, _), by
    rw [prod_mk_sum]
    refine sum_mem fun I _ => mul_mem (r I) (mul_mem (?_ : (aux_sym_1403 u I, aux_sym_1403 u' I) ∈ Γ) (ha I))
    rw [aux_sym_1403, aux_sym_1403, prod_mk_prod]; exact prod_mem fun i _ => pow_mem (hu i) _, t⟩
theorem aux_sym_995.S (l : F.aux_sym_995 F' Γ) (hu : ∀ i, (u i, u' i) ∈ Γ) (ha : ∀ I, (a I, a' I) ∈ Γ) : (F.S u a, F'.S u' a') ∈ Γ :=
  l.AuxNs78 F.aux_lem_20508 F'.aux_lem_20508 (fun I => by rw [co, co, prod_mk_prod]; exact prod_mem fun i _ => l.dp _) hu ha
def aux_sym_8744 (f : A →+* A') : Subring (A × A') := (f.comp (.fst _ _)).eqLocus (.snd _ _)
theorem of_ring_hom_lem_167 (f : A →+* A') (l : ∀ k, ∀ z ∈ F.J k, f z ∈ F'.J k) (e : f F.π = F'.π) : F.aux_sym_995 F' (aux_sym_8744 f) :=
  ⟨fun z h => sub_eq_zero.1 (F'.haus _ fun k => (h k).elim fun w t => by
    have := sub_mem (l k _ t.2.1) t.2.2
    rwa [map_sub, show f w.1 = w.2 from t.1, sub_sub_sub_cancel_right] at this), fun n =>
    F'.aux_lem_7641 (factorial_ne_zero n) (show _ • f (F.aux_decl_36 n) = _ • F'.aux_decl_36 n by rw [← map_nsmul, aux_sym_4142, aux_sym_4142, map_pow, e])⟩

theorem power_series_ideal_iff_lem {I : Ideal A} {f : A⟦X⟧} : f ∈ RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I)) ↔ ∀ n, coeff n f ∈ I := by
  simp only [RingHom.mem_ker, PowerSeries.ext_iff, coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
theorem power_series_ideal_lem {b : ι → A} (h : AuxNs796 F.J b) :
    AuxNs796 (fun k => RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (F.J k)))) fun i => C (b i) := fun k => (h k).mono fun i t => by
  rw [RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 t, map_zero]
variable (F)
def aux_sym_6886 : aux_sym_8188 A⟦X⟧ where
  J k := RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (F.J k)))
  haus _ h := PowerSeries.ext fun n => F.haus _ fun k => power_series_ideal_iff_lem.1 (h k) n
  aux_sym_7045 ι a h := by
    choose c hc using fun n => F.aux_sym_7045 ι (fun i => coeff n (a i)) fun k => (h k).mono fun i t => power_series_ideal_iff_lem.1 t n
    refine ⟨PowerSeries.mk c, fun k => (eventually_ge_atTop (Set.Finite.toFinset (h k))).mono fun s l => power_series_ideal_iff_lem.2 fun n => ?_⟩
    rw [map_sub, map_sum, coeff_mk]
    exact (hc n).aux_sym_208 le_rfl fun i t => power_series_ideal_iff_lem.1 (not_not.1 (mt (Set.Finite.mem_toFinset (h k)).2 (mt (@l i) t))) n
  aux_sym_6746 n a h := PowerSeries.ext fun j => F.aux_sym_6746 n _ (by
    rw [← cast_succ, ← coeff_mul_C, map_natCast, cast_succ, h, map_zero])
  π := C F.π
  reg a h := PowerSeries.ext fun j => F.reg _ (by rw [← coeff_C_mul, h, map_zero])
  q n := C (F.q n)
  hq n := by rw [← map_nsmul, F.hq, map_pow]
  aux_sym_9136 := power_series_ideal_lem F.aux_sym_9136
def aux_decl_278 : aux_sym_10287 A⟦X⟧ := aux_decl_71 (derivative (R := A)).toLinearMap.toAddMonoidHom derivative.leibniz
theorem aux_lem_11118 (a : A) : aux_decl_278 (C a) = 0 := derivative_C
theorem power_series_eq_lem_14 : aux_decl_278 (X : A⟦X⟧) = 1 := derivative_X
theorem aux_mem_lem_1677 (k : ℕ) : ∀ z ∈ F.aux_sym_6886.J k, aux_decl_278 z ∈ F.aux_sym_6886.J k := fun z h => power_series_ideal_iff_lem.2 fun n =>
  (congrArg (· ∈ F.J k) (coeff_derivative z n)).mpr (Ideal.mul_mem_right _ _ (power_series_ideal_iff_lem.1 h _))
theorem aux_sym_2967 : F.aux_sym_6886.aux_sym_995 F (aux_sym_8744 constantCoeff) := of_ring_hom_lem_167 _ (fun _ _ h => by simpa using power_series_ideal_iff_lem.1 h 0) (constantCoeff_C _)
def ev : Subring (A⟦X⟧ × A) := ⨅ k, (Polynomial.coeToPowerSeries.ringHom.prod (Polynomial.evalRingHom 1)).range.comap
  ((PowerSeries.map (Ideal.Quotient.mk (F.J k))).prodMap (Ideal.Quotient.mk _))
theorem aux_lem_6943 (a : A) : (C a, a) ∈ F.ev := Subring.mem_iInf.2 fun k => ⟨.C (Ideal.Quotient.mk _ a), by simp⟩
theorem aux_lem_23598 : (X, 1) ∈ F.ev := Subring.mem_iInf.2 fun k => ⟨.X, by simp⟩
theorem aux_sym_7200 : F.aux_sym_6886.aux_sym_995 F F.ev := ⟨fun z h => Subring.mem_iInf.2 fun k => (h k).elim fun w t =>
    (Subring.mem_iInf.1 t.1 k).imp fun _ e => e.trans (Prod.ext ((RingHom.sub_mem_ker_iff _).1 t.2.1).symm
      (Ideal.Quotient.eq.2 t.2.2).symm), fun n => by
  cases n with
  | zero => exact one_mem _
  | succ n => exact mul_mem (F.aux_lem_6943 _) (F.aux_lem_6943 _)⟩
theorem aux_sym_8264 (h : (0, c) ∈ F.ev) : c = 0 := F.haus _ fun k => (Subring.mem_iInf.1 h k).elim fun P e => by
  obtain rfl : P = 0 := by simpa using congrArg Prod.fst e
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using (congrArg Prod.snd e).symm)
include F in
theorem aux_sym_256 {g : ι → A⟦X⟧} (h0 : ∀ i, constantCoeff (g i) = 0) (h : ∀ I : Ideal A⟦X⟧, (∀ i, g i ∈ I) → ∀ i, aux_decl_278 (g i) ∈ I)
    (i : ι) : g i = 0 := by
  have : ∀ n i, X ^ n ∣ g i := fun n => by
    induction n with
    | zero => exact fun _ => one_dvd _
    | succ n ih =>
      refine fun i => X_pow_dvd_iff.2 fun j l => ?_
      cases j with
      | zero => simpa using h0 i
      | succ j => exact F.aux_sym_6746 j _ ((coeff_derivative _ j).symm.trans (X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
          (h _ (fun i => Ideal.mem_span_singleton.2 (ih i)) i)) j (by omega)))
  exact PowerSeries.ext fun n => X_pow_dvd_iff.1 (this _ i) n n.lt_succ_self
end aux_sym_8188

end aux_sym_6671.aux_sym_6522
