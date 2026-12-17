import Proofs.WittVector.WittMvpolyMatrix66
import Foundations.WittVector.WittMvpolyPoly2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def aux_sym_7156 (f : ι → ℤ) (v : aux_sym_384 dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem finsupp_eq_lem_149 (f : ι → ℤ) (a : aux_sym_87 dep) :
    Finsupp.weight (aux_sym_7156 p (-f)) a = -Finsupp.weight (aux_sym_7156 p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, aux_sym_7156, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem finsupp_sum_eq_of_finset_lem_3 [DecidableEq ι] (T : Finset ι) (a : aux_sym_87 dep) :
    Finsupp.weight (aux_sym_7156 p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (aux_sym_8248 p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_8248]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [aux_sym_8248, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [aux_sym_8248, aux_sym_7156, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem finsupp_eq_of_prime_lem_3 [Fact p.Prime] {n : ℕ} (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (aux_sym_7156 p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [aux_lem_25787, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [aux_sym_377, Finsupp.weight_single, Pi.one_apply, one_mul, aux_sym_3308, aux_sym_7156, nsmul_eq_mul]
    push_cast
    ring

private theorem eq_zero_of_prime_finsupp_lem [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : aux_sym_87
    dep}
    (ha : Finsupp.weight (aux_sym_7156 p f) a ≤ 0) {v : aux_sym_384 dep} (aux_sym_6589 : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 aux_sym_6589)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (aux_sym_7156 p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • aux_sym_7156 p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) aux_sym_6589
    simpa [nsmul_eq_mul, aux_sym_7156] using this
  by_contra aux_sym_8036
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm aux_sym_8036)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem of_prime_lem_71 [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 (dep := dep) p f)) (f l) m (aux_sym_3790 p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (aux_sym_3790 p dep K l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 dep) := dite_eq_left hj
    rw [h]
    exact aux_sym_6310.aux_mem_lem_2527 (R := K) (aux_sym_7156 p f) _
  · have h0 : (aux_sym_3790 p dep K l).coeff j = 0 := by simp [aux_sym_3790, hj]
    rw [h0]
    exact zero_mem _

private theorem witt_ring_hom_of_prime_lem [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 (dep := dep) p f)) 0 m (WittVector.map (C : K →+* AuxStruct4 K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

private theorem finsupp_eq_of_witt_prime_lem [Fact p.Prime] {x : WittVector p (AuxStruct4 K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 p f)) γ m x)
    {γ' : ℤ} (h₂ : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : aux_sym_87 dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (aux_sym_7156 p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (h₁ j hj) a ha
  have e₂ := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (h₂ j hj) a ha
  rw [finsupp_eq_lem_149] at e₂
  linarith

private theorem of_witt_prime_lem_2 [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : aux_sym_6310.aux_sym_3264 Φ s m y) (n : ℕ) :
    aux_sym_6310.aux_sym_3264 Φ (s * ((n - 1 : ℕ) : ℤ)) m (wittFinsetCoeffDef_3 p n y) := by
  have ht : aux_sym_6310.aux_sym_3264 Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    aux_sym_6310.aux_sym_3264.aux_sym_8355 (by simpa using hy 0 (Nat.zero_le m))
  have aux_sym_6589 : aux_sym_6310.aux_sym_3264 Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.aux_sym_191
  unfold wittFinsetCoeffDef_3
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ((ht.pow _).mul (aux_sym_6589.pow _)).aux_lem_439 ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem witt_ring_hom_of_prime_lem_4 [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 p f)) γ m
      (∑ b, WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => n) (c b) * aux_sym_3790 p (fun _ : ι => n) K (l b)) :=
  aux_sym_6310.aux_sym_3264.aux_sym_39 fun b _ =>
    ((witt_ring_hom_of_prime_lem f (c b) m).mul (of_prime_lem_71 f (l b) m)).aux_lem_439 (by
        rw [hf, zero_add])

theorem aux_lem_29250 : wittRingHomPrimeDef_5 := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v aux_sym_6589
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := witt_ring_hom_of_prime_lem_4 (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
    rw [zero_mul] at hw
    have h0 := eq_zero_of_prime_finsupp_lem hg hw aux_sym_6589
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := witt_ring_hom_of_prime_lem_4 (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := witt_ring_hom_of_prime_lem_4 (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := finsupp_eq_of_witt_prime_lem h₁ h₂ rfl le_rfl ha
    rw [finsupp_eq_of_prime_lem_3, hw]
    push_cast
    ring

private theorem of_prime_lem_139 [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 p f)) (f 0 * m + f i.succ) m (primeDef_68 p K m N i) :=
  ((of_witt_prime_lem_2 (of_prime_lem_71 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (of_prime_lem_71 f i.succ m)).aux_lem_439 (by simp)

theorem aux_lem_19931 : primeCoeffDef_4 := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (aux_sym_8248 p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := of_prime_lem_139 (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := of_prime_lem_139 (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := finsupp_eq_of_witt_prime_lem h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [finsupp_sum_eq_of_finset_lem_3, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem witt_ring_hom_of_prime_lem_3 [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_7156 p f)) (f u) m
      (aux_sym_3790 p (fun _ : ι => n) K u - aux_sym_3790 p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => n) (c k) * aux_sym_3790 p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (of_prime_lem_71 f u m).add (aux_sym_6310.aux_sym_3264.aux_sym_191 (((of_prime_lem_71 f e m).mul
    (witt_ring_hom_of_prime_lem_4 (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).aux_lem_439 (by ring)))

theorem aux_lem_13230 : wittRingHomPrimeDef_6 := by
  intro p _ K _ ι _ n N c u e y h_step_12282 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (aux_sym_8248 p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := witt_ring_hom_of_prime_lem_3 (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := witt_ring_hom_of_prime_lem_3 (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← finsupp_sum_eq_of_finset_lem_3]
    exact finsupp_eq_of_witt_prime_lem h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v aux_sym_6589 => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have h_step_33724 : u ∈ A := Finset.mem_insert_self _ _
    have h_step_39651 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := witt_ring_hom_of_prime_lem_3 (n := n) c u e y g
      (fun k => by simp only [g, if_pos h_step_33724, if_pos h_step_39651, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
    simp only [g, if_pos h_step_33724, zero_mul] at hw
    have h0 := eq_zero_of_prime_finsupp_lem hg hw aux_sym_6589
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair h_step_12282, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨h_step_12282.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end aux_sym_4781.AuxNs4098
