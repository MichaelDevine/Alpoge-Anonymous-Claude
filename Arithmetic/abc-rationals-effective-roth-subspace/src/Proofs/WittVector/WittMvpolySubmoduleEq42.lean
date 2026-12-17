import Proofs.WittVector.WittMvpolySubmoduleMem19

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem witt_of_mvpoly_alg_hom_lem {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (aux_sym_8528.wittMvpolyRingHomDef p K x P) = aux_sym_8528.wittMvpolyRingHomDef p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (aux_sym_8528.wittMvpolyRingHomDef p K x) =
      aux_sym_8528.wittMvpolyRingHomDef p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [aux_sym_8528.wittMvpolyRingHomDef, WittVector.map_coeff, hφ]
    · simp [aux_sym_8528.wittMvpolyRingHomDef]
  exact RingHom.congr_fun e P

private theorem coeff_eq_of_witt_mvpoly_lem_4 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (aux_sym_8528.wittMvpolyRingHomDef p K x P).coeff j = (aux_sym_8528.wittMvpolyRingHomDef p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (aux_sym_8528.wittMvpolyRingHomDef p K x) =
      (WittVector.truncate N).comp (aux_sym_8528.wittMvpolyRingHomDef p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [aux_sym_8528.wittMvpolyRingHomDef]) fun i => by simpa [aux_sym_8528.wittMvpolyRingHomDef] using h i
  exact AuxNs5079.witt_coeff_iff_lem_4.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def auxDef_2615 : aux_sym_3628 p ι (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n) :=
  aux_sym_3628.map (C : aux_sym_8528.auxDef_4972 K n ι →+* AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
      fun _ : ι => n) (aux_sym_3790 p (fun _ : ι => n) K)

variable (p K n ι) in
private def auxDef_9144 : aux_sym_3628 p ι (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n) :=
  auxDef_2615 p K n ι + aux_sym_3790 p (fun _ : ι => n) (aux_sym_8528.auxDef_4972 K n ι)

private theorem coeff_of_witt_mvpoly_lem_3 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    aux_sym_1175 p (fun _ : ι => n) K ((aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) P).coeff j) =
      (aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_9144 p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (auxDef_9144 p K n ι) :
      aux_sym_8528.auxDef_4972 K n ι →+* AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
          fun _ : ι => n) (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) P)).coeff j = _
  rw [witt_of_mvpoly_alg_hom_lem _ (fun a => by simp)]
  exact coeff_eq_of_witt_mvpoly_lem_4 (fun l => witt_lem_63 (auxDef_9144 p K n ι) l) P hj

private theorem witt_ring_hom_of_mvpoly_lem (P : MvPolynomial ι (WittVector p K)) :
    aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_2615 p K n ι) P =
      WittVector.map (C : aux_sym_8528.auxDef_4972 K n ι →+* AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
          fun _ : ι => n)
        (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) P) :=
  (witt_of_mvpoly_alg_hom_lem _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem of_witt_lem_59 {m : ℕ} (a : WittVector p (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
    fun _ : ι => n)) :
    aux_sym_6310.aux_sym_3264 (auxDef_434 p K n ι) 0 m a := fun _ _ => coeff_iff_lem.2 fun J => aux_mem_lem_662 <| by
  simpa using aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem aux_lem_23285 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_434 p K n ι) 1 m (aux_sym_3790 p
        (fun _ : ι => n) (aux_sym_8528.auxDef_4972 K n ι) l) := fun j hj => by
  classical
  refine coeff_iff_lem.2 fun J => ?_
  rw [AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine aux_mem_lem_662 ?_
    rw [← h, finsupp_eq_lem_179, aux_eq_lem_14565]
    simp [AuxNs5079.auxDef_156]
  · exact zero_mem _

private theorem alg_hom_mem_lem_13 (a : K) :
    algebraMap K (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n) a ∈ (submoduleDef_51 p K n ι).F 0 :=
  coeff_iff_lem_7.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, aux_eq_zero_lem_948, MvPolynomial.algebraMap_eq]; exact aux_mem_lem_2473 a (by simp)
    · exact zero_mem _

private theorem aux_lem_21851 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (auxDef_2615 p K n ι l) := fun j hj => by
  classical
  refine coeff_iff_lem_7.2 fun J => ?_
  simp only [auxDef_2615, aux_sym_3628.map, WittVector.map_coeff,
    AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, aux_eq_zero_lem_948, sub_zero]
    exact aux_mem_lem_2330 _ (le_of_eq (by rw [aux_eq_lem_14565]; simp [AuxNs5079.auxDef_156]))
  · exact zero_mem _

private theorem aux_lem_19380 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (aux_sym_3790 p
        (fun _ : ι => n) (aux_sym_8528.auxDef_4972 K n ι) l) := fun j hj => by
  classical
  refine coeff_iff_lem_7.2 fun J => ?_
  rw [AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, finsupp_eq_lem_179, aux_eq_lem_14565]
    exact aux_mem_lem_2416 (by simp [AuxNs5079.auxDef_156])
  · exact zero_mem _

private theorem of_witt_mvpoly_lem_19 {m : ℕ} {z : ι → WittVector p (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) c m (aux_sym_8528.wittMvpolyRingHomDef p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  rw [aux_sym_8528.wittMvpolyRingHomDef, eval₂Hom_monomial]
  have h1 : aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    aux_sym_6310.aux_sym_3264.aux_sym_2745 (fun w => alg_hom_mem_lem_13 w) (P.coeff a)
  have h2 := prod_of_witt_lem_2 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono aux_mono_lem_128 ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem of_witt_mvpoly_lem_17 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    aux_sym_6310.aux_sym_3264 (auxDef_434 p K n ι) 1 m
      (aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_9144 p K n ι) P - aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_2615 p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aux_sym_8528.wittMvpolyRingHomDef, eval₂Hom_C, sub_self]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_9144 p K n ι) (P * X l) -
          aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_2615 p K n ι) (P * X l) =
        aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_9144 p K n ι) P * aux_sym_3790 p
            (fun _ : ι => n) (aux_sym_8528.auxDef_4972 K n ι) l +
          (aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_9144 p K n ι) P - aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_2615 p K n
              ι) P) *
            auxDef_2615 p K n ι l := by
      simp only [map_mul, aux_sym_8528.wittMvpolyRingHomDef, eval₂Hom_X', auxDef_9144, Pi.add_apply]
      ring
    rw [e]
    exact (((of_witt_lem_59 _).mul (aux_lem_23285 hm l)).aux_lem_439 (zero_add 1)).add
      ((hP.mul (of_witt_lem_59 _)).aux_lem_439 (add_zero 1))

private theorem coeff_mem_lem_6 {r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * auxDef_8859 p n) (hh : (p : ℝ) ^ j * auxDef_8859 p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ submoduleDef_150 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (submoduleDef_52 p (fun _ : κ => n) K 1 lo ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (AuxNs5079.auxDef_156 i j hj), Submodule.mem_inf.2
      ⟨aux_mem_lem_2564 _ (by rwa [aux_eq_lem_14565]), aux_mem_lem_2330 _ (by rwa [aux_eq_lem_14565])⟩, aux_lem_23598 r _⟩
  have h := Submodule.mul_mem_mul h1
    (aux_mem_lem_2416 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem coeff_mem_lem_55 {r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι)
        fun _ : ι => n) ∈ (auxDef_9533 K r c).F ((p : ℤ) ^ j) :=
  coeff_iff_lem_11.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, aux_eq_zero_lem_948, sub_zero, sub_zero]
      exact coeff_mem_lem_6 i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) aux_le_lem_662))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem coeff_mem_of_mvpoly_lem_12 (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    aux_sym_1175 p (fun _ : ι => n) K ((aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (auxDef_9533 K
          (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_9144 p K n ι) (F i) - aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_2615 p
      K n ι) (F i)
  have hT : aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (of_witt_mvpoly_lem_19 (fun l => (aux_lem_21851 hm l).add (aux_lem_19380 hm l))
      c _ (hF i)).add (of_witt_mvpoly_lem_19 (aux_lem_21851 hm) c _ (hF i)).aux_sym_191
  have hG : aux_sym_6310.aux_sym_3264 (auxDef_9533 K
      (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    aux_mem_lem_863 (of_witt_mvpoly_lem_17 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : aux_sym_6310.aux_sym_3264 (auxDef_9533 K
      (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (aux_sym_8528.wittMvpolyRingHomDef p K (auxDef_2615 p K n ι) (F i)) := fun j' hj' => by
    rw [witt_ring_hom_of_mvpoly_lem, WittVector.map_coeff, one_mul]
    exact coeff_mem_lem_55 (Nat.cast_nonneg c) i (by omega)
  simpa [G, coeff_of_witt_mvpoly_lem_3 _ hj] using (hY.add hG) j (by omega)

private theorem sum_mem_of_mvpoly_lem (hF : ∀ i, (F i).totalDegree ≤ c) (a : aux_sym_87 fun _ : κ => n) :
    aux_sym_1175 p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (auxDef_9533 K (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact sum_prod_mem_of_finset_lem_25 _ a.support _ (fun v => a v) _ fun v _ =>
    coeff_mem_of_mvpoly_lem_12 F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem aux_lem_28964 (a : aux_sym_87 fun _ : κ => n) :
    aux_sym_377 p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * auxDef_8859 p n := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aux_eq_lem_14565]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem mem_of_mvpoly_lem_11 [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : aux_sym_87 fun _ : ι => n) (a : aux_sym_87 fun _ : κ => n) (aux_sym_7163 : t ≤ aux_sym_377 p 1 a)
    (hak : aux_sym_377 p 1 a ≤ k) {B : aux_sym_8528.auxDef_4972 K n ι} (hB : B ∈ submoduleDef_45 p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      submoduleDef_150 K (fun i => aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) (t - aux_sym_377 p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [aux_lem_3213]
  refine sum_mem fun x hx => ?_
  have hx' : aux_sym_377 p 1 x.1 + aux_sym_377 p 1 x.2 = aux_sym_377 p 1 I := by
    rw [← aux_eq_lem_12342, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeff_iff_lem_11.1 (sum_mem_of_mvpoly_lem F c hF a) x.1
  rw [← aux_lem_28964] at h1
  have h3 := aux_mem_lem_1012 h1 (aux_mem_lem_2196 x.2 hB)
  have hx1 : 0 ≤ aux_sym_377 p 1 x.1 := aux_le_lem_931 (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ aux_sym_377 p 1 x.2 := aux_le_lem_931 (ω := 1) (fun _ => zero_le_one) _
  have h_step_54076 : (c : ℝ) * aux_sym_377 p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact aux_le_lem_7605 (by linarith) hak (by linarith) h3

end expansion

theorem aux_lem_25882 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    aux_sym_8528.wittMvpolyDef_5 p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (mem_of_mvpoly_lem_11 F c hF k t b I a
      (aux_iff_lem_1923.1 (Submodule.mem_inf.1 hQ).1 a ha) (aux_sym_6919.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end aux_sym_4781.AuxNs5543
