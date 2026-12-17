import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.WittVector.WittMvpolyPolyMono
import Proofs.WittVector.WittMvpolySubmoduleEq53

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs2726
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section AuxNs1889
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem eq_of_ring_hom_lem_290 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (aux_sym_416 c x) = aux_sym_416 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [aux_sym_416]
  · intro i; cases i <;> simp [aux_sym_416]

theorem of_mvpoly_lem_168 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (aux_sym_416 c x f) = aux_sym_416 (φ ∘ c) (φ ∘ x) f := by
  rw [← eq_of_ring_hom_lem_290]; rfl

theorem eq_of_mvpoly_poly_lem_26 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (mvpolyPolyEvalDef_8 c x Θ a) = mvpolyPolyEvalDef_8 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [mvpolyPolyEvalDef_8, Polynomial.hom_eval₂, eq_of_ring_hom_lem_290]

theorem of_mvpoly_ideal_lem_41 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : mvpolyIdealAevalDef_2 I c) : mvpolyIdealAevalDef_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem of_ring_hom_lem_58 {Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : AuxNs6637.auxDef_4822 𝓜 c T Θ v) :
    AuxNs6637.auxDef_4822 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← of_mvpoly_lem_168]; exact h1.map φ, by rw [← eq_of_mvpoly_poly_lem_26, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← of_mvpoly_lem_168, ← eq_of_mvpoly_poly_lem_26, ← map_mul, h3 f]

theorem mvpoly_eval_mem_lem_2 {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (aux_sym_1264 : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have aux_sym_3753 : (1 : R) ∈ V 0 := by simpa using hint 1
  have aux_sym_5406 : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using aux_sym_3753
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have aux_sym_8200 : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using aux_sym_3753
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (aux_sym_5406 _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine aux_sym_1264 _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (aux_sym_8200 d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end AuxNs1889

section AuxNs4866
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem of_witt_lem_48 {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : aux_sym_5760.AuxNs4910 p K n y c w) (hc : c ≤ c') : aux_sym_5760.AuxNs4910 p K n y c' w :=
        by
  intro j hj
  refine aux_sym_5760.aux_lem_8859 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem of_witt_mvpoly_lem_15 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, aux_sym_5760.AuxNs4910 p K n y 1 (c i))
    (hx : ∀ i, aux_sym_5760.AuxNs4910 p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : aux_sym_5760.AuxNs4910 p K n y d (aux_sym_416 c x f) := by
  obtain ⟨-, -, -, -, hint, h_step_1758, h_step_33933, -⟩ := aux_sym_5760.aux_lem_4830 p K n η S y
  have h := mvpoly_eval_mem_lem_2 (fun e : ℕ => {w | aux_sym_5760.AuxNs4910 p K n y e w})
    (fun a b hab w hw => of_witt_lem_48 hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (h_step_1758 e a b ha hb).1) (fun e e' a b ha hb => h_step_33933 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact of_witt_lem_48 h hf

theorem sum_mem_of_witt_finset_lem_3 (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, aux_sym_5760.AuxNs4910 p K n y c (f i)) : aux_sym_5760.AuxNs4910 p K n y c (∑ i ∈
        t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, h_step_1758, -⟩ := aux_sym_5760.aux_lem_4830 p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using of_witt_lem_48 (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h_step_1758 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem of_witt_mvpoly_lem_12 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, aux_sym_5760.AuxNs4910 p K n y 1 (c i))
    (hx : ∀ i, aux_sym_5760.AuxNs4910 p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g
        : ℕ}
    (ha : AuxNs4315 g a) {Θ : WittVector p S} {e : ℕ} (hΘ : aux_sym_5760.AuxNs4910 p K n y e Θ) :
    aux_sym_5760.AuxNs4910 p K n y ((g + g * e : ℕ) : ℝ) (mvpolyPolyEvalDef_8 c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, h_step_33933, -⟩ := aux_sym_5760.aux_lem_4830 p K n η S y
  have aux_sym_5406 : ∀ k : ℕ, aux_sym_5760.AuxNs4910 p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := h_step_33933 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : mvpolyPolyEvalDef_8 c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      aux_sym_416 c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine sum_mem_of_witt_finset_lem_3 y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := h_step_33933 _ _ _ _ (of_witt_mvpoly_lem_15 y c x hc hx _ (ha.2 k).1) (aux_sym_5406 k)
  refine of_witt_lem_48 h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem witt_coeff_lem_3 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : aux_sym_5760.AuxNs4910 p K n y c w) : aux_sym_5760.AuxNs4910 p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem witt_alg_hom_lem_5 (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    aux_sym_5760.AuxNs4910 p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine aux_sym_5760.aux_lem_8859 p K n y ?_ (aux_sym_5760.alg_hom_mem_lem_21 p n y _)
  positivity

end AuxNs4866

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def aux_decl_201 (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : aux_sym_3628 p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → AuxStruct4 K (fun _ : Fin s => n), (∀ j, A j ∈ submoduleDef_45 p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : aux_sym_3628 p (Fin s) S} {θ : S} {N : ℕ}

theorem aux_mem_lem_2473 [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 r := by
  classical
  refine aux_sym_6919.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [aux_sym_377] using hr
  · exact absurd rfl hd

theorem aux_lem_7892 [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ aux_decl_201 K n T θ N r) :
    z ∈ aux_decl_201 K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 (hA j) d hd).trans h, rfl⟩

theorem aux_mem_lem_413 (r : ℝ) : (0 : S) ∈ aux_decl_201 K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem aux_mem_lem_1724 {r : ℝ} {z z' : S} (hz : z ∈ aux_decl_201 K n T θ N r)
    (hz' : z' ∈ aux_decl_201 K n T θ N r) :
    z + z' ∈ aux_decl_201 K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem aux_mem_lem_1409 {r : ℝ} (k : K) {z : S} (hz : z ∈ aux_decl_201 K n T θ N r) :
    k • z ∈ aux_decl_201 K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem sum_mem_of_finset_lem_47 {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ aux_decl_201 K n T θ N r) :
    ∑ i ∈ t, f i ∈ aux_decl_201 K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_mem_lem_413 r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact aux_mem_lem_1724 (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mem_of_prime_lem_69 [Fact p.Prime] {r d : ℝ} {Q : AuxStruct4 K (fun _ : Fin s => n)}
    (hQ : Q ∈ submoduleDef_45 p _ K 1 d) {z : S}
    (hz : z ∈ aux_decl_201 K n T θ N r) :
    ev K _ T Q * z ∈ aux_decl_201 K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => aux_sym_3570 hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem mem_of_prime_lem_44 [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ aux_decl_201 K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using aux_mem_lem_2473 (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem mem_of_prime_sum_lem [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → AuxStruct4 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ submoduleDef_45 p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ aux_decl_201 K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact aux_lem_7892 (by positivity) (mem_of_prime_lem_44 he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ aux_decl_201 K n T θ N ((N + m : ℕ) * w) →
        -z ∈ aux_decl_201 K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using aux_mem_lem_1409 (-1 : K) hz
    refine hneg _ (sum_mem_of_finset_lem_47 _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := mem_of_prime_lem_69 (hω k) (ih (k + m) (by omega))
    refine aux_lem_7892 ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem mem_of_witt_prime_lem [Fact p.Prime] {g : ℕ} (ω : Fin N → AuxStruct4 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ submoduleDef_45 p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ aux_sym_5760.submoduleDef_114 p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ aux_decl_201 K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sum_mem_of_finset_lem_47 _ _ fun a ha => ?_
  have aux_sym_8921 : aux_sym_377 p 1 a ≤ r := (aux_sym_6919.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine aux_mem_lem_1409 _ ?_
  rcases aux_sym_5760.aux_sym_7142 p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact aux_mem_lem_413 _
  have hb : 0 ≤ aux_sym_377 p 1 b := aux_le_lem_931 (fun _ => zero_le_one) b
  have aux_sym_1714 : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have h_step_16576 : monomial b (1 : K) ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 (aux_sym_377 p 1 b) :=
      aux_sym_6919.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := mem_of_prime_lem_69 h_step_16576 (mem_of_prime_sum_lem (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine aux_lem_7892 ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs2726
