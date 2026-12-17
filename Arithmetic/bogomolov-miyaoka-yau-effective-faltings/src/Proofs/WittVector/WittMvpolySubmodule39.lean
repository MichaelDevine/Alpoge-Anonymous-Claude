module
public import Proofs.WittVector.WittMvpolyRingHom16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs3459

section aux_sym_3532
variable {σ K : Type} [CommRing K]

def mvpolyFinsetFinsuppDef_2 (w : σ → ℕ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end aux_sym_3532

theorem aux_mem_lem_2561 {S : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem prod_mem_of_finset_lem_19 {S τ : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ} {K : Type} [CommRing K]

theorem aux_mem_lem_2416 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem sum_prod_mem_of_finset_lem_32 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → AuxStruct4 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ submoduleDef_45 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ submoduleDef_45 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact aux_sym_3570 (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem sum_eq_lem_934 {m : ℕ} (h_step_32633 : ∀ l, dep l = m + 1) (a : aux_sym_87 dep) :
    aux_sym_377 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aux_sym_3308, h_step_32633, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem aux_mem_lem_1575 {m : ℕ} (h_step_32633 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : aux_sym_3628 p ι (AuxStruct4 K h_step_5712))
    (hx : ∀ v : aux_sym_384 dep, (x v.1.1).coeff v.1.2 ∈ submoduleDef_45 p h_step_5712 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : aux_sym_87 dep) : ev K dep x (monomial a 1) ∈ submoduleDef_45 p h_step_5712 K ω' (Λ * aux_sym_377 p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, sum_eq_lem_934 h_step_32633, Finset.mul_sum]
  refine sum_prod_mem_of_finset_lem_32 _ _ _ fun v _ => ?_
  convert aux_mem_lem_1507 (hx v) (a v) using 2
  ring

theorem aux_mem_lem_1242 {m : ℕ} (h_step_32633 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : aux_sym_3628 p ι (AuxStruct4 K h_step_5712))
    (hx : ∀ v : aux_sym_384 dep, (x v.1.1).coeff v.1.2 ∈ submoduleDef_45 p h_step_5712 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 γ) : ev K dep x Q ∈ submoduleDef_45 p h_step_5712 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (aux_sym_6652 (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (aux_mem_lem_1575 h_step_32633 x hx a))

end degrees

section aux_sym_10631
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev auxDef_9348 : Type := aux_sym_384 (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def auxDef_7055 : auxDef_9348 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def auxDef_10065 : auxDef_9348 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def wittMvpolyDef_4 (j₀ : Fin 5) : WittVector p (MvPolynomial (auxDef_9348 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def wittMvpolyDef_9 : WittVector p (MvPolynomial (auxDef_9348 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def wittMvpolyDef (c' : WittVector p K) (j₀ : Fin 5) : aux_sym_3628 p (Fin 2) (MvPolynomial (auxDef_9348 m) K) :=
  ![0, WittVector.map C c' * wittMvpolyDef_4 p K m j₀ * wittMvpolyDef_9 p K m]

def aux_sym_2069 (r : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) (w : WittVector p (AuxStruct4 K (auxDef_994 r m))) :
    MvPolynomial (auxDef_9348 m) K →ₐ[K] AuxStruct4 K (auxDef_994 r m) :=
  aeval (Sum.elim (fun v => (auxDef_7047 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem aux_mem_lem_2716 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvpolyFinsetFinsuppDef_2 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem aux_mem_lem_1288 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvpolyFinsetFinsuppDef_2 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem of_witt_lem_21 {w : auxDef_9348 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (h_step_26664 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 w) 1 m (wittMvpolyDef p K m c' j₀ l) := by
  have hc : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact aux_mem_lem_2716 w _
  have hr : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w) a m (wittMvpolyDef_4 p K m j₀) := fun j hj => by
    simp only [wittMvpolyDef_4, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact aux_mem_lem_1288 w _
  have hw : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w) b m (wittMvpolyDef_9 p K m) := fun j hj => by
    simp only [wittMvpolyDef_9, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_step_26664 j]
    exact aux_mem_lem_1288 w _
  fin_cases l
  · exact aux_sym_6310.aux_sym_3264.aux_sym_256
  · exact ((hc.mul hr).mul hw).aux_lem_439 (by rw [zero_add, hab])

end aux_sym_10631

section aux_sym_2069
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)}
  {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem witt_mvpoly_lem_3 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (aux_sym_3628.map (aux_sym_2069 p K m r ρ w : MvPolynomial (auxDef_9348 m) K →+* AuxStruct4 K (auxDef_994 r m)) (wittMvpolyDef p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) l) := by
  fin_cases l
  · simp [aux_sym_3628.map, wittMvpolyDef]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * wittMvpolyDef_4 p K m j₀ * wittMvpolyDef_9 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => ?_
    · simp [aux_sym_2069]
    · simp only [wittMvpolyDef_4, aux_sym_2069, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittMvpolyDef_9, aux_sym_2069, hj]

theorem aux_lem_16701 (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)))
        (monomial I 1) =
      aux_sym_2069 p K m r ρ w (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)) := by
  rw [aux_eq_lem_16167, aux_eq_lem_8218 (fun l => (witt_mvpoly_lem_3 l).symm)]

theorem sum_mem_lem_41 {w' : auxDef_9348 m → ℕ} (h_step_3314 : ∀ l, aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w') 1 m (wittMvpolyDef p K m c' j₀ l))
    (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1) ∈
      (mvpolyFinsetFinsuppDef_2 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_of_finset_lem_19 _ _ _ _ fun v _ => aux_mem_lem_2561 _ (h_step_3314 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem aux_eq_lem_12504 {w' : auxDef_9348 m → ℕ} (h_step_3314 : ∀ l, aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w') 1 m (wittMvpolyDef p K m c' j₀ l))
    (I : aux_sym_87 (auxDef_2553 2 (m + 1))) {d : auxDef_9348 m →₀ ℕ}
    (hd : d ∈ (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = aux_sym_377 p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_mem_lem_41 h_step_3314 I d hd)
  push_cast at h
  rw [h, sum_eq_lem_934 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end aux_sym_2069

section aux_sym_10853
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)}
  {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def finsuppDef_31 (d : auxDef_9348 m →₀ ℕ) : aux_sym_87 (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem coeff_prod_lem_3 (d : auxDef_9348 m →₀ ℕ) :
    aux_sym_2069 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [aux_sym_2069, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppDef_31]

theorem finsupp_eq_lem_55 (d : auxDef_9348 m →₀ ℕ) :
    aux_sym_377 p 1 (finsuppDef_31 d) = (Finsupp.weight (auxDef_7055 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [sum_eq_lem_934 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ aux_sym_6589 => by rw [Finsupp.notMem_support_iff.1 aux_sym_6589, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsuppDef_31, auxDef_7055, Finset.sum_div, mul_div_assoc]

theorem coeff_finsupp_mem_lem_2 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : auxDef_9348 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * ((Finsupp.weight (auxDef_10065 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine aux_sym_6652 (le_of_eq ?_)
    (sum_prod_mem_of_finset_lem_32 Finset.univ _ _ fun j _ => aux_mem_lem_1507 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [auxDef_10065, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end aux_sym_10853

section aux_sym_1628
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)} {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem aux_mem_lem_2633 {d : auxDef_9348 m →₀ ℕ} (h1 : 1 ≤ aux_sym_377 p 1 (finsuppDef_31 d)) (hk : aux_sym_377 p 1 (finsuppDef_31 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) ∈ submoduleDef_98 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem aux_lem_6181 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Γ * p ^ j / p ^ m)) (I : aux_sym_87 (auxDef_2553 2 (m + 1)))
    (h1 : 1 ≤ aux_sym_377 p 1 I) (hID : aux_sym_377 p 1 I ≤ D') (hD' : D' ≤ k) {Q : AuxStruct4 K (auxDef_994 r m)}
    (hQ : Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (Λ * (D' - aux_sym_377 p 1 I))) :
    Q * ev K (auxDef_2553 2 (m + 1))
        (![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m))) (monomial I 1) ∈
      submoduleDef_98 p K r m k ρ * submoduleDef_45 p (auxDef_994 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := of_witt_lem_21 (K := K) (w := auxDef_7055 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_step_26664 := of_witt_lem_21 (K := K) (w := auxDef_10065 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [aux_lem_16701, (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have aux_sym_8921 : aux_sym_377 p 1 (finsuppDef_31 d) = aux_sym_377 p 1 I := by rw [finsupp_eq_lem_55, aux_eq_lem_12504 hrel I hd]
  have h_step_37575 := coeff_finsupp_mem_lem_2 hw d
  rw [aux_eq_lem_12504 h_step_26664 I hd] at h_step_37575
  rw [hm, map_smul, coeff_prod_lem_3, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (auxDef_7047 p K r m ρ) (monomial (finsuppDef_31 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (aux_mem_lem_2633 (aux_sym_8921 ▸ h1) (aux_sym_8921 ▸ hID.trans hD'))
    (aux_sym_6652 ?_ (aux_sym_3570 h_step_37575 hQ)))
  nlinarith [aux_le_lem_931 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end aux_sym_1628

end AuxNs3459

open AuxNs3459 in
theorem aux_sym_1342 : AuxNs3459 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [aux_decl_174 x _ P (subset_refl _), primeSumDef_3,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => aux_sym_377 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ aux_sym_377 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : aux_sym_377 p 1 I ≤ D'
  · exact aux_lem_6181 hΛ hΓ hw I h1 hID hD'
      (aux_mem_lem_1242 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (aux_mem_lem_2196 I hP))
  · have aux_sym_6647 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : aux_sym_377 p 1 a ≤ D' - aux_sym_377 p 1 I := aux_mem_lem_2196 I hP ha
      rw [not_le] at hID
      linarith [aux_le_lem_931 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [aux_sym_6647, map_zero, zero_mul]
    exact zero_mem _

end aux_sym_5167.AuxNs477.aux_sym_9507
