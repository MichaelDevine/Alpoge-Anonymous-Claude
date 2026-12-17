import Proofs.WittVector.WittNumberFieldMvpoly62
import Proofs.WittVector.WittMvpolyLinearMapEq
import Foundations.WittVector.WittMvpolyPoly2
import Proofs.WittVector.WittMvpolyRingHom7

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322.AuxNs2589
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aux_eq_zero_lem_345 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem aux_eq_zero_lem_948 (ω : ι → ℝ) : aux_sym_377 p ω (0 : aux_sym_87 dep) = 0 := by
  rw [aux_sym_377, map_zero]

theorem aux_eq_lem_12342 (ω : ι → ℝ) (a b : aux_sym_87 dep) : aux_sym_377 p ω (a + b) = aux_sym_377 p ω a + aux_sym_377 p ω b := by
  rw [aux_sym_377, aux_sym_377, aux_sym_377, map_add]

theorem finsupp_eq_lem_179 (v : aux_sym_384 dep) : aux_sym_377 p 1 (Finsupp.single v 1) = aux_sym_3308 p v := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem aux_mem_lem_2473 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => by rw [aux_eq_zero_lem_345 ha, aux_eq_zero_lem_948]; exact hγ

theorem aux_mem_lem_42 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω γ :=
  aux_iff_lem_1923.2 fun a ha => by rw [aux_eq_zero_lem_345 ha, aux_eq_zero_lem_948]; exact hγ

theorem aux_mem_lem_2416 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ := by
  rw [← C_1]; exact aux_mem_lem_2473 1 hγ

theorem aux_mem_lem_1655 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω γ := by
  rw [← C_1]; exact aux_mem_lem_42 1 hγ

theorem aux_mem_lem_2330 [Nontrivial K] {γ : ℝ} (v : aux_sym_384 dep) (h : aux_sym_3308 p v ≤ γ) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 γ :=
  aux_sym_6919.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsupp_eq_lem_179]; exact h

theorem aux_mem_lem_2564 [Nontrivial K] {γ : ℝ} (v : aux_sym_384 dep) (h : γ ≤ aux_sym_3308 p v) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K 1 γ :=
  aux_iff_lem_1923.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsupp_eq_lem_179]; exact h

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_lem_8183 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : submoduleDef_52 p dep K ω γ ≤ submoduleDef_52 p dep K ω γ' :=
  fun _ hQ => aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)

end degrees

section h_step_6098
variable {S σ : Type} [CommRing S]

theorem aux_mem_lem_814 (Φ : aux_sym_6310.aux_sym_6440 S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem sum_prod_mem_of_finset_lem_25 (Φ : aux_sym_6310.aux_sym_6440 S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact Φ.mul (aux_mem_lem_814 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem prod_of_witt_lem_2 {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, aux_sym_6310.aux_sym_3264 Φ γ m (z v)) :
    aux_sym_6310.aux_sym_3264 Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_sym_6310.aux_sym_3264.aux_sym_62 : aux_sym_6310.aux_sym_3264 Φ 0 m (1 : WittVector p S))
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).aux_lem_439 (by push_cast; ring)

end h_step_6098

section aux_sym_4606
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def submoduleDef_143 (M : ℝ → Submodule K A) : AddSubgroup (AuxStruct4 A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (aux_sym_377 p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem coeff_iff_of_submodule_lem {M : ℝ → Submodule K A} {P : AuxStruct4 A dep} :
    P ∈ submoduleDef_143 p M ↔ ∀ J, P.coeff J ∈ M (aux_sym_377 p 1 J) := Iff.rfl

variable (p dep)

def auxDef_10656 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : aux_sym_6310.aux_sym_6440 (AuxStruct4 A dep) where
  F γ := submoduleDef_143 p (M γ)
  one := coeff_iff_of_submodule_lem.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, aux_eq_zero_lem_948]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeff_iff_of_submodule_lem.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have aux_sym_5952 : aux_sym_377 p 1 x.1 + aux_sym_377 p 1 x.2 = aux_sym_377 p 1 J := by
      rw [← aux_eq_lem_12342, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeff_iff_of_submodule_lem.1 ha x.1) (coeff_iff_of_submodule_lem.1 hb x.2))
    rwa [aux_sym_5952] at this

end aux_sym_4606

section aux_sym_8417
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def auxDef_8859 : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem aux_le_lem_662 : 0 ≤ auxDef_8859 p n := by
  unfold auxDef_8859; positivity

theorem aux_eq_lem_14565 (v : aux_sym_384 fun _ : ι => n) : aux_sym_3308 p v = (p : ℝ) ^ v.1.2 * auxDef_8859 p n := by
  simp only [aux_sym_3308, auxDef_8859]; ring

variable (p K n ι) in
def submoduleDef_17 (γ : ℤ) (s : ℝ) : Submodule K (AuxNs536 K n ι) := if (γ : ℝ) * auxDef_8859 p n ≤ s then ⊤ else ⊥

theorem aux_mem_lem_662 {γ : ℤ} {s : ℝ} {x : AuxNs536 K n ι} (h : (γ : ℝ) * auxDef_8859 p n ≤ s) :
    x ∈ submoduleDef_17 p K n ι γ s := by
  simp [submoduleDef_17, h]

theorem aux_eq_zero_lem_146 {γ : ℤ} {s : ℝ} {x : AuxNs536 K n ι} (hx : x ∈ submoduleDef_17 p K n ι γ s)
    (h : ¬ (γ : ℝ) * auxDef_8859 p n ≤ s) : x = 0 := by
  simpa [submoduleDef_17, h] using hx

variable (p K n ι) in
def auxDef_434 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) :=
  auxDef_10656 p _ (submoduleDef_17 p K n ι) (aux_mem_lem_662 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * auxDef_8859 p n ≤ s
    · by_cases h2 : (δ : ℝ) * auxDef_8859 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * auxDef_8859 p n ≤ s + t := by linarith
        simp [submoduleDef_17, h1, h2, h3]
      · simp [submoduleDef_17, h2]
    · simp [submoduleDef_17, h1]

theorem coeff_iff_lem {γ : ℤ} {P : AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n} :
    P ∈ (auxDef_434 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submoduleDef_17 p K n ι γ (aux_sym_377 p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def submoduleDef_51 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) :=
  auxDef_10656 p _ (fun γ s => submoduleDef_45 p (fun _ : ι => n) K 1 (γ * auxDef_8859 p n - s))
      (aux_mem_lem_2416 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * auxDef_8859 p n - (s + t) =
          (γ * auxDef_8859 p n - s) + (δ * auxDef_8859 p n - t) := by
        push_cast; ring
      show x * y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * auxDef_8859 p n - (s + t))
      rw [e]; exact aux_sym_3570 hx hy

theorem coeff_iff_lem_7 {γ : ℤ} {P : AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n} :
    P ∈ (submoduleDef_51 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submoduleDef_45 p (fun _ : ι => n) K 1
        (γ * auxDef_8859 p n - aux_sym_377 p 1 J) := Iff.rfl

theorem aux_mono_lem_128 : Monotone (submoduleDef_51 p K n ι).F := fun γ δ h _ hP => coeff_iff_lem_7.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine aux_sym_6652 ?_ (coeff_iff_lem_7.1 hP J)
  nlinarith [aux_le_lem_662 (p := p) (n := n)]

variable (K) in
def submoduleDef_150 (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (lo hi e : ℝ) : Submodule K (AuxNs536 K n ι) :=
  (submoduleDef_52 p (fun _ : κ => n) K 1 lo ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    submoduleDef_45 p (fun _ : ι => n) K 1 e

variable {r : aux_sym_3628 p κ (AuxNs536 K n ι)}

theorem aux_le_lem_1957 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submoduleDef_150 K r lo₁ hi₁ e₁ * submoduleDef_150 K r lo₂ hi₂ e₂ ≤ submoduleDef_150 K r lo hi e := by
  subst hl hh he
  unfold submoduleDef_150
  rw [mul_mul_mul_comm]
  have h1 : (submoduleDef_52 p (fun _ : κ => n) K 1 lo₁ ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (submoduleDef_52 p (fun _ : κ => n) K 1 lo₂ ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (submoduleDef_52 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨aux_mem_lem_766 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, aux_sym_3570 (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : submoduleDef_45 p (fun _ : ι => n) K 1 e₁ * submoduleDef_45 p (fun _ : ι => n) K 1 e₂ ≤
      submoduleDef_45 p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => aux_sym_3570 ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem aux_le_lem_7605 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submoduleDef_150 K r lo hi e ≤ submoduleDef_150 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (aux_lem_8183 hl) (aux_sym_6652 hh)) hx) (aux_sym_6652 he hy)

theorem aux_mem_lem_1012 {lo hi e e' : ℝ} {x y : AuxNs536 K n ι} (hx : x ∈ submoduleDef_150 K r lo hi e)
    (hy : y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 e') : x * y ∈ submoduleDef_150 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold submoduleDef_150 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => aux_sym_3570 ha hb :
      submoduleDef_45 p (fun _ : ι => n) K 1 e * submoduleDef_45 p (fun _ : ι => n) K 1 e' ≤
              submoduleDef_45 p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem aux_mem_lem_2677 {lo hi e : ℝ} {x : AuxNs536 K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 e) : x ∈ submoduleDef_150 K r lo hi e := by
  have h1 : (1 : AuxNs536 K n ι) ∈ (submoduleDef_52 p (fun _ : κ => n) K 1 lo ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨aux_mem_lem_1655 hl, aux_mem_lem_2416 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def auxDef_9533 (c : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) :=
  auxDef_10656 p _ (fun γ s => submoduleDef_150 K r (γ * auxDef_8859 p n - s) (γ * auxDef_8859 p n)
      (c * (γ * auxDef_8859 p n) - s))
    (aux_mem_lem_2677 (by simp) (by simp) (aux_mem_lem_2416 (by simp))) fun γ δ s t =>
      aux_le_lem_1957 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem coeff_iff_lem_11 {c : ℝ} {γ : ℤ} {P : AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n} :
    P ∈ (auxDef_9533 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submoduleDef_150 K r (γ * auxDef_8859 p n - aux_sym_377 p 1 J) (γ * auxDef_8859 p n)
          (c * (γ * auxDef_8859 p n) - aux_sym_377 p 1 J) := Iff.rfl

theorem aux_mem_lem_863 {c : ℝ} {γ δ : ℤ} {P : AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n}
    (hI : P ∈ (auxDef_434 p K n ι).F γ)
    (hT : P ∈ (submoduleDef_51 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (auxDef_9533 K r c).F γ :=
  coeff_iff_lem_11.2 fun J => by
    by_cases h : (γ : ℝ) * auxDef_8859 p n ≤ aux_sym_377 p 1 J
    · refine aux_mem_lem_2677 (by linarith) (mul_nonneg (by exact_mod_cast hγ) aux_le_lem_662) ?_
      have := coeff_iff_lem_7.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [aux_eq_zero_lem_146 (coeff_iff_lem.1 hI J) h]; exact zero_mem _

end aux_sym_8417

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem witt_of_mvpoly_alg_hom_lem {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (wittMvpolyRingHomDef p K x P) = wittMvpolyRingHomDef p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (wittMvpolyRingHomDef p K x) =
      wittMvpolyRingHomDef p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [wittMvpolyRingHomDef, WittVector.map_coeff, hφ]
    · simp [wittMvpolyRingHomDef]
  exact RingHom.congr_fun e P

theorem coeff_eq_of_witt_mvpoly_lem_4 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (wittMvpolyRingHomDef p K x P).coeff j = (wittMvpolyRingHomDef p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (wittMvpolyRingHomDef p K x) =
      (WittVector.truncate N).comp (wittMvpolyRingHomDef p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [wittMvpolyRingHomDef]) fun i => by simpa [wittMvpolyRingHomDef] using h i
  exact AuxNs5079.witt_coeff_iff_lem_4.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def auxDef_3877 : aux_sym_3628 p ι (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) :=
  aux_sym_3628.map (C : AuxNs536 K n ι →+* AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) (aux_sym_3790 p (fun _ : ι => n) K)

variable (p K n ι) in
def auxDef_2359 : aux_sym_3628 p ι (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) :=
  auxDef_3877 p K n ι + aux_sym_3790 p (fun _ : ι => n) (AuxNs536 K n ι)

theorem coeff_of_witt_mvpoly_lem_3 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    aux_sym_1175 p (fun _ : ι => n) K ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) P).coeff j) =
      (wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) P).coeff j := by
  have h1 : aux_sym_1175 p (fun _ : ι => n) K ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (auxDef_2359 p K n ι) :
          AuxNs536 K n ι →+* AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n)
        (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, witt_of_mvpoly_alg_hom_lem _ (fun a => by simp)]
  exact coeff_eq_of_witt_mvpoly_lem_4 (fun l => witt_lem_63 (auxDef_2359 p K n ι) l) P hj

theorem witt_ring_hom_of_mvpoly_lem_7 (P : MvPolynomial ι (WittVector p K)) :
    wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) P =
      WittVector.map (C : AuxNs536 K n ι →+* AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n)
          (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) P) :=
  (witt_of_mvpoly_alg_hom_lem _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem of_witt_lem_59 {m : ℕ} (a : WittVector p (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n)) :
    aux_sym_6310.aux_sym_3264 (auxDef_434 p K n ι) 0 m a := fun j _ => coeff_iff_lem.2 fun J => aux_mem_lem_662 (by
  have := aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem aux_lem_23285 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_434 p K n ι) 1 m (aux_sym_3790 p (fun _ : ι => n) (AuxNs536 K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeff_iff_lem.2 fun J => ?_
  classical
  rw [AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine aux_mem_lem_662 ?_
    rw [← h, finsupp_eq_lem_179, aux_eq_lem_14565]
    simp [AuxNs5079.auxDef_156]
  · exact zero_mem _

theorem alg_hom_mem_lem_13 (a : K) :
    algebraMap K (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) a ∈ (submoduleDef_51 p K n ι).F 0 := coeff_iff_lem_7.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, aux_eq_zero_lem_948, MvPolynomial.algebraMap_eq]; exact aux_mem_lem_2473 a (by simp)
  · exact zero_mem _

theorem aux_lem_2700 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (auxDef_3877 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine coeff_iff_lem_7.2 fun J => ?_
    classical
    simp only [auxDef_3877, aux_sym_3628.map, WittVector.map_coeff,
        AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, aux_eq_zero_lem_948, sub_zero]
      refine aux_mem_lem_2330 _ (le_of_eq ?_)
      rw [aux_eq_lem_14565]; simp [AuxNs5079.auxDef_156]
    · exact zero_mem _

theorem aux_lem_19380 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (aux_sym_3790 p (fun _ : ι => n) (AuxNs536 K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeff_iff_lem_7.2 fun J => ?_
  classical
  rw [AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, finsupp_eq_lem_179, aux_eq_lem_14565]
    exact aux_mem_lem_2416 (by simp [AuxNs5079.auxDef_156])
  · exact zero_mem _

theorem aux_lem_33428 {m : ℕ} (hm : m < n) (l : ι) :
    aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (auxDef_2359 p K n ι l) :=
  (aux_lem_2700 hm l).add (aux_lem_19380 hm l)

theorem of_witt_mvpoly_lem_19 {m : ℕ} {z : ι → WittVector p (AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n)}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) c m (wittMvpolyRingHomDef p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  rw [wittMvpolyRingHomDef, eval₂Hom_monomial]
  have h1 : aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    aux_sym_6310.aux_sym_3264.aux_sym_2745 (fun w => alg_hom_mem_lem_13 w) (P.coeff a)
  have h2 := prod_of_witt_lem_2 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono aux_mono_lem_128 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem of_witt_mvpoly_lem_17 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    aux_sym_6310.aux_sym_3264 (auxDef_434 p K n ι) 1 m (wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) P - wittMvpolyRingHomDef p K
        (auxDef_3877 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [wittMvpolyRingHomDef, eval₂Hom_C, sub_self]; exact aux_sym_6310.aux_sym_3264.aux_sym_256
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) (P * X l) - wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) (P * X l) =
        wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) P * aux_sym_3790 p (fun _ : ι => n) (AuxNs536 K n ι) l +
          (wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) P - wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) P) * auxDef_3877 p K n
              ι l := by
      simp only [map_mul, wittMvpolyRingHomDef, eval₂Hom_X', auxDef_2359, Pi.add_apply]
      ring
    rw [e]
    exact (((of_witt_lem_59 _).mul (aux_lem_23285 hm l)).aux_lem_439 (zero_add 1)).add
      ((hP.mul (of_witt_lem_59 _)).aux_lem_439 (add_zero 1))

theorem coeff_mem_lem_27 {r : aux_sym_3628 p κ (AuxNs536 K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * auxDef_8859 p n) (hh : (p : ℝ) ^ j * auxDef_8859 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ submoduleDef_150 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (submoduleDef_52 p (fun _ : κ => n) K 1 lo ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (AuxNs5079.auxDef_156 i j hj), Submodule.mem_inf.2
      ⟨aux_mem_lem_2564 _ (by rw [aux_eq_lem_14565]; exact hl), aux_mem_lem_2330 _ (by rw [aux_eq_lem_14565]; exact hh)⟩, by
        exact aux_lem_23598 r _⟩
  have h := Submodule.mul_mem_mul h1 (aux_mem_lem_2416 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem coeff_mem_lem_55 {r : aux_sym_3628 p κ (AuxNs536 K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : AuxStruct4 (AuxNs536 K n ι) fun _ : ι => n) ∈ (auxDef_9533 K r c).F (1 * (p : ℤ) ^ j) :=
  coeff_iff_lem_11.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, aux_eq_zero_lem_948, sub_zero, sub_zero]
      exact coeff_mem_lem_27 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) aux_le_lem_662))
    · exact zero_mem _

theorem coeff_mem_of_mvpoly_lem_12 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    aux_sym_1175 p (fun _ : ι => n) K ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (auxDef_9533 K (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [coeff_of_witt_mvpoly_lem_3 _ hj]
  have hT : aux_sym_6310.aux_sym_3264 (submoduleDef_51 p K n ι) c (n - 1)
      (wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) (F i) - wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (of_witt_mvpoly_lem_19 (aux_lem_33428 hm) c _ (hF i)).add
      (of_witt_mvpoly_lem_19 (aux_lem_2700 hm) c _ (hF i)).aux_sym_191
  have hG : aux_sym_6310.aux_sym_3264 (auxDef_9533 K (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) (F i) - wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) (F i)) := fun j' hj' =>
    aux_mem_lem_863 (of_witt_mvpoly_lem_17 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : aux_sym_6310.aux_sym_3264 (auxDef_9533 K (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) (F i)) := fun j' hj' => by
    rw [witt_ring_hom_of_mvpoly_lem_7, WittVector.map_coeff]
    exact coeff_mem_lem_55 (r := fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) (F i) +
      (wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) (F i) - wittMvpolyRingHomDef p K (auxDef_3877 p K n ι) (F i)) =
      wittMvpolyRingHomDef p K (auxDef_2359 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem sum_mem_of_mvpoly_lem (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : aux_sym_87 fun _ : κ => n) :
    aux_sym_1175 p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (auxDef_9533 K (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact sum_prod_mem_of_finset_lem_25 _ a.support _ (fun v => a v) _ fun v _ =>
      coeff_mem_of_mvpoly_lem_12 F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem aux_lem_28964 (a : aux_sym_87 fun _ : κ => n) :
    aux_sym_377 p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * auxDef_8859 p n := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aux_eq_lem_14565]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem mem_of_witt_mvpoly_lem_5 [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : aux_sym_87 fun _ : ι => n) (a : aux_sym_87 fun _ : κ => n)
    (aux_sym_7163 : t ≤ aux_sym_377 p 1 a)
    (hak : aux_sym_377 p 1 a ≤ k) {B : AuxNs536 K n ι} (hB : B ∈ submoduleDef_45 p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      submoduleDef_150 K (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => n) K) (F i)) (t - aux_sym_377 p 1 I) k
          (b + c * k) := by
  classical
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

end aux_decl_826

end aux_sym_5167.aux_sym_10678.AuxNs2322.AuxNs2589

namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 AuxNs2589

theorem aux_lem_25882 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    wittMvpolyDef_5 p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (mem_of_witt_mvpoly_lem_5 F c k t b hF I a
      (aux_iff_lem_1923.1 (Submodule.mem_inf.1 hQ).1 a ha) (aux_sym_6919.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end aux_sym_5167.aux_sym_10678.AuxNs2322
