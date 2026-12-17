import Proofs.WittVector.WittMvpolySubmodule79
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyFinrankLt
import Foundations.WittVector.WittMvpolyPoly2
import Proofs.WittVector.WittMvpolyRingHom7

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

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

theorem prod_of_witt_lem_2 {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, aux_sym_6310.aux_sym_3264 Φ γ m (z v)) :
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
def submoduleDef_17 (γ : ℤ) (s : ℝ) : Submodule K (aux_sym_8528.auxDef_4972 K n ι) := if (γ : ℝ) * auxDef_8859 p n
    ≤ s then ⊤ else ⊥

theorem aux_mem_lem_662 {γ : ℤ} {s : ℝ} {x : aux_sym_8528.auxDef_4972 K n ι} (h : (γ : ℝ) * auxDef_8859
    p n ≤ s) :
    x ∈ submoduleDef_17 p K n ι γ s := by
  simp [submoduleDef_17, h]

theorem aux_eq_zero_lem_146 {γ : ℤ} {s : ℝ} {x : aux_sym_8528.auxDef_4972 K n ι} (hx : x ∈ submoduleDef_17
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * auxDef_8859 p n ≤ s) : x = 0 := by
  simpa [submoduleDef_17, h] using hx

variable (p K n ι) in
def auxDef_434 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n) :=
  auxDef_10656 p _ (submoduleDef_17 p K n ι) (aux_mem_lem_662 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * auxDef_8859 p n ≤ s
    · by_cases h2 : (δ : ℝ) * auxDef_8859 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * auxDef_8859 p n ≤ s + t := by linarith
        simp [submoduleDef_17, h1, h2, h3]
      · simp [submoduleDef_17, h2]
    · simp [submoduleDef_17, h1]

theorem coeff_iff_lem {γ : ℤ} {P : AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n} :
    P ∈ (auxDef_434 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submoduleDef_17 p K n ι γ (aux_sym_377 p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def submoduleDef_51 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n) :=
  auxDef_10656 p _ (fun γ s => submoduleDef_45 p (fun _ : ι => n) K 1 (γ * auxDef_8859 p n - s)) (aux_mem_lem_2416 (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * auxDef_8859 p n - (s + t) =
          (γ * auxDef_8859 p n - s) + (δ * auxDef_8859 p n - t) := by
        push_cast; ring
      change x * y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * auxDef_8859 p n - (s + t))
      rw [e]; exact aux_sym_3570 hx hy

theorem coeff_iff_lem_7 {γ : ℤ} {P : AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n} :
    P ∈ (submoduleDef_51 p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (γ * auxDef_8859 p n - aux_sym_377 p 1 J) := Iff.rfl

theorem aux_mono_lem_128 : Monotone (submoduleDef_51 p K n ι).F := by
  intro γ δ h P hP
  refine coeff_iff_lem_7.2 fun J => aux_sym_6652 ?_ (coeff_iff_lem_7.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [aux_le_lem_662 (p := p) (n := n)]

variable (K) in
def submoduleDef_150 (r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)) (lo hi e : ℝ) : Submodule K
    (aux_sym_8528.auxDef_4972 K n ι) :=
  (submoduleDef_52 p (fun _ : κ => n) K 1 lo ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    submoduleDef_45 p (fun _ : ι => n) K 1 e

variable {r : aux_sym_3628 p κ (aux_sym_8528.auxDef_4972 K n ι)}

private theorem aux_le_lem_786 {dep : ι → ℕ} {a b : ℝ} :
    submoduleDef_45 p dep K 1 a * submoduleDef_45 p dep K 1 b ≤ submoduleDef_45 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => aux_sym_3570 hx hy

theorem aux_le_lem_1957 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submoduleDef_150 K r lo₁ hi₁ e₁ * submoduleDef_150 K r lo₂ hi₂ e₂ ≤ submoduleDef_150 K r lo hi e := by
  subst hl hh he
  have hw : (submoduleDef_52 p (fun _ : κ => n) K 1 lo₁ ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (submoduleDef_52 p (fun _ : κ => n) K 1 lo₂ ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (submoduleDef_52 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨aux_mem_lem_766 ha.1 hb.1, aux_sym_3570 ha.2 hb.2⟩
  unfold submoduleDef_150
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw aux_le_lem_786

theorem aux_le_lem_7605 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submoduleDef_150 K r lo hi e ≤ submoduleDef_150 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (aux_lem_8183 hl) (aux_sym_6652 hh)) hx) (aux_sym_6652 he hy)

theorem aux_mem_lem_1012 {lo hi e e' : ℝ} {x y : aux_sym_8528.auxDef_4972 K n ι} (hx : x ∈ submoduleDef_150 K r
    lo hi e)
    (hy : y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 e') : x * y ∈ submoduleDef_150 K r lo hi (e + e') := by
  have h : submoduleDef_150 K r lo hi e * submoduleDef_45 p (fun _ : ι => n) K 1 e' ≤ submoduleDef_150 K r lo hi (e + e') := by
    unfold submoduleDef_150
    rw [mul_assoc]
    exact mul_le_mul' le_rfl aux_le_lem_786
  exact h (Submodule.mul_mem_mul hx hy)

theorem aux_mem_lem_2677 {lo hi e : ℝ} {x : aux_sym_8528.auxDef_4972 K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 e) : x ∈ submoduleDef_150 K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨aux_mem_lem_1655 hl, aux_mem_lem_2416 hh⟩, by simp⟩ hx

variable (K r) in
def auxDef_9533 (c : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n) :=
  auxDef_10656 p _
    (fun γ s => submoduleDef_150 K r (γ * auxDef_8859 p n - s) (γ * auxDef_8859 p n) (c * (γ * auxDef_8859 p n) - s))
    (aux_mem_lem_2677 (by simp) (by simp) (aux_mem_lem_2416 (by simp))) fun γ δ s t =>
      aux_le_lem_1957 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem coeff_iff_lem_11 {c : ℝ} {γ : ℤ} {P : AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n} :
    P ∈ (auxDef_9533 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submoduleDef_150 K r (γ * auxDef_8859 p n - aux_sym_377 p 1 J) (γ * auxDef_8859 p n)
        (c * (γ * auxDef_8859 p n) - aux_sym_377 p 1 J) := Iff.rfl

theorem aux_mem_lem_863 {c : ℝ} {γ δ : ℤ} {P : AuxStruct4 (aux_sym_8528.auxDef_4972 K n ι) fun _ : ι => n}
    (hI : P ∈ (auxDef_434 p K n ι).F γ) (hT : P ∈ (submoduleDef_51 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (auxDef_9533 K r c).F γ := by
  refine coeff_iff_lem_11.2 fun J => ?_
  by_cases h : (γ : ℝ) * auxDef_8859 p n ≤ aux_sym_377 p 1 J
  · refine aux_mem_lem_2677 (by linarith) (mul_nonneg (by exact_mod_cast hγ) aux_le_lem_662) ?_
    have := coeff_iff_lem_7.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [aux_eq_zero_lem_146 (coeff_iff_lem.1 hI J) h]
    exact zero_mem _

end aux_sym_8417

end aux_sym_4781.AuxNs5543
