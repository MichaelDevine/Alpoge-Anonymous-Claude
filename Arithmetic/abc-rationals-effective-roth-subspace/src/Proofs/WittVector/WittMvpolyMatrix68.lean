import Proofs.WittVector.WittMvpolyMatrix20
import Proofs.Finset.EnnrealNnrealFinsetLt3

open MvPolynomial

noncomputable section
namespace aux_sym_5167.AuxNs2379
open aux_sym_4249.AuxNs4096.aux_sym_9450

namespace AuxNs5696

variable {m : ℕ}

def aux_sym_271 (l : Fin 2) (j : Fin (m + 1)) : aux_sym_384 (auxDef_2553 2 (m + 1)) := ⟨(l, j), j.2⟩

def auxDef_8846 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (aux_sym_271 l j)

def finsuppDef_37 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : aux_sym_87 (auxDef_2553 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem aux_eq_lem_2744 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    auxDef_8846 (finsuppDef_37 c α c' α') 0 = Fin.cons c α := rfl

theorem aux_eq_lem_6229 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    auxDef_8846 (finsuppDef_37 c α c' α') 1 = Fin.cons c' α' := rfl

theorem aux_eq_lem_9738 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    auxDef_8846 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem aux_eq_lem_11298 {b b' : aux_sym_87 (auxDef_2553 2 (m + 1))} (h : ∀ l, auxDef_8846 b l = auxDef_8846 b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem aux_eq_lem_13146 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    b = finsuppDef_37 (auxDef_8846 b 0 0) (Fin.tail (auxDef_8846 b 0))
      (auxDef_8846 b 1 0) (Fin.tail (auxDef_8846 b 1)) := by
  refine aux_eq_lem_11298 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (auxDef_8846 b 0)).symm
  · exact (Fin.cons_self_tail (auxDef_8846 b 1)).symm

theorem aux_eq_lem_16291 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) {c c' : ℕ} (hc : c = auxDef_8846 b 0 0)
    (hc' : c' = auxDef_8846 b 1 0) :
    finsuppDef_37 c (Fin.tail (auxDef_8846 b 0)) c' (Fin.tail (auxDef_8846 b 1)) = b := by
  subst hc hc'
  exact (aux_eq_lem_13146 b).symm

theorem aux_lem_11979 {M : Type*} [AddCommMonoid M] (w : aux_sym_384 (auxDef_2553 2 (m + 1)) → M)
    (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), auxDef_8846 b l j • w (aux_sym_271 l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem sum_eq_lem_171 (p : ℕ) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) (l : Fin 2) :
    aux_sym_8248 p b l = ∑ j : Fin (m + 1), auxDef_8846 b l j * p ^ (j : ℕ) := by
  rw [aux_sym_8248, aux_lem_11979]
  fin_cases l <;> simp [aux_sym_271]

theorem aux_eq_lem_5002 (p : ℕ) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) (l : Fin 2) :
    aux_sym_8248 p b l = auxDef_8846 b l 0 + aux_decl_293 p (Fin.tail (auxDef_8846 b l)) := by
  rw [sum_eq_lem_171, Fin.sum_univ_succ, aux_decl_293]
  simp [Fin.tail, mul_comm]

theorem aux_eq_lem_14915 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    aux_sym_8248 p (finsuppDef_37 c α c' α') 0 = c + aux_decl_293 p α ∧
      aux_sym_8248 p (finsuppDef_37 c α c' α') 1 = c' + aux_decl_293 p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [aux_eq_lem_5002, aux_eq_lem_2744, aux_eq_lem_6229, Fin.cons_zero,
      Fin.tail_cons]

theorem aux_eq_lem_11130 (p : ℕ) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    finsuppDef_17 p m b = AuxNs336 p (Fin.tail (auxDef_8846 b 0)) + AuxNs336 p (Fin.tail (auxDef_8846 b 1)) := by
  rw [finsuppDef_17, aux_lem_11979, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [AuxNs336, Fin.tail, aux_sym_271, mul_comm]

theorem aux_eq_lem_15733 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    finsuppDef_17 p m (finsuppDef_37 c α c' α') = AuxNs336 p α + AuxNs336 p α' := by
  rw [aux_eq_lem_11130, aux_eq_lem_2744, aux_eq_lem_6229, Fin.tail_cons,
    Fin.tail_cons]

theorem aux_lem_15331 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_377 p ω b = (ω 0 * aux_sym_8248 p b 0 + ω 1 * aux_sym_8248 p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [aux_sym_377, aux_lem_11979, sum_eq_lem_171, sum_eq_lem_171, Fin.sum_univ_two]
  simp only [aux_sym_3308, auxDef_2553, aux_sym_271, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem aux_lt_lem_1179 {aux_sym_7644 aux_sym_6129 c s u e0 : ℕ} (hcs : c = aux_sym_7644 + aux_sym_6129 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * aux_sym_7644 + (c + u)) : aux_sym_7644 + (e0 + 2) * (aux_sym_6129 + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem aux_eq_lem_11877 (a : aux_sym_87 dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem coeff_sum_of_linear_map_lem {A : Type*} (f : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep) (u : A →₀ K) (g : A → aux_sym_87 dep)
    (b : aux_sym_87 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aux_eq_lem_11877, map_smul, coeff_smul, smul_eq_mul]

theorem aux_lem_6521 (f : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep) (Q : AuxStruct4 K dep) {b : aux_sym_87 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [aux_eq_lem_11877, map_smul, coeff_smul, smul_eq_mul] at aux_sym_8036
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul aux_sym_8036)⟩

end Linear

private def auxDef_8655 (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : aux_sym_87 (auxDef_2553 2 (m + 1)) :=
  finsuppDef_37 x.1 x.2.1 (N * p ^ m - x.1 - aux_decl_293 p x.2.1 - aux_decl_293 p x.2.2) x.2.2

private def auxDef_4730 (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    aux_sym_87 (auxDef_2553 2 (m + 1)) :=
  finsuppDef_37 (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - aux_decl_293 p x.2.2) x.2.2

private def aux_sym_217 (p m D i : ℕ) {q : ℕ} (c : Fin q × (AuxNs1402 p m D i ⊕ AuxNs6116 p m D i)) : ℕ :=
  Sum.elim (fun x => AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) (fun x => AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2)
    c.2

private def wittMatrixPrimeDef (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (AuxNs1402 p m D i ⊕ AuxNs6116 p m D i)) (a : auxDef_13443 p m N) : K :=
  Sum.elim
    (fun x => (aux_decl_784 p K m (B' c.1) (monomial (auxDef_8655 p N a.1) 1)).coeff (auxDef_8655 p N x.1))
    (fun x => (aux_sym_7565 p K m (x.1.1.1 + 2) (aux_decl_784 p K m (B' c.1)
      (monomial (auxDef_8655 p N a.1) 1))).coeff (auxDef_4730 p D i N x.1)) c.2

private theorem sum_lem_40 (h_step_40890 : sumDef_117) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (h_step_4520 : AuxNs1240 q m D i N T) :
    ∑' c : Fin q × (AuxNs1402 p m D i ⊕ AuxNs6116 p m D i), aux_sym_177 p m T ^ aux_sym_217 p m D i c <
      ∑' a : auxDef_13443 p m N, aux_sym_177 p m T ^ (AuxNs336 p a.1.2.1 + AuxNs336 p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (h_step_40890 q p m D i N T hq hp hT hm hi h_step_4520)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [aux_sym_217, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem le_of_witt_matrix_lem_2 (hframe : wittMatrixPrimeDef_3) (h_step_206 : primeDef_71) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (AuxNs1402 p m D i ⊕ AuxNs6116 p m D i)) (a : auxDef_13443 p m N)
    (h : wittMatrixPrimeDef p K m D i N B' c a ≠ 0) :
    aux_sym_217 p m D i c ≤ AuxNs336 p a.1.2.1 + AuxNs336 p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [aux_sym_217, Sum.elim_inl, auxDef_8655, aux_eq_lem_15733] using hx
  · obtain ⟨b, hb, hx⟩ :=
      aux_lem_6521 (aux_sym_7565 p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((h_step_206 p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [aux_sym_217, Sum.elim_inr, auxDef_8655, auxDef_4730, aux_eq_lem_15733] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def sumDef_170 (p N : ℕ) (u : auxDef_13443 p m N →₀ K) : AuxStruct4 K (auxDef_2553 2 (m + 1)) :=
  u.sum fun a t => monomial (auxDef_8655 p N a.1) t

private theorem aux_injective_lem_300 :
    Function.Injective fun a : auxDef_13443 p m N => auxDef_8655 p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => auxDef_8846 b 0) h
  have h1 := congrArg (fun b => auxDef_8846 b 1) h
  simp only [auxDef_8655, aux_eq_lem_2744, aux_eq_lem_6229, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem coeff_eq_lem_4 (u : auxDef_13443 p m N →₀ K) (a : auxDef_13443 p m N) :
    (sumDef_170 p N u).coeff (auxDef_8655 p N a.1) = u a := by
  rw [sumDef_170, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ aux_sym_8036 => by simp [coeff_monomial, aux_injective_lem_300.ne aux_sym_8036]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem aux_ne_zero_lem_653 {u : auxDef_13443 p m N →₀ K} (hu : u ≠ 0) : sumDef_170 p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (coeff_eq_lem_4 u a).symm)

private theorem aux_eq_lem_13320 {u : auxDef_13443 p m N →₀ K} {b : aux_sym_87 (auxDef_2553 2 (m + 1))}
    (hb : b ∈ (sumDef_170 p N u).support) : aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m := by
  rw [mem_support_iff, sumDef_170, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : auxDef_8655 p N a.1 = b := by
    by_contra aux_sym_8036
    exact ha (by simp [coeff_monomial, aux_sym_8036])
  obtain ⟨h0, h1⟩ := aux_eq_lem_14915 p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - aux_decl_293 p a.1.2.1 - aux_decl_293 p a.1.2.2) a.1.2.2
  rw [auxDef_8655, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : AuxStruct4 K (auxDef_2553 2 (m + 1))}

private theorem mem_of_prime_lem_19 [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m) : Q ∈ submoduleDef_85 p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine aux_iff_lem_956.2 fun b hb => ?_
  have h : (aux_sym_8248 p b 0 : ℝ) + aux_sym_8248 p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [aux_lem_15331 p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem le_of_coeff_lem_7 (hiso : ∀ b ∈ Q.support, aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m)
    (aux_sym_8976 : ∀ x : AuxNs1402 p m D i, Q.coeff (auxDef_8655 p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ aux_sym_8248 p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [aux_eq_lem_5002] at hlt
  have h0 := aux_sym_8976 ⟨(auxDef_8846 b 0 0, Fin.tail (auxDef_8846 b 0), Fin.tail (auxDef_8846 b 1)), hlt⟩
  have hc' : N * p ^ m - auxDef_8846 b 0 0 - aux_decl_293 p (Fin.tail (auxDef_8846 b 0)) -
      aux_decl_293 p (Fin.tail (auxDef_8846 b 1)) = auxDef_8846 b 1 0 := by
    rw [aux_eq_lem_5002, aux_eq_lem_5002] at hbt
    omega
  rw [auxDef_8655, aux_eq_lem_16291 b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem mem_of_prime_lem_24 [Fact p.Prime]
    (aux_sym_8976 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ aux_sym_8248 p b 0) : Q ∈ submoduleDef_52 p _ K (aux_sym_5845 {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine aux_iff_lem_1923.2 fun b hb => ?_
  rw [aux_lem_15331 p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [aux_sym_5845, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast aux_sym_8976 b hb

private theorem of_prime_coeff_lem_3 (h_step_206 : primeDef_71) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m)
    (aux_sym_8976 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ aux_sym_8248 p b 0)
    (h_step_52772 : ∀ x : AuxNs6116 p m D i, (aux_sym_7565 p K m (x.1.1.1 + 2) Q).coeff (auxDef_4730 p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : auxDef_4684 p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := aux_lem_6521 (aux_sym_7565 p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (h_step_206 p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with aux_sym_5187 | aux_sym_5187
  · obtain rfl : e = 1 := by omega
    simpa using (h_step_206 p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ aux_sym_8248 p a 0 := by
      rw [← add_mul]
      exact aux_sym_8976 a ha
    have hia := hiso a ha
    rw [← aux_eq_lem_9738] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, auxDef_8846 b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨aux_sym_8248 p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [aux_eq_lem_5002 p b 0] at hlt
    have h0 := h_step_52772 ⟨((e0, s), Fin.tail (auxDef_8846 b 0), Fin.tail (auxDef_8846 b 1)), aux_lt_lem_1179 hs hlt⟩
    have hb1 := aux_eq_lem_5002 p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - aux_decl_293 p (Fin.tail (auxDef_8846 b 1)) =
        auxDef_8846 b 1 0 := by
      omega
    rw [auxDef_4730, aux_eq_lem_16291 b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end AuxNs5696

open AuxNs5696

theorem aux_lem_5627 : auxDef_5790 := by
  intro h_step_40890 hframe h_step_206 p _ K _ _ m q D i N T B' hq hT hm hi h_step_4520
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := aux_sym_6310.aux_ne_zero_lem_853 (k := K)
    (fun a : auxDef_13443 p m N => AuxNs336 p a.1.2.1 + AuxNs336 p a.1.2.2) (aux_sym_217 p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (aux_lt_lem_462 hp.two_le hT)
    (sum_lem_40 h_step_40890 hp.two_le hq hT hm hi h_step_4520) (wittMatrixPrimeDef p K m D i N B')
    (le_of_witt_matrix_lem_2 hframe h_step_206 B')
  have hiso : ∀ v, ∀ b ∈ (aux_decl_784 p K m (B' v) (sumDef_170 p N u)).support,
      aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := aux_lem_6521 (aux_decl_784 p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact aux_eq_lem_13320 ha
  have aux_sym_8976 v := le_of_coeff_lem_7 (hiso v) fun x =>
    (coeff_sum_of_linear_map_lem (aux_decl_784 p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨sumDef_170 p N u, aux_ne_zero_lem_653 hu0,
    mem_of_prime_lem_19 fun b => aux_eq_lem_13320,
    fun v => ⟨mem_of_prime_lem_24 (aux_sym_8976 v), fun e he => ?_⟩⟩
  refine of_prime_coeff_lem_3 h_step_206 (hiso v) (aux_sym_8976 v) (fun x => ?_) he
  exact (coeff_sum_of_linear_map_lem ((aux_sym_7565 p K m (x.1.1.1 + 2)).comp (aux_decl_784 p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end aux_sym_5167.AuxNs2379
