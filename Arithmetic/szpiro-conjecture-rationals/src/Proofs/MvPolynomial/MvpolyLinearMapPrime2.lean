import Proofs.WittVector.WittMvpolyMatrix20

open MvPolynomial
open scoped ENNReal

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

theorem aux_eq_lem_11298 {b b' : aux_sym_87 (auxDef_2553 2 (m + 1))} (h : ∀ l, auxDef_8846 b l = auxDef_8846 b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem aux_eq_lem_13146 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    b = finsuppDef_37 (auxDef_8846 b 0 0) (Fin.tail (auxDef_8846 b 0)) (auxDef_8846 b 1 0) (Fin.tail (auxDef_8846 b 1)) := by
  refine aux_eq_lem_11298 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (auxDef_8846 b 0)).symm
  · exact (Fin.cons_self_tail (auxDef_8846 b 1)).symm

theorem aux_lem_11979 {M : Type*} [AddCommMonoid M] (w : aux_sym_384 (auxDef_2553 2 (m + 1)) → M) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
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
    aux_sym_8248 p (finsuppDef_37 c α c' α') 0 = c + aux_decl_293 p α ∧ aux_sym_8248 p (finsuppDef_37 c α c' α') 1 = c' + aux_decl_293 p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [aux_eq_lem_5002, aux_eq_lem_2744, aux_eq_lem_6229, Fin.cons_zero, Fin.tail_cons]

theorem aux_eq_lem_11130 (p : ℕ) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    finsuppDef_17 p m b = AuxNs336 p (Fin.tail (auxDef_8846 b 0)) + AuxNs336 p (Fin.tail (auxDef_8846 b 1)) := by
  rw [finsuppDef_17, aux_lem_11979, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [AuxNs336, Fin.tail, aux_sym_271, mul_comm]

theorem aux_eq_lem_15733 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    finsuppDef_17 p m (finsuppDef_37 c α c' α') = AuxNs336 p α + AuxNs336 p α' := by
  rw [aux_eq_lem_11130, aux_eq_lem_2744, aux_eq_lem_6229, Fin.tail_cons, Fin.tail_cons]

theorem aux_lem_15331 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    aux_sym_377 p ω b = (ω 0 * aux_sym_8248 p b 0 + ω 1 * aux_sym_8248 p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [aux_sym_377, aux_lem_11979, sum_eq_lem_171, sum_eq_lem_171, Fin.sum_univ_two]
  simp only [aux_sym_3308, auxDef_2553, aux_sym_271, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem aux_eq_lem_9738 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) : auxDef_8846 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [auxDef_8846, aux_sym_271]

theorem aux_eq_lem_16291 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) {c c' : ℕ} (hc : c = auxDef_8846 b 0 0) (hc' : c' = auxDef_8846 b 1 0) :
    finsuppDef_37 c (Fin.tail (auxDef_8846 b 0)) c' (Fin.tail (auxDef_8846 b 1)) = b := by
  subst hc hc'
  exact (aux_eq_lem_13146 b).symm

theorem aux_lt_lem_1179 {aux_sym_7644 aux_sym_6129 c s u e0 : ℕ} (hcs : c = aux_sym_7644 + aux_sym_6129 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * aux_sym_7644 + (c + u)) : aux_sym_7644 + (e0 + 2) * (aux_sym_6129 + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem coeff_sum_of_linear_map_lem {A : Type*} (f : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep) (u : A →₀ K) (g : A → aux_sym_87 dep) (b : aux_sym_87 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem aux_lem_6521 (f : AuxStruct4 K dep →ₗ[K] AuxStruct4 K dep) (Q : AuxStruct4 K dep) {b : aux_sym_87 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at aux_sym_8036
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul aux_sym_8036)⟩

end Linear

end AuxNs5696

open AuxNs5696

theorem aux_lem_5627 : auxDef_5790 := by
  intro count frame aux_sym_3483 p _ K _ _ m q D i N T B' hq hT hm hi aux_sym_7415
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < aux_sym_177 p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : aux_sym_177 p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let h_step_47884 : auxDef_13443 p m N → aux_sym_87 (auxDef_2553 2 (m + 1)) := fun a =>
    finsuppDef_37 a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - aux_decl_293 p a.1.2.1 - aux_decl_293 p a.1.2.2) a.1.2.2
  let M : Fin q × (AuxNs1402 p m D i ⊕ AuxNs6116 p m D i) → auxDef_13443 p m N → K := fun c a =>
    Sum.elim
      (fun x => (aux_decl_784 p K m (B' c.1) (monomial (h_step_47884 a) 1)).coeff
        (finsuppDef_37 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - aux_decl_293 p x.1.2.1 - aux_decl_293 p x.1.2.2) x.1.2.2))
      (fun x => (aux_sym_7565 p K m (x.1.1.1 + 2) (aux_decl_784 p K m (B' c.1) (monomial (h_step_47884 a) 1))).coeff
        (finsuppDef_37 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - aux_decl_293 p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (AuxNs1402 p m D i ⊕ AuxNs6116 p m D i) → ℕ := fun c =>
    Sum.elim (fun x => AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) (fun x => AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) c.2
  have h_step_40890 : ∑' c, aux_sym_177 p m T ^ level c <
      ∑' a : auxDef_13443 p m N, aux_sym_177 p m T ^ (AuxNs336 p a.1.2.1 + AuxNs336 p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi aux_sym_7415)
    have hs : ∀ v : Fin q, ∑' s : AuxNs1402 p m D i ⊕ AuxNs6116 p m D i, aux_sym_177 p m T ^ level (v, s) =
        ∑' x : AuxNs1402 p m D i, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) +
          ∑' x : AuxNs6116 p m D i, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ AuxNs336 p a.1.2.1 + AuxNs336 p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (h_step_47884 a) _ hb).2
      show AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2 ≤ _
      simpa only [h_step_47884, aux_eq_lem_15733] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := aux_lem_6521 (aux_sym_7565 p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((aux_sym_3483 p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (h_step_47884 a) b' hb').2
      show AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2 ≤ _
      simpa only [h_step_47884, aux_eq_lem_15733] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := aux_sym_6310.aux_ne_zero_lem_853 (k := K) (fun a : auxDef_13443 p m N => AuxNs336 p a.1.2.1 + AuxNs336 p a.1.2.2)
    level hy0 hy1 h_step_40890 M hM
  set P : AuxStruct4 K (auxDef_2553 2 (m + 1)) := u.sum fun a t => monomial (h_step_47884 a) t with hP
  have hcoeff : ∀ (f : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₗ[K] AuxStruct4 K (auxDef_2553 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (h_step_47884 a) 1)).coeff b :=
    fun f b => coeff_sum_of_linear_map_lem f u h_step_47884 b
  have aux_sym_8976 : ∀ v (x : AuxNs1402 p m D i),
      (aux_decl_784 p K m (B' v) P).coeff
        (finsuppDef_37 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - aux_decl_293 p x.1.2.1 - aux_decl_293 p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (aux_decl_784 p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have h_step_52772 : ∀ v (x : AuxNs6116 p m D i),
      (aux_sym_7565 p K m (x.1.1.1 + 2) (aux_decl_784 p K m (B' v) P)).coeff
        (finsuppDef_37 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - aux_decl_293 p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((aux_sym_7565 p K m (x.1.1.1 + 2)).comp (aux_decl_784 p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have h_step_13493 : Function.Injective h_step_47884 := by
    intro a a' h
    have h0 := congrArg (fun b => auxDef_8846 b 0) h
    have h1 := congrArg (fun b => auxDef_8846 b 1) h
    simp only [h_step_47884, aux_eq_lem_2744, aux_eq_lem_6229, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have h_step_10331 : ∀ b ∈ P.support, ∃ a, b = h_step_47884 a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra aux_sym_8036
    simp [coeff_monomial, Ne.symm aux_sym_8036] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (h_step_47884 a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ aux_sym_8036
      simp [coeff_monomial, h_step_13493.ne aux_sym_8036]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := h_step_10331 b hb
    obtain ⟨h0, h1⟩ := aux_eq_lem_14915 p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - aux_decl_293 p a.1.2.1 - aux_decl_293 p a.1.2.2) a.1.2.2
    simp only [h_step_47884]
    rw [h0, h1]
    have := a.2
    omega
  have h_step_34700 : ∀ v, ∀ b ∈ (aux_decl_784 p K m (B' v) P).support, aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := aux_lem_6521 (aux_decl_784 p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have h_step_21386 : ∀ v, ∀ b ∈ (aux_decl_784 p K m (B' v) P).support, (D + i) * p ^ m ≤ aux_sym_8248 p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := h_step_34700 v b hb
    rw [aux_eq_lem_5002] at hlt
    have h0 := aux_sym_8976 v ⟨(auxDef_8846 b 0 0, Fin.tail (auxDef_8846 b 0), Fin.tail (auxDef_8846 b 1)), hlt⟩
    have hc' : N * p ^ m - auxDef_8846 b 0 0 - aux_decl_293 p (Fin.tail (auxDef_8846 b 0)) - aux_decl_293 p (Fin.tail (auxDef_8846 b 1)) = auxDef_8846 b 1 0 := by
      rw [aux_eq_lem_5002, aux_eq_lem_5002] at hbt
      omega
    rw [aux_eq_lem_16291 b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [submoduleDef_85, mem_restrictSupport_iff]
    intro b hb
    have h' : (aux_sym_8248 p b 0 : ℝ) + aux_sym_8248 p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show aux_sym_377 p 1 b = N
    rw [aux_lem_15331 p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [submoduleDef_52, mem_restrictSupport_iff]
    intro b hb
    have h := h_step_21386 v b (Finset.mem_coe.1 hb)
    show _ ≤ aux_sym_377 p (aux_sym_5845 {0}) b
    rw [aux_lem_15331 p hp0, le_div_iff₀ (by positivity)]
    simp [aux_sym_5845]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := aux_lem_6521 (aux_sym_7565 p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (aux_sym_3483 p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with aux_sym_5187 | aux_sym_5187
    · obtain rfl : e = 1 := by omega
      simpa using (aux_sym_3483 p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ aux_sym_8248 p a 0 := by
        rw [← add_mul]
        exact h_step_21386 v a ha
      have hia := h_step_34700 v a ha
      rw [← aux_eq_lem_9738] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, auxDef_8846 b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨aux_sym_8248 p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [aux_eq_lem_5002 p b 0] at hlt
      have aux_sym_7039 := aux_lt_lem_1179 hs hlt
      have h0 := h_step_52772 v ⟨((e0, s), Fin.tail (auxDef_8846 b 0), Fin.tail (auxDef_8846 b 1)), aux_sym_7039⟩
      dsimp only at h0
      have hb1 := aux_eq_lem_5002 p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - aux_decl_293 p (Fin.tail (auxDef_8846 b 1)) = auxDef_8846 b 1 0 := by
        omega
      rw [aux_eq_lem_16291 b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end aux_sym_5167.AuxNs2379
