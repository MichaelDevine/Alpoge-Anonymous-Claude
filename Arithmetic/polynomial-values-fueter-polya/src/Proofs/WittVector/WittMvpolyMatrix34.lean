import Proofs.WittVector.WittMvpolyMatrix20

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

noncomputable section
namespace aux_sym_5167.AuxNs2379
namespace WittMvpolyNs25

section Lift
variable (p m : ℕ)

def auxDef_13598 : aux_sym_384 (auxDef_2553 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def auxDef_3590 (l : Fin 3) (v : aux_sym_384 (auxDef_2553 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : aux_sym_87 (auxDef_2553 3 (m + 1)) →+ aux_sym_87 (auxDef_2553 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (aux_decl_227 m)).comp (Finsupp.weight (auxDef_3590 p m 1)) +
    (Finsupp.singleAddHom (auxDef_13598 m)).comp (Finsupp.weight (auxDef_3590 p m 2))

theorem aux_eq_lem_116 (a : aux_sym_87 (auxDef_2553 3 (m + 1))) :
    lift p m a = a + Finsupp.single (aux_decl_227 m) (Finsupp.weight (auxDef_3590 p m 1) a) +
      Finsupp.single (auxDef_13598 m) (Finsupp.weight (auxDef_3590 p m 2) a) := rfl

theorem aux_eq_zero_lem_628 (l : Fin 3) : auxDef_3590 p m l (aux_decl_227 m) = 0 := by simp [auxDef_3590, aux_decl_227]

theorem aux_eq_zero_lem_1245 (l : Fin 3) : auxDef_3590 p m l (auxDef_13598 m) = 0 := by simp [auxDef_3590, auxDef_13598]

theorem aux_ne_lem_123 : aux_decl_227 m ≠ auxDef_13598 m := by
  intro h
  have := congrArg (fun v : aux_sym_384 (auxDef_2553 3 (m + 1)) => v.1.1) h
  simp [aux_decl_227, auxDef_13598] at this

theorem finsupp_eq_lem_5 (l : Fin 3) (a : aux_sym_87 (auxDef_2553 3 (m + 1))) :
    Finsupp.weight (auxDef_3590 p m l) (lift p m a) = Finsupp.weight (auxDef_3590 p m l) a := by
  simp [aux_eq_lem_116, Finsupp.weight_single, aux_eq_zero_lem_628, aux_eq_zero_lem_1245]

theorem aux_injective_lem_7 : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b - Finsupp.single (auxDef_13598 m)
    (Finsupp.weight (auxDef_3590 p m 2) b) - Finsupp.single (aux_decl_227 m) (Finsupp.weight (auxDef_3590 p m 1) b)) ?_
  intro a
  simp only [finsupp_eq_lem_5]
  rw [aux_eq_lem_116, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def algHomDef_134 : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_2553 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem aux_eq_lem_8686 (a : aux_sym_87 (auxDef_2553 3 (m + 1))) (c : K) :
    algHomDef_134 p m K (monomial a c) = monomial (lift p m a) c := by
  simp [MvPolynomial, algHomDef_134, monomial]

theorem coeff_eq_lem_167 (F : AuxStruct4 K (auxDef_2553 3 (m + 1))) (a : aux_sym_87 (auxDef_2553 3 (m + 1))) :
    (algHomDef_134 p m K F).coeff (lift p m a) = F.coeff a := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [aux_eq_lem_8686, coeff_monomial, coeff_monomial]
    simp only [(aux_injective_lem_7 p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem aux_lem_625 (v : aux_sym_384 (auxDef_2553 3 (m + 1))) : algHomDef_134 p m K (X v) =
    X v * X (aux_decl_227 m) ^ auxDef_3590 p m 1 v * X (auxDef_13598 m) ^ auxDef_3590 p m 2 v := by
  rw [X, aux_eq_lem_8686, aux_eq_lem_116, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

end Lift

section Witt
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem coeff_lem_88 {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (aux_sym_3790 p dep K l).coeff j = (if h : j < dep l then X (σ := aux_sym_384 dep) ⟨(l, j), h⟩ else 0 : AuxStruct4 K dep) := rfl

theorem witt_ring_hom_eq_lem_4 : WittVector.map (algHomDef_134 p m K : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_2553 3 (m + 1)))
    (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0) = aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0 := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, coeff_lem_88]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    erw [aux_lem_625]
    simp [auxDef_3590]
  · simp [h]

theorem witt_ring_hom_lem_5 : WittVector.map (algHomDef_134 p m K : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_2553 3 (m + 1)))
    (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (aux_decl_227 m)) * aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, aux_sym_6310.witt_coeff_eq_lem_31]
  simp only [coeff_lem_88, aux_sym_6310.aux_sym_3211, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [aux_lem_625]
    simp [auxDef_3590, aux_decl_227]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [aux_lem_625]
      simp [auxDef_3590, hj.ne', mul_comm]
    · simp [h, hj.ne']

theorem witt_ring_hom_lem_27 : WittVector.map (algHomDef_134 p m K : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_2553 3 (m + 1)))
    (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (auxDef_13598 m)) * aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, aux_sym_6310.witt_coeff_eq_lem_31]
  simp only [coeff_lem_88, aux_sym_6310.aux_sym_3211, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [aux_lem_625]
    simp [auxDef_3590, auxDef_13598]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [aux_lem_625]
      simp [auxDef_3590, hj.ne', mul_comm]
    · simp [h, hj.ne']

end Witt

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

def wittCoeffDef_13 (f : ℕ) : WittVector p (AuxStruct4 K (auxDef_2553 3 (m + 1))) :=
  aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1).coeff * aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2).coeff ^ f

def coeffDef_8 (e f : ℕ) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) : AuxStruct4 K (auxDef_2553 3 (m + 1)) :=
  if v.1.1 = 0 then (if v.1.2 = 0 then X (aux_decl_227 m) ^ e * X (auxDef_13598 m) else (wittCoeffDef_13 p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem coeff_eq_lem_110 (f : ℕ) : (wittCoeffDef_13 p m K f).coeff 0 = 1 := by
  simp [wittCoeffDef_13, WittVector.mul_coeff_zero, aux_sym_6310.WittMvpolyNs24.aux_sym_1579, aux_sym_6310.aux_sym_3211]

theorem witt_coeff_lem_6 (e f : ℕ) :
    WittVector.truncate (m + 1) (aux_sym_6310.aux_sym_3211 p fun i =>
      aeval (coeffDef_8 p m K e f) ((aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (wittCoeffDef_13 p m K f) := by
  refine aux_sym_6310.witt_coeff_iff_lem_4.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | aux_sym_8999
  · simp [aux_sym_6310.aux_sym_3211, coeff_eq_lem_110]
  · have aux_sym_6739 : i < m + 1 := by omega
    simp only [aux_sym_6310.aux_sym_3211, WittVector.coeff_mk, aux_sym_8999.ne', ite_false, coeff_lem_88, aux_sym_6739, dite_true]
    erw [aeval_X]
    simp [coeffDef_8, aux_sym_8999.ne']

theorem witt_coeff_lem_17 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (aux_decl_227 m)) *
      aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1).coeff) ^ e * (WittVector.teichmuller p (X (auxDef_13598 m)) *
        aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (aux_decl_227 m) ^ e * X (auxDef_13598 m)) *
        wittCoeffDef_13 p m K f ^ e) := by
  set a := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (aux_decl_227 m) : AuxStruct4 K (auxDef_2553 3 (m + 1))))
  set b := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (auxDef_13598 m) : AuxStruct4 K (auxDef_2553 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2).coeff)
  have h1 : (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by simp [aux_sym_6310.aux_sym_3211]
  have h2 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [aux_sym_6310.WittMvpolyNs24.witt_eq_of_coeff_lem_4 h1, hef, ← aux_sym_6310.WittMvpolyNs24.witt_eq_of_coeff_lem_4 h1 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [h2]
    _ = _ := by simp only [a, b, c, d, wittCoeffDef_13, map_mul, map_pow]; ring

theorem aeval_lem_47 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (algHomDef_134 p m K).comp (ev K _ (aux_sym_2671 p K m e)) =
      (aeval (coeffDef_8 p m K e f)).comp (aux_sym_7565 p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, aux_sym_7565, aux_sym_2671, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have e1 := WittVector.map_coeff (algHomDef_134 p m K : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* AuxStruct4 K (auxDef_2553 3 (m + 1)))
      (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2) j
    have e2 := WittVector.map_coeff ((aeval (coeffDef_8 p m K e f) : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_2553 3 (m + 1))) :
      AuxStruct4 K (auxDef_2553 2 (m + 1)) →+* AuxStruct4 K (auxDef_2553 3 (m + 1)))
      (WittVector.teichmuller p ((aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff 0) *
        aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff ^ e) j
    have h0 : aeval (coeffDef_8 p m K e f) ((aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff 0) = X (aux_decl_227 m) ^ e * X (auxDef_13598 m) := by
      rw [coeff_lem_88]
      simp only [show 0 < auxDef_2553 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      erw [aeval_X]
      simp [coeffDef_8]
    simp only [RingHom.coe_coe] at e1 e2
    rw [← e1, ← e2, map_mul, map_pow, witt_ring_hom_lem_5, witt_ring_hom_lem_27, map_mul, map_pow, WittVector.map_teichmuller,
      aux_sym_6310.witt_eq_of_ring_hom_lem]
    refine aux_sym_6310.witt_coeff_iff_lem_4.1 ?_ j (Nat.lt_succ_iff.mp hjm)
    rw [witt_coeff_lem_17 p m K e f hef]
    simp only [RingHom.coe_coe, h0]
    simp only [map_mul, map_pow, witt_coeff_lem_6]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_lem_88]
    simp only [show j < auxDef_2553 3 (m + 1) 0 from hjm, dite_true]
    erw [aux_lem_625, aeval_X]
    simp [auxDef_3590, coeffDef_8]

end Locus

section Weight
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem finsupp_eq_lem_112 {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a = (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def auxDef_13120 : aux_sym_384 (auxDef_2553 3 (m + 1)) → ℤ := fun v => (auxDef_3590 p m 1 v : ℤ) - if v = aux_decl_227 m then 1 else 0

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_529 (v : aux_sym_384 (auxDef_2553 3 (m + 1))) :
    auxDef_13120 p m v = if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = aux_decl_227 m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [auxDef_13120, auxDef_3590, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem finsupp_eq_lem_51 (a : aux_sym_87 (auxDef_2553 3 (m + 1))) :
    Finsupp.weight (auxDef_13120 p m) (lift p m a) = -(a (aux_decl_227 m) : ℤ) := by
  unfold auxDef_13120
  rw [finsupp_eq_lem_112, finsupp_eq_lem_5, aux_eq_lem_116]
  simp [(aux_ne_lem_123 m).symm]

def auxDef_6143 : aux_sym_384 (auxDef_2553 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def auxDef_4189 (e : ℕ) : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = auxDef_6143 m then (e + 1 : ℤ) else 0

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_57 (e : ℕ) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
    auxDef_4189 p m e v = if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = auxDef_6143 m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [auxDef_4189, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem finsupp_eq_lem_53 (e : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    Finsupp.weight (auxDef_4189 p m e) a = (aux_sym_8248 p a 0 : ℤ) - a (auxDef_6143 m) * (e + 1) := by
  unfold auxDef_4189
  rw [finsupp_eq_lem_112]
  rfl

theorem aux_lem_32653 (f : ℕ) : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)) 1 m (wittCoeffDef_13 p m K f) := by
  have hA : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)) 1 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [aux_sym_6310.aux_sym_3211, WittVector.coeff_mk, ite_true]
      exact aux_sym_6310.aux_mono_lem_153 _ (by norm_num) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [aux_sym_6310.aux_sym_3211, WittVector.coeff_mk, hj0.ne', ite_false, coeff_lem_88,
        show j < auxDef_2553 3 (m + 1) 1 from hjm, dite_true]
      convert aux_sym_6310.aux_mem_lem_2527 (R := K) (auxDef_13120 p m) (⟨(1, j), hjm⟩ : aux_sym_384 (auxDef_2553 3 (m + 1))) using 2
      rw [aux_eq_zero_lem_529 p m ⟨(1,        j), hjm⟩]
      simp [hj0.ne']
  have hB : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)) 0 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [aux_sym_6310.aux_sym_3211] using (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [aux_sym_6310.aux_sym_3211, WittVector.coeff_mk, hj0.ne', ite_false, coeff_lem_88,
        show j < auxDef_2553 3 (m + 1) 2 from hjm, dite_true]
      convert aux_sym_6310.aux_mem_lem_2527 (R := K) (auxDef_13120 p m) (⟨(2, j), hjm⟩ : aux_sym_384 (auxDef_2553 3 (m + 1))) using 2
      rw [aux_eq_zero_lem_529 p m ⟨(2,        j), hjm⟩]
      simp
  exact (hA.mul (hB.pow f)).aux_lem_439 (by ring)

theorem aux_mem_lem_702 (e f : ℕ) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) :
    coeffDef_8 p m K e f v ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)).F (auxDef_4189 p m e v) := by
  rw [aux_eq_zero_lem_57]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)).mul
        (aux_sym_6310.aux_sym_6440.pow _ (aux_sym_6310.aux_mem_lem_2527 (R := K) (auxDef_13120 p m) (aux_decl_227 m)) e)
        (aux_sym_6310.aux_mem_lem_2527 (R := K) (auxDef_13120 p m) (auxDef_13598 m))
      convert h using 2
      · rw [aux_eq_zero_lem_529 p m (aux_decl_227 m), aux_eq_zero_lem_529 p m (auxDef_13598 m)]
        simp [h0, hj, aux_decl_227, auxDef_13598]
      · simp [coeffDef_8, h0, hj]
    · convert aux_lem_32653 p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [coeffDef_8, h0, hj]
  · convert aux_sym_6310.aux_mem_lem_2527 (R := K) (auxDef_13120 p m) (⟨(0, v.1.2), v.2⟩ : aux_sym_384 (auxDef_2553 3 (m + 1))) using 2
    · rw [aux_eq_zero_lem_529 p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [coeffDef_8, h0]

theorem aux_mem_lem_2452 (e f g : ℕ) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) (hQ : auxDef_4684 p K m e g Q) :
    aeval (coeffDef_8 p m K e f) (aux_sym_7565 p K m e Q) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)).F (-(g : ℤ)) := by
  refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ (aux_sym_6310.aux_mono_lem_153 _) (fun c => ?_) (auxDef_4189 p m e) _ _ _
    (fun v _ => aux_mem_lem_702 p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using aux_sym_6310.aux_mem_lem_2219 (R := K) (auxDef_13120 p m) c
  · have h := hQ a ha
    rw [finsupp_eq_lem_53]
    change g + aux_sym_8248 p a 0 ≤ (e + 1) * a (auxDef_6143 m) at h
    zify at h
    linarith

end Weight

end WittMvpolyNs25

open WittMvpolyNs25 in
theorem aux_lem_12504 : primeDef_87 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hef : e * ((e : ZMod (p ^ m))⁻¹).val % p ^ m = 1 % p ^ m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one e hcop
  set F := ev K _ (aux_sym_2671 p K m e) Q with hF
  have hmem : algHomDef_134 p m K F ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (auxDef_13120 p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (aeval_lem_47 p m K e _ hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact aux_mem_lem_2452 p m K e _ g Q hQ
  have aux_sym_1561 : ∀ a ∈ F.support, g ≤ a (aux_decl_227 m) := by
    intro a ha
    have h1 : lift p m a ∈ (algHomDef_134 p m K F).support := by
      rw [mem_support_iff, coeff_eq_lem_167]
      exact mem_support_iff.1 ha
    have h2 := (aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hmem) _ h1
    rw [finsupp_eq_lem_51] at h2
    omega
  rw [as_sum F]
  refine Finset.dvd_sum fun a ha => ⟨monomial (a - Finsupp.single (aux_decl_227 m) g) (F.coeff a), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (aux_sym_1561 a ha))]

end aux_sym_5167.AuxNs2379
