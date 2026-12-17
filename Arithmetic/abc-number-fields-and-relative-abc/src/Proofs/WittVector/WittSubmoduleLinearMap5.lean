import Proofs.General.AuxLemmas1373

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256 aux_sym_5167.aux_sym_10058

namespace AuxNs2325

section Witt
variable {A : Type} [CommRing A]

private def auxDef_3856 (A : Type) [CommRing A] : aux_sym_3974 A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem aux_eq_lem_6031 (t : A) : auxDef_3856 A (aux_sym_1028 t) = t := by simp [auxDef_3856, aux_sym_1028]

private theorem aux_eq_lem_1791 {B : Type} [AddCommGroup B] (f g : aux_sym_3974 A →+ B)
    (h : ∀ t, f (aux_sym_1028 t) = g (aux_sym_1028 t))
    (χ : aux_sym_3974 A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def idealDef_37 (A : Type) [CommRing A] : A →+ aux_sym_3974 A ⧸ aux_sym_407 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (aux_sym_1028 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact aux_mem_lem_1796 s t

private theorem aux_mem_lem_1001 {χ : aux_sym_3974 A} (h : auxDef_3856 A χ = 0) : χ ∈ aux_sym_407 A := by
  have key : Ideal.Quotient.mk (aux_sym_407 A) χ = idealDef_37 A (auxDef_3856 A χ) :=
    aux_eq_lem_1791 (Ideal.Quotient.mk (aux_sym_407 A) : aux_sym_3974 A →+ aux_sym_3974 A ⧸ aux_sym_407 A)
      ((idealDef_37 A).comp (auxDef_3856 A : aux_sym_3974 A →+ A)) (fun t => by
        change Ideal.Quotient.mk (aux_sym_407 A) (aux_sym_1028 t) = idealDef_37 A (auxDef_3856 A (aux_sym_1028 t))
        rw [aux_eq_lem_6031]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem aux_mem_lem_2704 : (p : aux_sym_3974 A) ∈ aux_sym_407 A :=
  aux_mem_lem_1001 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_le_lem_46 : aux_sym_407 A ≤ aux_sym_407 A * aux_sym_407 A ⊔ Ideal.span {(p : aux_sym_3974 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (aux_sym_1028 a) (aux_sym_1028 b)
  obtain ⟨v, aux_sym_6589⟩ := exists_add_pow_prime_eq hp (aux_sym_180 a b) (aux_sym_1028 (a + b))
  have hsum : aux_sym_180 a b + aux_sym_1028 (a + b) = aux_sym_1028 a + aux_sym_1028 b := by rw [aux_sym_180, sub_add_cancel]
  have key : aux_sym_180 (frobenius A p a) (frobenius A p b) =
      aux_sym_180 a b ^ p + p * (aux_sym_180 a b * aux_sym_1028 (a + b) * v - aux_sym_1028 a * aux_sym_1028 b * u) := by
    rw [aux_sym_180, ← map_add]
    simp only [frobenius_def, aux_eq_lem_6564]
    rw [hsum] at aux_sym_6589
    linear_combination aux_sym_6589 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (aux_mem_lem_1796 a b) p)

private theorem ideal_le_lem_9 (n : ℕ) : aux_sym_407 A ≤ aux_sym_407 A ^ n ⊔ Ideal.span {(p : aux_sym_3974 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_le_lem_46 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem coeff_eq_lem_98 (χ : aux_sym_3974 A) : (aux_sym_153 p A χ).coeff 0 = auxDef_3856 A χ :=
  aux_eq_lem_1791 ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (aux_sym_153 p A : aux_sym_3974 A →+ WittVector p A)) (auxDef_3856 A : aux_sym_3974 A →+ A) (fun t => by
      change (aux_sym_153 p A (aux_sym_1028 t)).coeff 0 = auxDef_3856 A (aux_sym_1028 t)
      rw [witt_eq_of_prime_lem_2, aux_eq_lem_6031, WittVector.teichmuller_coeff_zero]) χ

private theorem witt_lem_11 {n : ℕ} {χ : aux_sym_3974 A} (h : χ ∈ aux_sym_407 A ^ n) :
    (p : WittVector p A) ^ n ∣ aux_sym_153 p A χ := by
  have h₁ : (aux_sym_407 A).map (aux_sym_153 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        coeff_eq_lem_98]
    simp [aux_sym_180, aux_eq_lem_6031]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem mem_of_witt_lem_22 {n : ℕ} {χ : aux_sym_3974 A} (h : (p : WittVector p A) ^ n ∣ aux_sym_153 p A χ) :
    χ ∈ aux_sym_407 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ aux_sym_407 A := by
      refine aux_mem_lem_1001 ?_
      rw [← coeff_eq_lem_98 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_lem_9 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (witt_lem_11 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : aux_sym_153 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (aux_mem_lem_2704 p)

end Witt

section Swap
variable {p m : ℕ}

def auxDef_14187 (a b : ℕ) : aux_sym_2902 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem aux_lem_12534 (a b : ℕ) (v : aux_sym_7019 p m) (l : ℕ) : (auxDef_14187 a b : aux_sym_2902 p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem aux_eq_lem_797 (a b l : ℕ) : (auxDef_14187 a b : aux_sym_2902 p m).1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem aux_iff_lem_1103 (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem aux_eq_lem_8901 (v : aux_sym_7019 p m) : (auxDef_14187 a b : aux_sym_2902 p m).1 v 0 = v 0 := by
  rw [aux_lem_12534, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem aux_eq_lem_7894 : (auxDef_14187 a b : aux_sym_2902 p m).1 (aux_sym_253 0) = aux_sym_253 0 := by
  rw [aux_eq_lem_797, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem aux_eq_lem_6124 (u : aux_sym_7019 p m) :
    auxDef_14187 a b * aux_sym_6009 0 u = aux_sym_6009 0 ((auxDef_14187 a b : aux_sym_2902 p m).1 u) * auxDef_14187 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (auxDef_14187 a b : aux_sym_2902 p m).1 (u.erase 0) = ((auxDef_14187 a b : aux_sym_2902 p m).1 u).erase 0 := by
    ext l
    rw [aux_lem_12534, Finsupp.erase_apply, Finsupp.erase_apply, aux_lem_12534]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((aux_iff_lem_1103 ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (aux_iff_lem_1103 ha hb l).1 hl)]
  rw [aux_eq_lem_14912, aux_eq_lem_14912, map_add, map_smul, e, aux_eq_lem_8901 ha hb]

theorem finsupp_lem_6 : AuxNs1569 (auxDef_14187 a b : aux_sym_2902 p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (auxDef_14187 a b : aux_sym_2902 p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [aux_sym_192, finsuppDef_46, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (aux_iff_lem_1103 ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (aux_iff_lem_1103 ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section AuxNs4456
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem aux_lem_6497 (u : aux_sym_7019 p m) (D : ℕ) (t : aux_sym_7932 p) :
    X.a (auxDef_14187 a b) * X.aux_sym_9676 0 u D t =
        X.aux_sym_9676 0 ((auxDef_14187 a b : aux_sym_2902 p m).1 u) D t * X.a (auxDef_14187 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [AuxNs2134.aux_sym_10530, AuxNs2134.aux_sym_10530, mul_one, one_mul]
  · have c := SubmodulePrimeNs.aux_lem_5383 X (finsupp_lem_6 (p := p) (m := m) ha hb) D t
    have hS : X.a (auxDef_14187 a b) * X.a (aux_sym_6009 0 u) =
        X.a (aux_sym_6009 0 ((auxDef_14187 a b : aux_sym_2902 p m).1 u)) * X.a (auxDef_14187 a b) := by
      rw [← map_mul, ← map_mul, aux_eq_lem_6124 ha hb]
    rw [AuxNs2134.aux_sym_9676, AuxNs2134.aux_sym_9676, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (auxDef_14187 a b)
    set T := auxDef_4375 ((X.aux_sym_1545 0).tor p D t)
    have aux_sym_10075 : A * T = T * A := c.eq
    have h_step_21109 : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (aux_sym_6009 0 u) * T) = (A * T⁻¹) * X.a (aux_sym_6009 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (aux_sym_6009 0 u)) * T := by rw [h_step_21109]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (aux_sym_6009 0 ((auxDef_14187 a b : aux_sym_2902 p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (aux_sym_6009 0 ((auxDef_14187 a b : aux_sym_2902 p m).1 u)) * T * A := by
        rw [aux_sym_10075]; simp only [mul_assoc]

theorem of_list_lem_54 (D : ℕ) (w : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.a (auxDef_14187 a b) * X.aux_sym_10449 D w =
      X.aux_sym_10449 D (w.map fun l => ((auxDef_14187 a b : aux_sym_2902 p m).1 l.1, l.2)) * X.a (auxDef_14187 a b) := by
  induction w with
  | nil => simp [AuxNs2134.aux_sym_10449]
  | cons l w ih =>
    simp only [AuxNs2134.aux_sym_10449, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, aux_lem_6497 X ha hb, mul_assoc, ih, mul_assoc]

theorem aux_eq_lem_11959 : X.a (auxDef_14187 a b) • X.ζ (aux_sym_251 (aux_sym_253 0)) = X.ζ (aux_sym_251 (aux_sym_253 0)) := by
  rw [X.aux_eq_lem_3935 _ (aux_lem_27813 _), aux_eq_lem_11027, aux_eq_lem_7894 ha hb]

theorem aux_eq_lem_13009 (w : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.a (auxDef_14187 a b) • X.aux_decl_298 w D i = X.aux_decl_298
        (w.map fun l => ((auxDef_14187 a b : aux_sym_2902 p m).1 l.1, l.2)) D i := by
  rw [AuxNs2134.aux_decl_298, AuxNs2134.aux_decl_298, AuxNs2134.aux_sym_9569, AuxNs2134.aux_sym_9569, ← mul_smul, of_list_lem_54 X ha hb, mul_smul,
      aux_eq_lem_11959 X ha hb]
  simp [AuxNs2790.at, List.map_map, Function.comp_def]

omit ha hb in
theorem finsupp_lem_41 (w : AuxNs2790 p m ι) :
    aux_sym_98 (w.map fun l => ((auxDef_14187 a b : aux_sym_2902 p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (auxDef_14187 a b : aux_sym_2902 p m).1.toLinearMap.toAddMonoidHom
          (aux_sym_98 w) := by
  induction w with
  | nil => simp [aux_sym_98]
  | cons l w ih =>
    rw [List.map_cons, finsupp_eq_lem_88, finsupp_eq_lem_88, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem finsupp_lem_29 (x : AuxNs54 p m ι) :
    AuxNs2139 p (fun D i => X.a (auxDef_14187 a b) • X.aux_sym_3843 x D i)
      (X.aux_sym_3843 (Finsupp.mapRange.addMonoidHom
          (auxDef_14187 a b : aux_sym_2902 p m).1.toLinearMap.toAddMonoidHom x)) :=
  (AuxNs2139.aux_lem_439 fun D i => by rw [AuxNs2134.aux_sym_3843, aux_eq_lem_13009 X ha hb]).trans
    ((X.aux_lem_13772 _).trans (AuxNs2139.aux_lem_439 fun D i => by rw [finsupp_lem_41, aux_eq_lem_10573]))
end AuxNs4456

theorem of_prime_lem_115 {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : aux_sym_3974 (ι → aux_sym_7932 p)} (hδ : δ ∈ aux_sym_407 (ι → aux_sym_7932 p) ^ (m + 1)) :
    AuxNs2139 p (X.aux_sym_3843 (aux_sym_10448 δ (aux_sym_253 a))) (X.aux_sym_3843 (0 : AuxNs54 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (auxDef_14187 1 a : aux_sym_2902 p m).1.toLinearMap.toAddMonoidHom
      (aux_sym_10448 δ (aux_sym_253 1)) =
      aux_sym_10448 δ (aux_sym_253 a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, coeff_eq_lem_30, coeff_eq_lem_30]
    change (auxDef_14187 1 a : aux_sym_2902 p m).1 (δ.coeff t • aux_sym_253 1) = _
    rw [map_zsmul, aux_eq_lem_797, Equiv.swap_apply_left]
  have h₁ := (X.aux_lem_12846 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (auxDef_14187 1 a)
  rw [aux_lem_18898] at h₁
  have h₂ := finsupp_lem_29 X one_ne_zero ha (aux_sym_10448 δ (aux_sym_253 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (AuxNs2139.aux_lem_439 fun D i => ?_))
  rw [AuxNs2134.aux_eq_lem_6391, aux_eq_lem_11959 X one_ne_zero ha]

section aux_sym_8238
variable {p m : ℕ} [Fact p.Prime]

def auxDef_3298 (p : ℕ) [Fact p.Prime] : aux_sym_7932 p →+* (ℕ → aux_sym_7932 p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (aux_sym_7932 p) p i).symm : aux_sym_7932 p ≃+* aux_sym_7932 p).toRingHom

def listDef_62 (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : AuxNs2790 p m ℕ := u.map fun l => (l.1, auxDef_3298 p l.2)

theorem eq_of_list_lem_83 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) (D : ℕ)
    (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D (listDef_31 D u) = X.aux_decl_298 (listDef_62 u) D D := by
  simp only [AuxNs2134.aux_decl_298, AuxNs2790.at, listDef_62, listDef_31, List.map_map, Function.comp_def]
  rfl

def listSumDef_6 (a : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : aux_sym_3974 (ℕ → aux_sym_7932 p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • aux_sym_1028 (auxDef_3298 p l.2)).sum

theorem sum_eq_of_finset_lem_150 (S : Finset ℕ) (w : aux_sym_7019 p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (aux_sym_253 a : aux_sym_7019 p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem sum_eq_of_finset_list_lem (S : Finset ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    aux_sym_98 (listDef_62 u) = ∑ a ∈ S, aux_sym_10448 (listSumDef_6 a u) (aux_sym_253 a) := by
  induction u with
  | nil => simp [listDef_62, aux_sym_98, listSumDef_6, aux_lem_18898]
  | cons l u ih =>
    have e : listDef_62 (l :: u) = (l.1, auxDef_3298 p l.2) :: listDef_62 u := rfl
    rw [e, finsupp_eq_lem_88, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [listSumDef_6, List.map_cons, List.sum_cons, aux_lem_6893, Finset.sum_add_distrib, finsupp_eq_lem_105]
    rw [← Finsupp.single_finsetSum, sum_eq_of_finset_lem_150 S l.1 (hS l List.mem_cons_self)]

theorem witt_eq_of_list_lem (a : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_sym_153 p (ℕ → aux_sym_7932 p) (listSumDef_6 a u) = WittVector.map (auxDef_3298 p) (wittListSumDef u a) := by
  induction u with
  | nil => simp [listSumDef_6, wittListSumDef]
  | cons l u ih =>
    have e : wittListSumDef (l :: u) = WittVector.teichmuller p l.2 • auxDef_546 l.1 + wittListSumDef u := by
      simp [wittListSumDef]
    simp only [listSumDef_6, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, witt_eq_of_prime_lem_2, Finsupp.smul_apply, auxDef_546,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end aux_sym_8238

private theorem of_prime_lem_128 (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → aux_sym_7932 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := aux_sym_7932 p) (p := p)).comp_left⟩

theorem mem_of_prime_list_lem_3 {p m : ℕ} [Fact p.Prime] {u u' : List (aux_sym_7019 p m × aux_sym_7932 p)}
    (h : (wittListSumDef u).aux_decl_141 (m + 1) (wittListSumDef u')) (a : ℕ) :
    listSumDef_6 a u - listSumDef_6 a u' ∈ aux_sym_407 (ℕ → aux_sym_7932 p) ^ (m + 1) := by
  have := of_prime_lem_128 p
  refine mem_of_witt_lem_22 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (auxDef_3298 p) c, ?_⟩
  rw [map_sub, witt_eq_of_list_lem, witt_eq_of_list_lem, ← map_sub, hc, map_mul, map_pow, map_natCast]

section auxDef_10178
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

theorem aux_lem_32731 (z : AuxNs54 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : aux_sym_3974 (ι → aux_sym_7932 p)}
    (hδ : δ ∈ aux_sym_407 (ι → aux_sym_7932 p) ^ (m + 1)) : AuxNs2139 p (X.aux_sym_3843 (z + aux_sym_10448 δ (aux_sym_253 a))) (X.aux_sym_3843 z) :=
  (X.aux_lem_10928 z _).symm.trans (((of_prime_lem_115 X ha hδ).smul fun D i => X.aux_sym_5889 z D i).trans
    ((X.aux_lem_10928 z 0).trans (AuxNs2139.aux_lem_439 fun D i => by rw [add_zero])))

theorem sum_mem_of_finset_lem_42 (z : AuxNs54 p m ι) (S : Finset ℕ) (δ : ℕ → aux_sym_3974 (ι → aux_sym_7932 p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ aux_sym_407 (ι → aux_sym_7932 p) ^ (m + 1)) :
    AuxNs2139 p (X.aux_sym_3843 (z + ∑ a ∈ S, aux_sym_10448 (δ a) (aux_sym_253 a))) (X.aux_sym_3843 z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using AuxNs2139.aux_sym_169 _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (aux_sym_10448 _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (aux_lem_32731 X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end auxDef_10178

end AuxNs2325

open AuxNs2325 in
theorem aux_lem_14153 : AuxNs2325 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 aux_sym_6589 l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (aux_sym_6589 l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : aux_sym_98 (listDef_62 u) = aux_sym_98 (listDef_62 u') + ∑ a ∈ S,
      aux_sym_10448 (listSumDef_6 a u - listSumDef_6 a u') (aux_sym_253 a) := by
    rw [sum_eq_of_finset_list_lem S u (hS u hu fun l hl => List.mem_append_left _ hl),
      sum_eq_of_finset_list_lem S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, aux_lem_6893, aux_eq_lem_9727]
    abel
  have aux_sym_3679 := sum_mem_of_finset_lem_42 X (aux_sym_98 (listDef_62 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, mem_of_prime_list_lem_3 hc a⟩
  rw [← e] at aux_sym_3679
  obtain ⟨c, hc⟩ := ((X.aux_lem_13772 _).trans aux_sym_3679).trans (X.aux_lem_13772 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [eq_of_list_lem_83, eq_of_list_lem_83]; exact hD D⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129
