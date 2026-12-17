module
public import Proofs.General.AuxLemmas1415
public import Proofs.Submodule.SubmodulePrimeFilter3
public import Proofs.Measure.MeasureSubmoduleLinearMap15
public import Proofs.Submodule.SubmoduleLinearMapZmodIff2
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.WittVector.MeasureWittSubmodule4
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureZmodPrime81
public import Proofs.Measure.MeasurePrimeFilter14
public import Proofs.Measure.MeasureZmodPrime106
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256 aux_sym_10207.AuxNs2450
namespace AuxNs2325

section Witt
variable {A : Type} [CommRing A]

private def auxDef_3856 (A : Type) [CommRing A] : aux_sym_3974 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem aux_eq_lem_6031 (t : A) : auxDef_3856 A (aux_sym_1028 t) = t := by simp [auxDef_3856, aux_sym_1028]

private theorem aux_eq_lem_1791 {B : Type} [AddCommGroup B] (f g : aux_sym_3974 A →+ B) (h : ∀ t, f (aux_sym_1028 t) = g (aux_sym_1028 t))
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
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, coeff_eq_lem_98]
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
      rw [← coeff_eq_lem_98 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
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

end AuxNs2325
end aux_sym_10207.AuxNs2450.AuxNs4129
